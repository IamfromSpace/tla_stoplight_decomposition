use std::collections::BTreeMap;
use std::fs;
use std::io::{BufRead, BufReader, Read};
use std::net::SocketAddr;
use std::path::Path;
use std::process::{Child, Command, Stdio};
use std::thread::{self, JoinHandle};
use std::time::Duration;

use rand::rngs::StdRng;
use rand::{RngExt, SeedableRng};
use two_phase_commit::transaction_manager::http::HttpResourceManager;
use two_phase_commit::transaction_manager::interface::{ResourceManager, Vote};

struct KilledOnDrop(Child);

impl Drop for KilledOnDrop {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

fn bootstrap_resource_manager(database: &Path) {
    let bootstrap = Command::new(env!("CARGO_BIN_EXE_two_phase_commit"))
        .args(["bootstrap", "resource-manager", "--database"])
        .arg(database)
        .status()
        .unwrap();
    assert!(bootstrap.success());
}

fn start_resource_manager(database: &Path) -> (KilledOnDrop, SocketAddr) {
    let mut resource_manager = KilledOnDrop(
        Command::new(env!("CARGO_BIN_EXE_two_phase_commit"))
            .args(["resource-manager", "--listen", "127.0.0.1:0", "--database"])
            .arg(database)
            .stdout(Stdio::piped())
            .spawn()
            .unwrap(),
    );
    let mut address = String::new();
    BufReader::new(resource_manager.0.stdout.as_mut().unwrap())
        .read_line(&mut address)
        .unwrap();
    (resource_manager, address.trim().parse().unwrap())
}

fn bootstrap_transaction_manager(database: &Path) {
    let bootstrap = Command::new(env!("CARGO_BIN_EXE_two_phase_commit"))
        .args(["bootstrap", "transaction-manager", "--database"])
        .arg(database)
        .status()
        .unwrap();
    assert!(bootstrap.success());
}

fn start_transaction_manager(
    database: &Path,
    resource_managers: &[SocketAddr],
) -> (KilledOnDrop, SocketAddr, JoinHandle<String>) {
    let mut command = Command::new(env!("CARGO_BIN_EXE_two_phase_commit"));
    command
        .arg("transaction-manager")
        .args(["--listen", "127.0.0.1:0", "--database"])
        .arg(database);
    for resource_manager in resource_managers {
        command
            .arg("--resource-manager")
            .arg(resource_manager.to_string());
    }
    let mut transaction_manager = KilledOnDrop(
        command
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap(),
    );
    let mut address = String::new();
    BufReader::new(transaction_manager.0.stdout.as_mut().unwrap())
        .read_line(&mut address)
        .unwrap();
    let mut stderr = transaction_manager.0.stderr.take().unwrap();
    let log = thread::spawn(move || {
        let mut log = String::new();
        stderr.read_to_string(&mut log).unwrap();
        log
    });
    (transaction_manager, address.trim().parse().unwrap(), log)
}

#[test]
fn serves_a_bootstrapped_resource_manager() {
    let scratch = tempfile::tempdir().unwrap();
    let database = scratch.path().join("resource_manager.db");
    bootstrap_resource_manager(&database);
    let (_resource_manager, address) = start_resource_manager(&database);
    let transactions = format!("http://{address}/prepared_transactions");
    let prepare = ureq::put(format!("{transactions}/t")).send_empty();
    assert_eq!(prepare.unwrap().status(), 200);
    let commit = ureq::put(format!("{transactions}/t/commit")).send_empty();
    assert_eq!(commit.unwrap().status(), 200);
    let abort = ureq::delete(format!("{transactions}/u")).call();
    assert_eq!(abort.unwrap().status(), 200);
}

#[tokio::test]
async fn answers_the_transaction_managers_client() {
    let scratch = tempfile::tempdir().unwrap();
    let database = scratch.path().join("resource_manager.db");
    bootstrap_resource_manager(&database);
    let (_resource_manager, address) = start_resource_manager(&database);
    let client = HttpResourceManager::new(address);
    let timeout = Duration::from_secs(1);
    assert_eq!(client.prepare("t", timeout).await, Ok(Vote::Prepared));
    // t holds the lock on the one resource
    assert_eq!(client.prepare("u", timeout).await, Ok(Vote::Refused));
    assert_eq!(client.commit("t").await, Ok(()));
    assert_eq!(client.abort("u").await, Ok(()));
}

#[test]
fn serves_a_transaction_manager_across_resource_managers() {
    let scratch = tempfile::tempdir().unwrap();
    let first_database = scratch.path().join("first_resource_manager.db");
    bootstrap_resource_manager(&first_database);
    let (_first_resource_manager, first_address) = start_resource_manager(&first_database);
    let second_database = scratch.path().join("second_resource_manager.db");
    bootstrap_resource_manager(&second_database);
    let (_second_resource_manager, second_address) = start_resource_manager(&second_database);
    let database = scratch.path().join("transaction_manager.db");
    bootstrap_transaction_manager(&database);
    let (_transaction_manager, address, _) =
        start_transaction_manager(&database, &[first_address, second_address]);
    let commit = ureq::put(format!("http://{address}/committed_transactions/t")).send_empty();
    assert_eq!(commit.unwrap().status(), 200);
}

#[test]
fn logs_a_replicas_steps_in_the_order_its_handlers_take_them() {
    let scratch = tempfile::tempdir().unwrap();
    let resource_manager_database = scratch.path().join("resource_manager.db");
    bootstrap_resource_manager(&resource_manager_database);
    let (_resource_manager, resource_manager_address) =
        start_resource_manager(&resource_manager_database);
    let database = scratch.path().join("transaction_manager.db");
    bootstrap_transaction_manager(&database);
    let (transaction_manager, address, log) =
        start_transaction_manager(&database, &[resource_manager_address]);

    let commit = || ureq::put(format!("http://{address}/committed_transactions/t")).send_empty();
    assert_eq!(commit().unwrap().status(), 200);
    assert_eq!(commit().unwrap().status(), 200);
    drop(transaction_manager);

    let mut records = trace_records(&log.join().unwrap());
    let replica = &records[0].replica;
    assert!(records.iter().all(|record| &record.replica == replica));
    assert!(records.iter().all(|record| record.transaction == "t"));
    records.sort_by_key(|record| record.step);
    let mut handlers: Vec<&String> = records.iter().map(|record| &record.handler).collect();
    handlers.dedup();
    // The second call starts once the first has answered, so its handler's records all follow
    // the first's
    assert_eq!(handlers.len(), 2);
}

struct TraceRecord {
    replica: String,
    transaction: String,
    handler: String,
    step: u64,
    tla: String,
}

fn trace_records(log: &str) -> Vec<TraceRecord> {
    let mut records = Vec::new();
    for line in log.lines() {
        let record: serde_json::Value = serde_json::from_str(line).unwrap();
        let resource_logs = &record["resourceLogs"][0];
        let log_record = &resource_logs["scopeLogs"][0]["logRecords"][0];
        if log_record["eventName"] != "TLA_TRACE_STEP" {
            continue;
        }
        let resource = &resource_logs["resource"]["attributes"];
        let attributes = &log_record["attributes"];
        records.push(TraceRecord {
            replica: attribute(resource, "service.instance.id", "stringValue"),
            transaction: attribute(attributes, "tla_trace.transaction", "stringValue"),
            handler: attribute(attributes, "tla_trace.handler", "stringValue"),
            step: attribute(attributes, "tla_trace.step", "intValue")
                .parse()
                .unwrap(),
            tla: log_record["body"]["stringValue"].as_str().unwrap().into(),
        });
    }
    records
}

fn attribute(attributes: &serde_json::Value, key: &str, kind: &str) -> String {
    let attributes = attributes.as_array().unwrap();
    let attribute = attributes.iter().find(|attribute| attribute["key"] == key);
    attribute.unwrap()["value"][kind].as_str().unwrap().into()
}

const LOGGED_MODULE: &str = "two_phase_commit_transaction_manager_replica_sync_trace_logged";

const LOGGED_CONFIG: &str = r#"
SPECIFICATION TraceSpec

CONSTANT
    Traces <- Logged
    Handlers <- LoggedHandlers
    ResourceManagers = { 0, 1 }
    \* A trace doesn't name its transaction, so this stands for each one's
    Txn = "t"
    Idle = Idle
    Reading = Reading
    Collecting = Collecting
    Committed = Committed
    Aborted = Aborted
    Database = Database
    Insert = Insert
    Select = Select
    DoNothing = DoNothing
    PrepareMsg = PrepareMsg
    PreparedMsg = PreparedMsg
    RefusedMsg = RefusedMsg
    CommitMsg = CommitMsg
    AbortMsg = AbortMsg
    Unavailable = Unavailable
    Acknowledged = Acknowledged

INVARIANT
    TypeOK

PROPERTY
    ImplementsHandlersInSyncEnvironment
"#;

#[test]
fn every_trace_the_transaction_manager_logs_is_a_behavior() {
    let scratch = tempfile::tempdir().unwrap();
    let first_database = scratch.path().join("first_resource_manager.db");
    bootstrap_resource_manager(&first_database);
    let (_first_resource_manager, first_address) = start_resource_manager(&first_database);
    let second_database = scratch.path().join("second_resource_manager.db");
    bootstrap_resource_manager(&second_database);
    let (second_resource_manager, second_address) = start_resource_manager(&second_database);
    let database = scratch.path().join("transaction_manager.db");
    bootstrap_transaction_manager(&database);
    let (transaction_manager, address, log) =
        start_transaction_manager(&database, &[first_address, second_address]);

    let transactions = format!("http://{address}/committed_transactions");
    let commit = |id: &str| ureq::put(format!("{transactions}/{id}")).send_empty();
    assert_eq!(commit("t").unwrap().status(), 200);
    assert_eq!(commit("t").unwrap().status(), 200);
    // u holds the first resource manager's one resource, so it refuses v
    let u = format!("http://{first_address}/prepared_transactions/u");
    ureq::put(&u).send_empty().unwrap();
    assert!(matches!(commit("v"), Err(ureq::Error::StatusCode(409))));
    ureq::delete(&u).call().unwrap();
    // Without the second resource manager, w aborts, but can't tell it so
    drop(second_resource_manager);
    assert!(matches!(commit("w"), Err(ureq::Error::StatusCode(503))));
    drop(transaction_manager);

    let traces = replica_traces(&log.join().unwrap());
    assert_eq!(traces.len(), 3);
    assert_behaviors(&traces);
}

fn replica_traces(log: &str) -> Vec<Vec<(usize, String)>> {
    let mut traces: BTreeMap<(String, String), BTreeMap<u64, (String, String)>> = BTreeMap::new();
    for record in trace_records(log) {
        traces
            .entry((record.replica, record.transaction))
            .or_default()
            .insert(record.step, (record.handler, record.tla));
    }
    traces
        .into_values()
        .map(|records| {
            // Numbers the trace's handlers from zero, in the order they first log
            let mut handlers: BTreeMap<String, usize> = BTreeMap::new();
            records
                .into_values()
                .map(|(handler, tla)| {
                    let next = handlers.len();
                    (*handlers.entry(handler).or_insert(next), tla)
                })
                .collect()
        })
        .collect()
}

fn assert_behaviors(traces: &[Vec<(usize, String)>]) {
    let scratch = tempfile::tempdir().unwrap();
    let directory = scratch.path();
    let specifications = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    for entry in fs::read_dir(specifications).unwrap() {
        let path = entry.unwrap().path();
        if path.extension().is_some_and(|extension| extension == "tla") {
            fs::copy(&path, directory.join(path.file_name().unwrap())).unwrap();
        }
    }
    let last_handler = traces.iter().flatten().map(|(handler, _)| handler).max();
    let traces: Vec<String> = traces
        .iter()
        .map(|trace| {
            let entries: Vec<String> = trace
                .iter()
                .map(|(handler, tla)| format!("<< {handler}, {tla} >>"))
                .collect();
            format!("<< {} >>", entries.join(",\n          "))
        })
        .collect();
    let module = format!(
        "---- MODULE {LOGGED_MODULE} ----\n\
         EXTENDS two_phase_commit_transaction_manager_handlers_sync_trace\n\
         LoggedHandlers == 0..{}\n\
         Logged ==\n    << {} >>\n\
         ====\n",
        last_handler.unwrap(),
        traces.join(",\n       ")
    );
    let module_file = format!("{LOGGED_MODULE}.tla");
    let config_file = format!("{LOGGED_MODULE}.cfg");
    fs::write(directory.join(&module_file), module).unwrap();
    fs::write(directory.join(&config_file), LOGGED_CONFIG).unwrap();

    let tlc = Command::new("tlc")
        .current_dir(directory)
        .arg(&module_file)
        .arg("-config")
        .arg(&config_file)
        .output()
        .expect("tlc should be on the PATH");
    assert!(
        tlc.status.success(),
        "TLC rejected the logged traces:\n{}{}",
        String::from_utf8_lossy(&tlc.stdout),
        String::from_utf8_lossy(&tlc.stderr)
    );
}

#[test]
fn concurrent_calls_agree_on_each_decision_and_log_behaviors() {
    let scratch = tempfile::tempdir().unwrap();
    let first_database = scratch.path().join("first_resource_manager.db");
    bootstrap_resource_manager(&first_database);
    let (_first_resource_manager, first_address) = start_resource_manager(&first_database);
    let second_database = scratch.path().join("second_resource_manager.db");
    bootstrap_resource_manager(&second_database);
    let (_second_resource_manager, second_address) = start_resource_manager(&second_database);
    let database = scratch.path().join("transaction_manager.db");
    bootstrap_transaction_manager(&database);
    let (transaction_manager, address, log) =
        start_transaction_manager(&database, &[first_address, second_address]);

    let transactions = format!("http://{address}/committed_transactions");
    let mut random = StdRng::seed_from_u64(0);
    let answers: Vec<(usize, u16)> = thread::scope(|scope| {
        let calls: Vec<_> = (0..25)
            .flat_map(|id| [id; 8])
            .map(|id| {
                // Spread out, so some calls come after their transaction's decision
                let delay = Duration::from_millis(random.random_range(0..200));
                let transaction = format!("{transactions}/t{id}");
                scope.spawn(move || {
                    thread::sleep(delay);
                    match ureq::put(transaction).send_empty() {
                        Ok(response) => (id, response.status().as_u16()),
                        Err(ureq::Error::StatusCode(status)) => (id, status),
                        Err(error) => panic!("{error}"),
                    }
                })
            })
            .collect();
        calls.into_iter().map(|call| call.join().unwrap()).collect()
    });
    drop(transaction_manager);

    let mut answered: BTreeMap<usize, Vec<u16>> = BTreeMap::new();
    for (id, status) in answers {
        answered.entry(id).or_default().push(status);
    }
    for (id, statuses) in answered {
        assert!(
            statuses
                .iter()
                .all(|status| [200, 409, 503].contains(status)),
            "t{id} answered {statuses:?}"
        );
        assert!(
            !(statuses.contains(&200) && statuses.contains(&409)),
            "t{id} answered {statuses:?}"
        );
    }
    let traces = replica_traces(&log.join().unwrap());
    assert_eq!(traces.len(), 25);
    assert_behaviors(&traces);
}

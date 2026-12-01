use std::io::{BufRead, BufReader};
use std::net::SocketAddr;
use std::path::Path;
use std::process::{Child, Command, Stdio};
use std::time::Duration;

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
) -> (KilledOnDrop, SocketAddr) {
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
            .stderr(Stdio::null())
            .spawn()
            .unwrap(),
    );
    let mut address = String::new();
    BufReader::new(transaction_manager.0.stdout.as_mut().unwrap())
        .read_line(&mut address)
        .unwrap();
    (transaction_manager, address.trim().parse().unwrap())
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
    let (_transaction_manager, address) =
        start_transaction_manager(&database, &[first_address, second_address]);
    let commit = ureq::put(format!("http://{address}/committed_transactions/t")).send_empty();
    assert_eq!(commit.unwrap().status(), 200);
}

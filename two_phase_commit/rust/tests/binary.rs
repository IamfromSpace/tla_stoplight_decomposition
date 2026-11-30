use std::io::{BufRead, BufReader};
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

#[test]
fn serves_a_bootstrapped_resource_manager() {
    let scratch = tempfile::tempdir().unwrap();
    let database = scratch.path().join("resource_manager.db");
    let bootstrap = Command::new(env!("CARGO_BIN_EXE_two_phase_commit"))
        .args(["bootstrap", "resource-manager", "--database"])
        .arg(&database)
        .status()
        .unwrap();
    assert!(bootstrap.success());
    let mut resource_manager = KilledOnDrop(
        Command::new(env!("CARGO_BIN_EXE_two_phase_commit"))
            .args(["resource-manager", "--listen", "127.0.0.1:0", "--database"])
            .arg(&database)
            .stdout(Stdio::piped())
            .spawn()
            .unwrap(),
    );
    let mut stdout = BufReader::new(resource_manager.0.stdout.take().unwrap());
    let mut address = String::new();
    stdout.read_line(&mut address).unwrap();
    let transactions = format!("http://{}/prepared_transactions", address.trim());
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
    let bootstrap = Command::new(env!("CARGO_BIN_EXE_two_phase_commit"))
        .args(["bootstrap", "resource-manager", "--database"])
        .arg(&database)
        .status()
        .unwrap();
    assert!(bootstrap.success());
    let mut resource_manager = KilledOnDrop(
        Command::new(env!("CARGO_BIN_EXE_two_phase_commit"))
            .args(["resource-manager", "--listen", "127.0.0.1:0", "--database"])
            .arg(&database)
            .stdout(Stdio::piped())
            .spawn()
            .unwrap(),
    );
    let mut stdout = BufReader::new(resource_manager.0.stdout.take().unwrap());
    let mut address = String::new();
    stdout.read_line(&mut address).unwrap();
    let client = HttpResourceManager::new(address.trim().parse().unwrap());
    let timeout = Duration::from_secs(1);
    assert_eq!(client.prepare("t", timeout).await, Ok(Vote::Prepared));
    // t holds the lock on the one resource
    assert_eq!(client.prepare("u", timeout).await, Ok(Vote::Refused));
    assert_eq!(client.commit("t").await, Ok(()));
    assert_eq!(client.abort("u").await, Ok(()));
}

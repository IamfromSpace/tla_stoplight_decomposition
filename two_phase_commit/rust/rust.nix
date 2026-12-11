{ rustPlatform, lib, tlaplus, pkg-config, sqlite }:
  let fs = lib.fileset;

  in rustPlatform.buildRustPackage {
    pname = "two-phase-commit-rust";
    version = "0.0.1";

    cargoLock = {
      lockFile = ./Cargo.lock;
    };
    cargoRoot = "rust";
    buildAndTestSubdir = "rust";
    nativeBuildInputs = [ pkg-config ];
    buildInputs = [ sqlite ];
    nativeCheckInputs = [ tlaplus ];
    src =
      fs.toSource {
        root = ../.;
        fileset =
          fs.unions [
            ./Cargo.toml
            ./Cargo.lock
            (fs.fileFilter (x: x.hasExt "rs" || x.hasExt "sql") ./src)
            (fs.fileFilter (x: x.hasExt "rs") ./tests)
            ../two_phase_commit_transaction_manager_handler_sync_trace.tla
            ../two_phase_commit_transaction_manager_handler_sync_trace_steps.tla
            ../two_phase_commit_transaction_manager_handler_in_sync_environment.tla
            ../two_phase_commit_transaction_manager_handlers_sync_trace.tla
            ../two_phase_commit_transaction_manager_handlers_sync_trace_steps.tla
            ../two_phase_commit_transaction_manager_handlers_in_sync_environment.tla
            ../two_phase_commit_transaction_manager_handlers.tla
            ../two_phase_commit_transaction_manager_handlers_sync_environment.tla
          ];
      };
  }

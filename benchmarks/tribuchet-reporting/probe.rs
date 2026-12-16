//! Serialized, finished-result projection of the pinned worker's delivery claims.
//! Session numbers stand for channels. No log tail, live build or result reaper.
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

type RunId = (u64, u64);
type Claim = ((String, Option<RunId>), u64, Option<()>);

#[derive(Default)]
struct Delivery {
    resuming: bool,
    delivering: bool,
    delivered: bool,
}

#[derive(Default)]
struct ResumableBuild {
    build_id: String,
    run: Option<RunId>,
    out_tx: Option<u64>,
    log_tail: Option<()>,
    delivery: Delivery,
    adoption: u64,
    awaited: bool,
    finished: Option<&'static str>,
}

include!("claim.rs");

struct Assignment {
    build_id: String,
}

fn adopt(e: &mut ResumableBuild, id: &str, out_tx: &u64) -> u64 {
    static ADOPTIONS: AtomicU64 = AtomicU64::new(1);
    let a = Assignment {
        build_id: id.into(),
    };
    include!("adopt.rs");
    assert!(e.awaited);
    e.adoption
}

fn request(e: &mut ResumableBuild, asked: Option<u64>) -> Option<Claim> {
    include!("ask.rs");
    if e.delivery.delivering || e.finished.is_none() {
        return None;
    }
    claim(e)
}

// Eligibility only. State-file removal and directory cleanup are separate.
fn eligible(e: &ResumableBuild, build_id: &str) -> bool {
    include!("eligible.rs")
}

fn main() {
    let args: Vec<_> = std::env::args().collect();
    let key = "12/3";
    let mut held = ResumableBuild {
        run: Some((9, 1)),
        finished: Some("out:abc"),
        ..Default::default()
    };
    let report = |mode: &str, key: &str, (epoch, seq): RunId, value: &str| {
        Command::new(&args[1])
            .args([
                "-DwarningAsError=true",
                "--run",
                &args[2],
                mode,
                &args[3],
                "ledger.sqlite",
                key,
                &epoch.to_string(),
                &seq.to_string(),
                value,
            ])
            .output()
            .unwrap()
    };

    let first = adopt(&mut held, "first", &1);
    assert!(request(&mut held, None).is_none());
    let ((old_id, Some(run)), 1, None) = request(&mut held, Some(first)).unwrap() else {
        panic!("first claim changed the route or lost the run")
    };
    assert_eq!(old_id, "first");
    let value = held.finished.unwrap();
    let lost = report("commit", key, run, value);
    assert_eq!(lost.status.code(), Some(75), "{lost:?}");
    assert!(lost.stdout.is_empty());
    held.delivery.delivering = false;
    assert!(request(&mut held, Some(first)).is_none());

    let next = adopt(&mut held, "second", &2);
    assert_ne!(next, first);
    assert!(!eligible(&held, &old_id));
    assert!(request(&mut held, Some(first)).is_none());
    let ((id, Some(replayed)), 2, None) = request(&mut held, Some(next)).unwrap() else {
        panic!("second claim changed the route or lost the run")
    };
    assert_eq!(id, "second");
    assert_eq!(run, replayed);
    assert_eq!(held.finished, Some(value));
    held.delivery.delivering = false;
    assert!(request(&mut held, Some(next)).is_none());

    // The upstream ACK carries only key and current build ID. Use Hydra's
    // resolution outcome to distinguish altered occurrences or evidence.
    for (k, occurrence, bytes, expected) in [
        ("12/4", run, value, "unknown"),
        (key, (8, run.1), value, "stale"),
        (key, (run.0, 0), value, "stale"),
        (key, run, "out:abd", "conflict"),
        (key, replayed, value, "alreadyCommitted"),
    ] {
        let result = report("replay", k, occurrence, bytes);
        assert!(result.status.success(), "{result:?}");
        let status = String::from_utf8(result.stdout).unwrap();
        assert_eq!(status.trim(), expected);
        let ack = k == key && eligible(&held, &id);
        assert_eq!(ack, k == key);
        let confirmed = ack && status.trim() == "alreadyCommitted";
        assert_eq!(confirmed, (k, occurrence, bytes) == (key, run, value));
    }
    let alias = report("replay", "012/3", run, value);
    assert!(!alias.status.success() && alias.stdout.is_empty());
    // Reusing a build ID makes an old acknowledgement eligible again.
    adopt(&mut held, "first", &3);
    assert!(eligible(&held, &old_id));
    println!("Only the exact report recovered the committed evidence after adoption.");
}

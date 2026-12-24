//! Serialized projection of the pinned worker's delivery, adoption,
//! cancellation and acknowledgement lifecycle (`worker.rs` and
//! `worker/resume/delivery/claim.rs`).
//! Session numbers stand for channels. No live build, wire transport,
//! concurrent threads, worker restart or durable hub recording.

#[allow(unused_variables, dead_code)]
mod worker {
    use std::cell::RefCell;
    use std::collections::{HashMap, HashSet};
    use std::env;
    use std::fs;
    use std::path::{Path, PathBuf};
    use std::process::Command;
    use std::sync::atomic::{
        AtomicBool, AtomicU64,
        Ordering::{self, Relaxed},
    };
    use std::sync::{Arc, Mutex};

    type RunId = (u64, u64);

    mod mpsc {
        use std::marker::PhantomData;

        pub struct Sender<T> {
            pub id: u64,
            pub _marker: PhantomData<T>,
        }

        impl<T> Clone for Sender<T> {
            fn clone(&self) -> Self {
                Self::new(self.id)
            }
        }

        impl<T> Sender<T> {
            pub fn new(id: u64) -> Self {
                Self {
                    id,
                    _marker: PhantomData,
                }
            }
        }
    }

    struct WorkerMessage;

    #[derive(Debug, PartialEq, Eq)]
    struct HeldRun {
        run: Option<RunId>,
        dedupe_key: String,
        started: bool,
        exit_code: Option<i32>,
    }

    struct BuildAssignment {
        dedupe_key: String,
        build_id: String,
        handoff_token: String,
        worker_name: String,
    }

    #[derive(Clone)]
    struct LogTail {
        done: Arc<AtomicBool>,
        stopped: Arc<AtomicBool>,
    }

    impl LogTail {
        fn stop(&self) {
            self.stopped.store(true, Relaxed);
        }
    }

    struct Handoffs;

    impl Handoffs {
        fn retoken(&self, _: &str, _: &str) {}
    }

    struct Finished {
        exit_code: i32,
        error: &'static str,
        value: &'static str,
    }

    #[derive(Default)]
    struct Delivery {
        resuming: bool,
        delivering: bool,
        delivered: bool,
    }

    struct ResumableBuild {
        build_id: String,
        run: Option<RunId>,
        out_tx: Option<mpsc::Sender<WorkerMessage>>,
        log_tail: Option<LogTail>,
        delivery: Delivery,
        adoption: u64,
        awaited: bool,
        finished: Option<Arc<Finished>>,
        dir: PathBuf,
        cancelled: bool,
        adopting: bool,
        worker_name: String,
        wait: Option<u64>,
        killed: bool,
    }

    impl ResumableBuild {
        fn killed_for_cancel(&self) -> bool {
            self.killed
        }
    }

    struct WorkerCtx {
        resumable: Mutex<HashMap<String, ResumableBuild>>,
        cancelled: Mutex<HashSet<String>>,
        handoffs: Option<Arc<Handoffs>>,
        wait_notes: Mutex<Vec<(String, u64, u64)>>,
        tail_spawns: Mutex<Vec<(String, String, u64)>>,
    }

    impl WorkerCtx {
        fn tell_wait(self: &Arc<Self>, key: &str, wait: u64, tx: &mpsc::Sender<WorkerMessage>) {
            self.wait_notes
                .lock()
                .unwrap()
                .push((key.into(), wait, tx.id));
        }
    }

    include!("worker_methods.rs");

    fn spawn_log_tail(
        ctx: Arc<WorkerCtx>,
        key: String,
        build_id: String,
        _dir: PathBuf,
        out_tx: mpsc::Sender<WorkerMessage>,
    ) -> LogTail {
        ctx.tail_spawns
            .lock()
            .unwrap()
            .push((key, build_id, out_tx.id));
        LogTail {
            done: Arc::new(AtomicBool::new(false)),
            stopped: Arc::new(AtomicBool::new(false)),
        }
    }

    mod tracing {
        macro_rules! noop_info {
            ($($tt:tt)*) => {};
        }
        macro_rules! noop_warn {
            ($($tt:tt)*) => {};
        }
        pub(super) use noop_info as info;
        pub(super) use noop_warn as warn;
    }

    mod tokio {
        pub mod task {
            pub fn spawn_blocking<F: FnOnce() + Send + 'static>(f: F) {
                f();
            }
        }
    }

    fn chain(err: &str) -> &str {
        err
    }

    type DeliverFn = Box<
        dyn FnOnce(&Arc<Finished>, (&str, Option<RunId>), &mpsc::Sender<WorkerMessage>)
            -> Result<(), String>,
    >;

    std::thread_local! {
        static DELIVER_HOOK: RefCell<Option<DeliverFn>> = const { RefCell::new(None) };
    }

    fn set_deliver_hook<F>(f: F)
    where
        F: FnOnce(&Arc<Finished>, (&str, Option<RunId>), &mpsc::Sender<WorkerMessage>)
                -> Result<(), String>
            + 'static,
    {
        DELIVER_HOOK.with(|h| *h.borrow_mut() = Some(Box::new(f)));
    }

    fn assert_deliver_hook_consumed() {
        DELIVER_HOOK.with(|h| assert!(h.borrow().is_none(), "expected delivery did not run"));
    }

    fn deliver(
        fin: &Arc<Finished>,
        route: (&str, Option<RunId>),
        out_tx: &mpsc::Sender<WorkerMessage>,
    ) -> Result<(), String> {
        let hook = DELIVER_HOOK
            .with(|h| h.borrow_mut().take())
            .expect("unexpected delivery");
        hook(fin, route, out_tx)
    }

    type Claim = (
        (String, Option<RunId>),
        mpsc::Sender<WorkerMessage>,
        Option<LogTail>,
    );

    include!("worker_consts.rs");
    include!("remove_build_dir.rs");
    include!("claim.rs");

    fn eligible(e: &ResumableBuild, build_id: &str) -> bool {
        include!("eligible.rs")
    }

    fn make_dir(root: &Path, name: &str) -> PathBuf {
        let dir = root.join(name);
        fs::create_dir_all(&dir).unwrap();
        fs::write(dir.join("state.json"), "{}\n").unwrap();
        dir
    }

    fn assignment(key: &str, id: &str) -> BuildAssignment {
        BuildAssignment {
            dedupe_key: key.into(),
            build_id: id.into(),
            handoff_token: String::new(),
            worker_name: "w1".into(),
        }
    }

    fn exercise_retry_and_in_flight_readoption(ctx: &Arc<WorkerCtx>, root: &Path) {
        let key = "99/1";
        let dir = make_dir(root, "build-99-1");
        let fin = Arc::new(Finished {
            exit_code: 0,
            error: "",
            value: "out:retry",
        });
        let pre_tail = LogTail {
            done: Arc::new(AtomicBool::new(false)),
            stopped: Arc::new(AtomicBool::new(false)),
        };
        ctx.resumable.lock().unwrap().insert(
            key.into(),
            ResumableBuild {
                build_id: String::new(),
                run: Some((4, 1)),
                out_tx: None,
                log_tail: Some(pre_tail.clone()),
                delivery: Delivery::default(),
                adoption: 0,
                awaited: false,
                finished: Some(fin.clone()),
                dir: dir.clone(),
                cancelled: false,
                adopting: false,
                worker_name: String::new(),
                wait: None,
                killed: false,
            },
        );
        let (first, true) = ctx
            .adopt_assignment(&assignment(key, "r1"), &mpsc::Sender::new(10))
            .unwrap()
        else {
            panic!("expected finished build adoption");
        };
        assert!(pre_tail.done.load(Relaxed));
        let first_tail = ctx.resumable.lock().unwrap()[key].log_tail.clone().unwrap();
        let ctx_nested = ctx.clone();
        let second_holder = Arc::new(Mutex::new(0u64));
        let second_out = second_holder.clone();
        set_deliver_hook(move |f, (id, run), tx| {
            assert_eq!(f.value, "out:retry");
            assert_eq!((id, run, tx.id), ("r1", Some((4, 1)), 10));
            // A second adoption asks while the first delivery is still in flight;
            // try_deliver must hand off to the new session without releasing delivering.
            let (second, true) = ctx_nested
                .adopt_assignment(&assignment(key, "r2"), &mpsc::Sender::new(11))
                .unwrap()
            else {
                panic!("expected re-adoption");
            };
            *second_out.lock().unwrap() = second;
            {
                let mut map = ctx_nested.resumable.lock().unwrap();
                let e = map.get_mut(key).unwrap();
                assert!(e.delivery.delivering);
                e.delivery.resuming = false;
            }
            set_deliver_hook(move |f2, (id2, run2), tx2| {
                assert_eq!(f2.value, "out:retry");
                assert_eq!((id2, run2, tx2.id), ("r2", Some((4, 1)), 11));
                Ok(())
            });
            Err("first session dropped mid-flight".into())
        });
        try_deliver(ctx, key, Some(first));
        assert_deliver_hook_consumed();
        let second = *second_holder.lock().unwrap();
        assert_ne!(second, first);
        {
            let map = ctx.resumable.lock().unwrap();
            let e = &map[key];
            assert!(!e.delivery.delivering && e.delivery.delivered);
            assert!(first_tail.stopped.load(Relaxed));
        }
        try_deliver(ctx, key, Some(second));

        // While a chunk reader retains an Arc clone, ack_delivery removes state.json
        // first but keeps the entry and directory until the reader drops it.
        let reader_hold = fin.clone();
        ack_delivery(ctx, key, "r2");
        assert!(!dir.join("state.json").exists());
        assert!(dir.exists() && ctx.resumable.lock().unwrap().contains_key(key));
        drop(reader_hold);
        drop(fin);

        // Once idle, even with state.json already removed, ack_delivery drops the entry.
        ack_delivery(ctx, key, "r2");
        assert!(!ctx.resumable.lock().unwrap().contains_key(key));
        assert!(!dir.exists());
    }

    fn exercise_cancellation_and_busy_ack(ctx: &Arc<WorkerCtx>, root: &Path) {
        let cancelled_fin_key = "99/2";
        let fin_dir = make_dir(root, "build-99-2");
        ctx.resumable.lock().unwrap().insert(
            cancelled_fin_key.into(),
            ResumableBuild {
                build_id: "c1".into(),
                run: Some((5, 1)),
                out_tx: None,
                log_tail: None,
                delivery: Delivery::default(),
                adoption: 0,
                awaited: false,
                finished: Some(Arc::new(Finished {
                    exit_code: 137,
                    error: "build cancelled",
                    value: "",
                })),
                dir: fin_dir.clone(),
                cancelled: false,
                adopting: false,
                worker_name: String::new(),
                wait: None,
                killed: true,
            },
        );
        assert!(
            !ctx.resumable_keys()
                .contains(&cancelled_fin_key.to_string())
        );
        assert!(
            ctx.held_runs()
                .iter()
                .all(|h| h.dedupe_key != cancelled_fin_key)
        );
        assert!(
            ctx.adopt_assignment(&assignment(cancelled_fin_key, "c2"), &mpsc::Sender::new(20))
                .is_none()
        );
        // Active delivery also defers entry removal after removing state.json.
        ctx.resumable
            .lock()
            .unwrap()
            .get_mut(cancelled_fin_key)
            .unwrap()
            .delivery
            .delivering = true;
        ack_delivery(ctx, cancelled_fin_key, "c1");
        assert!(!fin_dir.join("state.json").exists());
        assert!(
            fin_dir.exists()
                && ctx
                    .resumable
                    .lock()
                    .unwrap()
                    .contains_key(cancelled_fin_key)
        );
        ctx.resumable
            .lock()
            .unwrap()
            .get_mut(cancelled_fin_key)
            .unwrap()
            .delivery
            .delivering = false;
        ack_delivery(ctx, cancelled_fin_key, "c1");
        assert!(!ctx.resumable.lock().unwrap().contains_key(cancelled_fin_key));
        assert!(!fin_dir.exists());

        // Live build cancellation: unvoided cancel blocks adoption; pending cancel in
        // ctx.cancelled is voided on adoption and notifies the new session of its wait.
        let live_key = "99/3";
        let live_dir = make_dir(root, "build-99-3");
        ctx.resumable.lock().unwrap().insert(
            live_key.into(),
            ResumableBuild {
                build_id: "l1".into(),
                run: Some((6, 1)),
                out_tx: None,
                log_tail: None,
                delivery: Delivery::default(),
                adoption: 0,
                awaited: false,
                finished: None,
                dir: live_dir,
                cancelled: true,
                adopting: false,
                worker_name: String::new(),
                wait: Some(1),
                killed: false,
            },
        );
        assert!(
            ctx.adopt_assignment(&assignment(live_key, "l2"), &mpsc::Sender::new(21))
                .is_none()
        );
        ctx.cancelled.lock().unwrap().insert(live_key.into());
        assert_eq!(
            ctx.adopt_assignment(&assignment(live_key, "l2"), &mpsc::Sender::new(21))
                .map(|(_, finished)| finished),
            Some(false)
        );
        assert!(ctx.held_runs().contains(&HeldRun {
            run: Some((6, 1)),
            dedupe_key: live_key.into(),
            started: true,
            exit_code: None,
        }));
        assert!(
            ctx.wait_notes
                .lock()
                .unwrap()
                .iter()
                .any(|(k, _, tx_id)| k == live_key && *tx_id == 21)
        );
    }

    pub fn run_main() {
        let args: Vec<_> = env::args().collect();
        let root = env::current_dir().unwrap().join("worker-state");
        fs::create_dir_all(&root).unwrap();
        let key = "12/3";
        let held_dir = make_dir(&root, "build-12-3");
        let ctx = Arc::new(WorkerCtx {
            resumable: Mutex::new(HashMap::from([(
                key.into(),
                ResumableBuild {
                    build_id: String::new(),
                    run: Some((9, 1)),
                    out_tx: None,
                    log_tail: None,
                    delivery: Delivery::default(),
                    adoption: 0,
                    awaited: false,
                    finished: Some(Arc::new(Finished {
                        exit_code: 0,
                        error: "",
                        value: "out:abc",
                    })),
                    dir: held_dir.clone(),
                    cancelled: false,
                    adopting: false,
                    worker_name: String::new(),
                    wait: None,
                    killed: false,
                },
            )])),
            cancelled: Mutex::new(HashSet::new()),
            handoffs: None,
            wait_notes: Mutex::new(Vec::new()),
            tail_spawns: Mutex::new(Vec::new()),
        });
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

        let (first, true) = ctx
            .adopt_assignment(&assignment(key, "first"), &mpsc::Sender::new(1))
            .unwrap()
        else {
            panic!("first adoption did not retain finished build");
        };
        assert!(ctx.resumable.lock().unwrap()[key].awaited);
        assert!(ctx.resumable_keys().contains(&key.to_string()));
        assert!(ctx.held_runs().contains(&HeldRun {
            run: Some((9, 1)),
            dedupe_key: key.into(),
            started: true,
            exit_code: Some(0),
        }));
        try_deliver(&ctx, key, None);

        let args_1 = args[1].clone();
        let args_2 = args[2].clone();
        let args_3 = args[3].clone();
        let captured_run = Arc::new(Mutex::new(None));
        let captured_run_out = captured_run.clone();
        let captured_value = Arc::new(Mutex::new(""));
        let captured_value_out = captured_value.clone();
        set_deliver_hook(move |fin, (id, run), tx| {
            assert_eq!((id, tx.id), ("first", 1));
            let run = run.expect("first claim lost the run");
            let value = fin.value;
            let lost = Command::new(&args_1)
                .args([
                    "-DwarningAsError=true",
                    "--run",
                    &args_2,
                    "commit",
                    &args_3,
                    "ledger.sqlite",
                    key,
                    &run.0.to_string(),
                    &run.1.to_string(),
                    value,
                ])
                .output()
                .unwrap();
            assert_eq!(lost.status.code(), Some(75), "{lost:?}");
            assert!(lost.stdout.is_empty());
            *captured_run_out.lock().unwrap() = Some(run);
            *captured_value_out.lock().unwrap() = value;
            Err("reply lost after commit".into())
        });
        try_deliver(&ctx, key, Some(first));
        assert_deliver_hook_consumed();
        let run = captured_run.lock().unwrap().unwrap();
        let value = *captured_value.lock().unwrap();
        try_deliver(&ctx, key, Some(first));
        assert!(!ctx.resumable.lock().unwrap()[key].delivery.delivering);
        ack_delivery(&ctx, key, "wrong-id");
        assert!(held_dir.join("state.json").exists());

        let (next, true) = ctx
            .adopt_assignment(&assignment(key, "second"), &mpsc::Sender::new(2))
            .unwrap()
        else {
            panic!("second adoption did not retain finished build");
        };
        assert_ne!(next, first);
        assert!(!eligible(&ctx.resumable.lock().unwrap()[key], "first"));
        ack_delivery(&ctx, key, "first");
        assert!(held_dir.join("state.json").exists());
        assert!(ctx.resumable.lock().unwrap().contains_key(key));
        try_deliver(&ctx, key, Some(first));

        let replayed_out = Arc::new(Mutex::new(None));
        let replayed_holder = replayed_out.clone();
        set_deliver_hook(move |fin, (id, replayed), tx| {
            assert_eq!((id, tx.id), ("second", 2));
            let replayed = replayed.expect("second claim lost the run");
            assert_eq!(replayed, run);
            assert_eq!(fin.value, value);
            *replayed_holder.lock().unwrap() = Some(replayed);
            Ok(())
        });
        try_deliver(&ctx, key, Some(next));
        assert_deliver_hook_consumed();
        let replayed = replayed_out.lock().unwrap().unwrap();
        try_deliver(&ctx, key, Some(next));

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
            let ack = k == key && eligible(&ctx.resumable.lock().unwrap()[key], "second");
            assert_eq!(ack, k == key);
            let confirmed = ack && status.trim() == "alreadyCommitted";
            assert_eq!(confirmed, (k, occurrence, bytes) == (key, run, value));
        }
        let alias = report("replay", "012/3", run, value);
        assert!(!alias.status.success() && alias.stdout.is_empty());

        // Reusing a build ID makes an old acknowledgement eligible and drops the
        // retained entry, state.json and build directory.
        ctx.adopt_assignment(&assignment(key, "first"), &mpsc::Sender::new(3))
            .unwrap();
        assert!(eligible(&ctx.resumable.lock().unwrap()[key], "first"));
        ack_delivery(&ctx, key, "first");
        assert!(!ctx.resumable.lock().unwrap().contains_key(key));
        assert!(!held_dir.exists());

        exercise_retry_and_in_flight_readoption(&ctx, &root);
        exercise_cancellation_and_busy_ack(&ctx, &root);
        assert!(ctx.tail_spawns.lock().unwrap().len() >= 6);
        let _ = fs::remove_dir_all(&root);
        println!("Only the exact report recovered the committed evidence after adoption.");
    }
}

fn main() {
    worker::run_main();
}

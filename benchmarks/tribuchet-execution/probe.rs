//! Exercise the pinned plain spawn, env rewrite, adoption, kill, finish,
//! cleanup and exit-notice functions from `worker/agent.rs`.
//! Fixture messages and a UnixStream pair replace protobuf and descriptor passing.
//! `handle_start`, `dispatch`, `serve`, confinement, reaping and durable storage
//! remain outside this standalone std-only probe.
use std::collections::HashMap;
use std::env;
use std::fs;
use std::io::{self, Read, Write};
use std::os::fd::{AsRawFd, OwnedFd, RawFd};
use std::os::unix::net::UnixStream;
use std::os::unix::process::{CommandExt, ExitStatusExt};
use std::path::{Path, PathBuf};
use std::process::{self, Child, Command, Stdio};
use std::sync::{Arc, Condvar, Mutex};
use std::thread;
use std::time::Duration;

#[derive(Debug)]
enum Error {
    Io(io::Error),
    Framing(io::Error),
}

impl Error {
    fn kind(&self) -> io::ErrorKind {
        match self {
            Self::Io(err) | Self::Framing(err) => err.kind(),
        }
    }
}

impl From<io::Error> for Error {
    fn from(err: io::Error) -> Self {
        Self::Io(err)
    }
}

type Result<T> = std::result::Result<T, Error>;

struct StartRequest {
    builder: String,
    args: Vec<String>,
    env: HashMap<String, String>,
    tmp_dir_in_sandbox: String,
}

struct AdoptRequest {
    build_id: String,
}

struct KillRequest {
    build_id: String,
}

struct FinishRequest {
    build_id: String,
}

struct CleanupRequest {
    build_id: String,
}

struct Empty {}

struct AdoptReply {
    pid: i32,
    scratch_dir: String,
    exit_code: Option<i32>,
}

#[derive(Clone)]
struct ExitNotice {
    exit_code: i32,
}

type ExitState = (Mutex<Option<ExitNotice>>, Condvar);

struct Build {
    id: String,
    pid: i32,
    dir: PathBuf,
    sandbox_root: Option<PathBuf>,
    outputs: Vec<String>,
    exit: Arc<ExitState>,
}

struct Agent {
    current: Mutex<Option<Build>>,
    work: Mutex<()>,
    confinement: platform::Confinement,
    dedicated_uid: bool,
}

#[derive(Clone, Copy)]
struct Pid(i32);

impl Pid {
    fn from_raw(raw: i32) -> Option<Self> {
        (raw > 0).then_some(Self(raw))
    }
}

#[derive(Clone, Copy)]
enum Signal {
    KILL,
}

unsafe extern "C" {
    fn kill(pid: i32, sig: i32) -> i32;
}

fn kill_process_group(pgid: Pid, sig: Signal) -> io::Result<()> {
    let signum = match sig {
        Signal::KILL => 9,
    };
    // SAFETY: spawn_plain puts each builder in its own process group (pgid == pid).
    if unsafe { kill(-pgid.0, signum) } == 0 {
        Ok(())
    } else {
        Err(io::Error::last_os_error())
    }
}

fn kill_own_uid_processes() {
    unreachable!("dedicated_uid is false in this fixture");
}

fn msg(s: &str) -> Error {
    Error::Io(io::Error::other(s))
}

fn err_ctx(context: String) -> impl FnOnce(io::Error) -> Error {
    move |err| Error::Io(io::Error::other(format!("{context}: {err}")))
}

mod tracing {
    macro_rules! info {
        ($($tt:tt)*) => {};
    }
    pub(crate) use info;
}

mod platform {
    use super::*;

    #[derive(Default)]
    pub struct Confinement {
        pub kill_blocks: Mutex<usize>,
        pub finished: Mutex<Vec<(Option<PathBuf>, Vec<String>)>>,
        pub cleaned: Mutex<Vec<String>>,
    }

    impl Confinement {
        pub fn kill_block(&self) {
            *self.kill_blocks.lock().unwrap() += 1;
        }
    }

    pub fn confine(_: &mut Command, _: &StartRequest, _: &str) -> io::Result<()> {
        Ok(())
    }

    pub fn freeze_handle(_: &Confinement, _: &str, _: &UnixStream) -> Option<OwnedFd> {
        None
    }

    pub fn finish(c: &Confinement, root: Option<&Path>, outputs: &[String]) {
        c.finished
            .lock()
            .unwrap()
            .push((root.map(Path::to_path_buf), outputs.to_vec()));
    }

    pub fn cleanup(c: &Confinement, build: &Build) {
        c.cleaned.lock().unwrap().push(build.id.clone());
    }
}

const ERROR_UNKNOWN_BUILD: &str = "unknown";

mod reply {
    pub enum Reply {
        Adopt(super::AdoptReply),
        Exit(super::ExitNotice),
        Empty(super::Empty),
    }
}

mod framing {
    use super::*;

    pub fn send_error(mut conn: &UnixStream, error: &str) -> io::Result<()> {
        writeln!(conn, "{error}")
    }

    pub fn send_reply(mut conn: &UnixStream, reply: reply::Reply, fds: &[RawFd]) -> io::Result<()> {
        assert!(fds.is_empty());
        match reply {
            reply::Reply::Adopt(a) => {
                writeln!(conn, "adopt {} {} {:?}", a.pid, a.scratch_dir, a.exit_code)
            }
            reply::Reply::Exit(e) => writeln!(conn, "exit {}", e.exit_code),
            reply::Reply::Empty(Empty {}) => writeln!(conn, "empty"),
        }
    }
}

include!("agent.rs");

fn call_reply<F>(f: F) -> Result<String>
where
    F: FnOnce(&UnixStream) -> Result<()>,
{
    let (server, mut client) = UnixStream::pair()?;
    f(&server)?;
    drop(server);
    let mut response = String::new();
    client.read_to_string(&mut response)?;
    Ok(response)
}

fn adopt(agent: &Arc<Agent>, id: &str) -> Result<String> {
    call_reply(|server| {
        handle_adopt(
            agent,
            server,
            &AdoptRequest {
                build_id: id.into(),
            },
        )
    })
}

fn kill_build(agent: &Arc<Agent>, id: &str) -> Result<String> {
    call_reply(|server| {
        handle_kill(
            agent,
            server,
            &KillRequest {
                build_id: id.into(),
            },
        )
    })
}

fn finish_build(agent: &Arc<Agent>, id: &str) -> Result<String> {
    call_reply(|server| {
        handle_finish(
            agent,
            server,
            &FinishRequest {
                build_id: id.into(),
            },
        )
    })
}

fn cleanup_build(agent: &Arc<Agent>, id: &str) -> Result<String> {
    call_reply(|server| {
        handle_cleanup(
            agent,
            server,
            &CleanupRequest {
                build_id: id.into(),
            },
        )
    })
}

fn wait_for_ready(path: &Path) -> io::Result<String> {
    for _ in 0..500 {
        if let Ok(contents) = fs::read_to_string(path)
            && contents.ends_with('\n')
        {
            return Ok(contents);
        }
        thread::sleep(Duration::from_millis(10));
    }
    Err(io::Error::other("hold child did not report readiness"))
}

fn main() -> Result<()> {
    let args: Vec<_> = env::args().collect();
    let token = &args[2];
    if args[1] == "child" {
        let mut effects = fs::OpenOptions::new()
            .append(true)
            .create(true)
            .open("effects")?;
        writeln!(effects, "{token} {}", process::id())?;
        process::exit(17);
    }
    if args[1] == "hold" {
        let mut ready = fs::File::create(&args[3])?;
        writeln!(ready, "{token} {}", process::id())?;
        drop(ready);
        loop {
            thread::sleep(Duration::from_secs(60));
        }
    }

    let dir = env::current_dir()?;
    let mut env_check = HashMap::from([
        ("TMPDIR".into(), "/build".into()),
        ("SUB".into(), "/build/sub".into()),
        ("OTHER".into(), "/build2".into()),
    ]);
    rewrite_tmp_dir_env(&mut env_check, "/build", "/scratch/run");
    assert_eq!(env_check["TMPDIR"], "/scratch/run");
    assert_eq!(env_check["SUB"], "/scratch/run/sub");
    assert_eq!(env_check["OTHER"], "/build2");

    let req = StartRequest {
        builder: args[0].clone(),
        args: vec!["child".into(), token.clone()],
        tmp_dir_in_sandbox: "/build".into(),
        env: HashMap::from([("TMPDIR".into(), "/build".into())]),
    };
    let log = fs::File::create("log")?;
    let mut child = spawn_plain(&req, &dir, &log)?;
    let pid = child.id().cast_signed();
    let exit: Arc<ExitState> = Arc::default();
    let sandbox_root = dir.join("sandbox-root");
    let outputs = vec!["out".into()];
    // Registration and joining are supplied by this fixture. No Start handler
    // or platform reaper runs. The result exists only in the live agent slot.
    let agent = Arc::new(Agent {
        current: Mutex::new(Some(Build {
            id: token.clone(),
            dir: dir.clone(),
            pid,
            sandbox_root: Some(sandbox_root.clone()),
            outputs: outputs.clone(),
            exit: exit.clone(),
        })),
        work: Mutex::new(()),
        confinement: platform::Confinement::default(),
        dedicated_uid: false,
    });
    let (server, client) = UnixStream::pair()?;
    drop(client);
    let code = child.wait()?.code().unwrap();
    assert_eq!(code, 17);
    *exit.0.lock().unwrap() = Some(ExitNotice { exit_code: code });
    exit.1.notify_all();
    assert_eq!(
        notify_exit(&server, &exit).unwrap_err().kind(),
        io::ErrorKind::BrokenPipe
    );
    let effect = format!("{token} {pid}\n");
    assert_eq!(fs::read_to_string("effects")?, effect);
    assert_eq!(adopt(&agent, "other")?, "unknown\n");
    for _ in 0..2 {
        let response = adopt(&agent, token)?;
        assert_eq!(
            response,
            format!("adopt {pid} {} Some(17)\nexit 17\n", dir.display())
        );
        assert_eq!(fs::read_to_string("effects")?, effect);
    }
    println!("Tribuchet adopted the same child twice with one effect.");

    // Unknown IDs are rejected by kill, finish and cleanup without clearing the slot.
    assert_eq!(kill_build(&agent, "other")?, "unknown\n");
    assert_eq!(finish_build(&agent, "other")?, "unknown\n");
    assert_eq!(cleanup_build(&agent, "other")?, "unknown\n");
    assert_eq!(*agent.confinement.kill_blocks.lock().unwrap(), 0);

    // Finish sweeps and exposes outputs but retains the slot for re-adoption.
    assert_eq!(finish_build(&agent, token)?, "empty\n");
    assert_eq!(*agent.confinement.kill_blocks.lock().unwrap(), 1);
    assert_eq!(
        *agent.confinement.finished.lock().unwrap(),
        vec![(Some(sandbox_root), outputs)]
    );
    assert_eq!(
        adopt(&agent, token)?,
        format!("adopt {pid} {} Some(17)\nexit 17\n", dir.display())
    );

    // Cleanup removes the slot with no tombstone; a repeat cleanup is unknown
    // and an explicit plain launch repeats the effect.
    assert_eq!(cleanup_build(&agent, token)?, "empty\n");
    assert_eq!(*agent.confinement.kill_blocks.lock().unwrap(), 2);
    assert_eq!(*agent.confinement.cleaned.lock().unwrap(), vec![token.clone()]);
    assert_eq!(adopt(&agent, token)?, "unknown\n");
    assert_eq!(cleanup_build(&agent, token)?, "unknown\n");
    let mut second = spawn_plain(&req, &dir, &log)?;
    assert_eq!(second.wait()?.code(), Some(17));
    assert_eq!(
        fs::read_to_string("effects")?,
        format!("{effect}{token} {}\n", second.id())
    );
    println!("After cleanup, an explicit plain launch repeated the effect.");

    // Live cancellation: handle_kill stops the child process group while
    // keeping the build adoptable until handle_cleanup clears it.
    let cancel_token = "00000000000000000000000000000002";
    let ready_path = dir.join("hold-ready");
    let hold_req = StartRequest {
        builder: args[0].clone(),
        args: vec![
            "hold".into(),
            cancel_token.into(),
            ready_path.to_string_lossy().into_owned(),
        ],
        tmp_dir_in_sandbox: "/build".into(),
        env: HashMap::new(),
    };
    let mut held = spawn_plain(&hold_req, &dir, &log)?;
    let held_pid = held.id().cast_signed();
    let ready = wait_for_ready(&ready_path)?;
    assert_eq!(ready, format!("{cancel_token} {held_pid}\n"));
    let held_exit: Arc<ExitState> = Arc::default();
    *agent.current.lock().unwrap() = Some(Build {
        id: cancel_token.into(),
        dir: dir.clone(),
        pid: held_pid,
        sandbox_root: None,
        outputs: Vec::new(),
        exit: held_exit.clone(),
    });
    assert_eq!(kill_build(&agent, "other")?, "unknown\n");
    assert!(held.try_wait()?.is_none());
    assert_eq!(kill_build(&agent, cancel_token)?, "empty\n");
    let status = held.wait()?;
    assert_eq!(status.signal(), Some(9));
    let cancel_code = 128 + status.signal().unwrap();
    *held_exit.0.lock().unwrap() = Some(ExitNotice {
        exit_code: cancel_code,
    });
    held_exit.1.notify_all();
    let (cancel_server, cancel_client) = UnixStream::pair()?;
    drop(cancel_client);
    assert_eq!(
        notify_exit(&cancel_server, &held_exit).unwrap_err().kind(),
        io::ErrorKind::BrokenPipe
    );
    assert_eq!(
        adopt(&agent, cancel_token)?,
        format!("adopt {held_pid} {} Some(137)\nexit 137\n", dir.display())
    );
    assert_eq!(cleanup_build(&agent, cancel_token)?, "empty\n");
    assert_eq!(adopt(&agent, cancel_token)?, "unknown\n");
    println!("Tribuchet killed the live child, re-adopted its exit notice, and cleared it on cleanup.");
    Ok(())
}

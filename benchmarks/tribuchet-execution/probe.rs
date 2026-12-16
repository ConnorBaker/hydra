//! Exercise only the pinned plain spawn, adoption and exit-notice functions.
//! Fixture messages and a UnixStream pair replace protobuf and descriptor passing.
use std::collections::HashMap;
use std::env;
use std::fs;
use std::io::{self, Read, Result, Write};
use std::os::fd::{AsRawFd, OwnedFd, RawFd};
use std::os::unix::net::UnixStream;
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{self, Child, Command, Stdio};
use std::sync::{Arc, Condvar, Mutex};

struct StartRequest {
    builder: String,
    args: Vec<String>,
    env: HashMap<String, String>,
    tmp_dir_in_sandbox: String,
}

struct AdoptRequest {
    build_id: String,
}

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
    exit: Arc<ExitState>,
}

struct Agent {
    current: Mutex<Option<Build>>,
    confinement: (),
}

fn msg(s: &str) -> io::Error {
    io::Error::other(s)
}

fn err_ctx(context: String) -> impl FnOnce(io::Error) -> io::Error {
    move |err| io::Error::other(format!("{context}: {err}"))
}

mod platform {
    use super::*;

    pub fn confine(_: &mut Command, _: &StartRequest, _: &str) -> Result<()> {
        Ok(())
    }

    pub fn freeze_handle(_: &(), _: &str, _: &UnixStream) -> Option<OwnedFd> {
        None
    }
}

const ERROR_UNKNOWN_BUILD: &str = "unknown";

mod reply {
    pub enum Reply {
        Adopt(super::AdoptReply),
        Exit(super::ExitNotice),
    }
}

mod framing {
    use super::*;

    pub fn send_error(mut conn: &UnixStream, error: &str) -> Result<()> {
        writeln!(conn, "{error}")
    }

    pub fn send_reply(mut conn: &UnixStream, reply: reply::Reply, fds: &[RawFd]) -> Result<()> {
        assert!(fds.is_empty());
        match reply {
            reply::Reply::Adopt(a) => {
                writeln!(conn, "adopt {} {} {:?}", a.pid, a.scratch_dir, a.exit_code)
            }
            reply::Reply::Exit(e) => writeln!(conn, "exit {}", e.exit_code),
        }
    }
}

include!("agent.rs");

fn adopt(agent: &Arc<Agent>, id: &str) -> Result<String> {
    let (server, mut client) = UnixStream::pair()?;
    handle_adopt(
        agent,
        &server,
        &AdoptRequest {
            build_id: id.into(),
        },
    )?;
    drop(server);
    let mut response = String::new();
    client.read_to_string(&mut response)?;
    Ok(response)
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

    let dir = env::current_dir()?;
    let req = StartRequest {
        builder: args[0].clone(),
        args: vec!["child".into(), token.clone()],
        tmp_dir_in_sandbox: "/build".into(),
        env: HashMap::new(),
    };
    let log = fs::File::create("log")?;
    let mut child = spawn_plain(&req, &dir, &log)?;
    let pid = child.id().cast_signed();
    let exit: Arc<ExitState> = Arc::default();
    // Registration and joining are supplied by this fixture. No Start handler
    // or platform reaper runs. The result exists only in the live agent slot.
    let agent = Arc::new(Agent {
        current: Mutex::new(Some(Build {
            id: token.clone(),
            dir: dir.clone(),
            pid,
            exit: exit.clone(),
        })),
        confinement: (),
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

    // Counterexample after fixture slot loss. A bare spawn carries no fence.
    agent.current.lock().unwrap().take();
    assert_eq!(adopt(&agent, token)?, "unknown\n");
    let mut second = spawn_plain(&req, &dir, &log)?;
    assert_eq!(second.wait()?.code(), Some(17));
    assert_eq!(
        fs::read_to_string("effects")?,
        format!("{effect}{token} {}\n", second.id())
    );
    println!("After slot loss, an explicit plain launch repeated the effect.");
    Ok(())
}

//! Read-only advice for at least two dedicated managed Nix build units.
//! The caller owns registration, identity checks, permission to act,
//! deadlines and independent bounded thaw. A private pipe carries one
//! tab-separated active set per tick, each member (invocation, start µs,
//! absolute path, owned). "clear" means release any private hold.
//! "hold\tID" names the sole suggested follower, never authority to
//! act or to extend its deadline.

use std::collections::{HashSet, VecDeque};
use std::fs;
use std::io::{self, BufRead, Write};
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

// These modules are supplied at build time by package.nix.
#[rustfmt::skip]
mod fsutil;
#[rustfmt::skip]
mod memory;
#[rustfmt::skip]
mod policy;
#[rustfmt::skip]
mod sample;
use sample::{mean, stat_state};
#[cfg(test)]
mod tests;

use fsutil::stat_field;
use policy::{Action, Build, Policy};

#[derive(PartialEq, Eq)]
struct Target {
    key: String,
    order: u64,
    path: PathBuf,
    inode: u64,
}

struct Sample {
    target: Target,
    owned: bool,
    runnable: u32,
    cpu: u64,
    frozen: u64,
    memory: memory::Held,
}

fn read(dir: &Path, name: &str) -> Option<String> {
    fs::read_to_string(dir.join(name)).ok()
}

// Reject a missing thread, unreadable name or mismatched membership.
// Thread observations aren't an atomic snapshot.
fn runnable(dir: &Path, relative: &str, proc: &Path) -> Option<u32> {
    let mut seen = HashSet::new();
    let mut count = 0;
    for id in read(dir, "cgroup.threads")?.lines() {
        let tid = id.parse::<u32>().ok()?;
        if tid == 0 || !seen.insert(tid) {
            return None;
        }
        let task = proc.join(tid.to_string());
        let stat = read(&task, "stat")?;
        if !stat.starts_with(&format!("{tid} (")) {
            return None;
        }
        let state = stat_state(&stat)?;
        if read(&task, "cgroup")?.trim_end() != format!("0::{relative}") {
            return None;
        }
        match state {
            'R' => count += 1,
            'S' | 'D' | 'I' | 'Z' | 'T' | 't' | 'X' | 'P' => (),
            _ => return None,
        }
    }
    (!seen.is_empty()).then_some(count)
}

fn observe(fields: &[&str], roots: &memory::Roots, proc: &Path) -> Option<Sample> {
    let &[key, order, path, flag] = fields else {
        return None;
    };
    let order = order.parse::<u64>().ok()?;
    let owned = match flag {
        "0" => false,
        "1" => true,
        _ => return None,
    };
    let relative = path.strip_prefix("/sys/fs/cgroup")?;
    let suffix = relative
        .strip_prefix("/system.slice/hydra-build-")?
        .strip_suffix(".service")?;
    if key.len() != 32
        || !key
            .bytes()
            .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
        || key.bytes().all(|b| b == b'0')
        || order == 0
        || !suffix
            .split('-')
            .all(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
    {
        return None;
    }
    let path = roots.cgroup.join(relative.strip_prefix('/')?);
    let inode = fs::metadata(&path).ok()?.ino();
    let events = read(&path, "cgroup.events")?;
    if stat_field(&events, "populated")? != 1
        || stat_field(&events, "frozen")? != u64::from(owned)
        || read(&path, "cgroup.freeze")?.trim() != flag
        || stat_field(&read(&path, "cgroup.stat")?, "nr_descendants")? != 0
    {
        return None;
    }
    let frozen = stat_field(&read(&path, "cgroup.stat.local")?, "frozen_usec")?;
    let cpu = stat_field(&read(&path, "cpu.stat")?, "usage_usec")?;
    let runnable = runnable(&path, relative, proc)?;
    // The only non-root ancestor is system.slice. Distinguish its
    // explicit "max" from a missing cap before using Budget.
    let cap = read(path.parent()?, "memory.max")?;
    if cap.trim() != "max" {
        cap.trim().parse::<u64>().ok()?;
    }
    let memory = memory::held(&path, roots)?;
    memory.current?;
    if fs::metadata(&path).ok()?.ino() != inode {
        return None;
    }
    Some(Sample {
        target: Target {
            key: key.into(),
            order,
            path,
            inode,
        },
        owned,
        runnable,
        cpu,
        frozen,
        memory,
    })
}

// A fresh process cannot inherit holds. A failed, delayed or resized
// observation ends the entire active set's trace, including the policy's
// saturation history.
struct Trace {
    policy: Policy,
    last: Instant,
    members: Vec<Sample>,
    windows: Vec<VecDeque<u32>>,
    hold: Option<String>,
}

fn tick(
    trace: &mut Option<Trace>,
    cpus: u32,
    now: Instant,
    line: &str,
    roots: &memory::Roots,
    proc: &Path,
) -> Option<String> {
    let previous = trace.take();
    let fields: Vec<_> = line.split('\t').collect();
    if fields.len() < 8 || fields.len() % 4 != 0 {
        return None;
    }
    let mut members = fields
        .chunks_exact(4)
        .map(|chunk| observe(chunk, roots, proc))
        .collect::<Option<Vec<_>>>()?;
    members.sort_by(|a, b| a.target.key.cmp(&b.target.key));
    if members
        .windows(2)
        .any(|pair| pair[0].target.key == pair[1].target.key)
    {
        return None;
    }
    let mut inodes = HashSet::with_capacity(members.len());
    if !members.iter().all(|m| inodes.insert(m.target.inode)) {
        return None;
    }
    let mut budget = memory::Budget::new(Some(memory::available(roots)?));
    let (mut policy, mut windows) = if let Some(prev) = previous {
        let elapsed = now.checked_duration_since(prev.last)?;
        if !(Duration::from_millis(100)..=Duration::from_millis(500)).contains(&elapsed)
            || members.len() != prev.members.len()
        {
            return None;
        }
        for (a, b) in members.iter().zip(&prev.members) {
            if a.target != b.target
                || a.cpu < b.cpu
                || a.frozen < b.frozen
                || a.owned != (prev.hold.as_ref() == Some(&a.target.key))
                || (!a.owned && !b.owned && a.frozen != b.frozen)
            {
                return None;
            }
        }
        (prev.policy, prev.windows)
    } else {
        if members.iter().any(|m| m.owned) {
            return None;
        }
        (Policy::new(cpus), vec![VecDeque::new(); members.len()])
    };
    let builds: Vec<_> = members
        .iter()
        .zip(&mut windows)
        .map(|(m, window)| {
            if window.len() == 5 {
                window.pop_front();
            }
            window.push_back(m.runnable);
            Build {
                key: &m.target.key,
                order: m.target.order,
                eligible: true,
                runnable: m.runnable,
                mean: mean(window),
                frozen: m.owned,
            }
        })
        .collect();
    let actions = policy.step(now, &builds);
    let suggested = match actions.as_slice() {
        [] => members.iter().find(|m| m.owned),
        _ if actions.iter().all(|a| matches!(a, Action::Freeze(_))) => {
            if let Some(m) = members.iter().find(|m| m.owned) {
                Some(m)
            } else {
                let key = actions[0].key();
                Some(members.iter().find(|m| m.target.key == key)?)
            }
        }
        _ if actions.iter().all(|a| matches!(a, Action::Thaw(_))) => None,
        _ => return None,
    };
    let hold = if let Some(m) = suggested {
        if policy.leader()? == m.target.key || !budget.take(Some(&m.memory)) {
            return None;
        }
        Some(m.target.key.clone())
    } else {
        None
    };
    *trace = Some(Trace {
        policy,
        last: now,
        members,
        windows,
        hold: hold.clone(),
    });
    hold
}

fn main() -> io::Result<()> {
    let cpus = std::env::args()
        .nth(1)
        .and_then(|s| s.parse::<u32>().ok())
        .filter(|&n| n > 0)
        .ok_or(io::ErrorKind::InvalidInput)?;
    let roots = memory::Roots::system();
    let mut trace = None;
    let mut output = io::stdout().lock();
    for line in io::stdin().lock().lines() {
        let line = line?;
        match tick(
            &mut trace,
            cpus,
            Instant::now(),
            &line,
            &roots,
            Path::new("/proc"),
        ) {
            Some(key) => writeln!(output, "hold\t{key}")?,
            None => writeln!(output, "clear")?,
        }
        output.flush()?;
    }
    Ok(())
}

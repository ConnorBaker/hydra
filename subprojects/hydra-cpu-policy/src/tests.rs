//! All proc and cgroup reads here use ordinary files in the build directory.
use super::*;

const FIRST: &str = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
const SECOND: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
const THIRD: &str = "cccccccccccccccccccccccccccccccc";

fn directory(number: u32) -> String {
    format!("/system.slice/hydra-build-12-{number}.service")
}

fn line(owned: u8) -> String {
    format!(
        "{FIRST}\t1\t/sys/fs/cgroup{}\t0\t{SECOND}\t2\t/sys/fs/cgroup{}\t{owned}",
        directory(1),
        directory(2)
    )
}

fn line3(owned_second: u8, owned_third: u8) -> String {
    format!(
        "{}\t{THIRD}\t3\t/sys/fs/cgroup{}\t{owned_third}",
        line(owned_second),
        directory(3)
    )
}

struct Fixture {
    roots: memory::Roots,
    proc: PathBuf,
    now: Instant,
    trace: Option<Trace>,
}

fn holds(keys: &[&str]) -> BTreeSet<String> {
    keys.iter().map(|&k| k.to_string()).collect()
}

impl Fixture {
    fn new(name: &str) -> Self {
        Self::new_with_units(name, 2)
    }

    fn new_with_units(name: &str, units: u32) -> Self {
        let base = PathBuf::from(format!("fixture-{name}-{}", std::process::id()));
        fs::create_dir(&base).unwrap();
        let roots = memory::Roots::under(&base);
        let proc = base.join("proc");
        fs::write(&roots.meminfo, "MemAvailable: 1 kB").unwrap();
        for unit in 1..=units {
            let relative = directory(unit);
            let group = base.join(&relative[1..]);
            fs::create_dir_all(&group).unwrap();
            let mut threads = String::new();
            for i in 0..4 {
                let tid = unit * 10 + i;
                let task = proc.join(tid.to_string());
                fs::create_dir_all(&task).unwrap();
                fs::write(task.join("stat"), format!("{tid} (x) y) R 0")).unwrap();
                fs::write(task.join("cgroup"), format!("0::{relative}\n")).unwrap();
                threads.push_str(&format!("{tid}\n"));
            }
            fs::write(group.join("cgroup.threads"), threads).unwrap();
            for (name, value) in [
                ("cgroup.stat", "nr_descendants 0"),
                ("cgroup.stat.local", "frozen_usec 0"),
                ("cgroup.events", "populated 1\nfrozen 0"),
                ("cgroup.freeze", "0"),
                ("cpu.stat", "usage_usec 1"),
                ("memory.current", "100"),
                ("memory.stat", "inactive_file 0\nactive_file 0"),
            ] {
                fs::write(group.join(name), value).unwrap();
            }
        }
        fs::write(base.join("system.slice/memory.max"), "max").unwrap();
        Self {
            roots,
            proc,
            now: Instant::now(),
            trace: None,
        }
    }

    fn sample(&mut self, pair: &str) -> BTreeSet<String> {
        self.now += Duration::from_millis(200);
        tick(&mut self.trace, 2, self.now, pair, &self.roots, &self.proc)
    }
    fn warm(&mut self) {
        for _ in 0..25 {
            assert!(self.sample(&line(0)).is_empty());
        }
    }
    fn unit_dir(&self, unit: u32) -> PathBuf {
        self.roots.cgroup.join(&directory(unit)[1..])
    }
    fn follower(&self) -> PathBuf {
        self.unit_dir(2)
    }
    fn set_frozen(&self, unit: u32, frozen: bool) {
        let flag = if frozen { "1" } else { "0" };
        let dir = self.unit_dir(unit);
        fs::write(dir.join("cgroup.freeze"), flag).unwrap();
        fs::write(dir.join("cgroup.events"), format!("populated 1\nfrozen {flag}")).unwrap();
    }
    fn frozen(&self) {
        self.set_frozen(2, true);
    }
}
impl Drop for Fixture {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.roots.cgroup).unwrap();
    }
}

#[test]
fn follow_age_then_release_on_slack() {
    let mut f = Fixture::new("pair");
    f.warm();
    assert_eq!(f.sample(&line(0)), holds(&[SECOND]));
    f.frozen();
    assert_eq!(f.sample(&line(1)), holds(&[SECOND]));
    for tid in 10..13 {
        fs::write(f.proc.join(format!("{tid}/stat")), format!("{tid} (x) S 0")).unwrap();
    }
    assert!(f.sample(&line(1)).is_empty());
    assert!(f.trace.is_some());
}

#[test]
fn do_not_inherit_or_bridge_a_gap() {
    let mut f = Fixture::new("gap");
    f.warm();
    f.now += Duration::from_secs(1);
    assert!(f.sample(&line(0)).is_empty());
    assert!(f.trace.is_none());
    f.warm();
    assert!(f.sample(&line(0).replace(SECOND, &"c".repeat(32))).is_empty());
    assert!(f.trace.is_none());
    f.frozen();
    assert!(f.sample(&line(1)).is_empty());
    assert!(f.trace.is_none());
}

#[test]
fn incomplete_membership_or_missing_counter_clears_the_trace() {
    let mut f = Fixture::new("membership");
    f.warm();
    let task = f.proc.join("22/cgroup");
    fs::write(&task, "0::/other").unwrap();
    assert!(f.sample(&line(0)).is_empty());
    assert!(f.trace.is_none());
    fs::write(task, format!("0::{}", directory(2))).unwrap();
    f.sample(&line(0));
    assert!(f.trace.is_some());
    fs::remove_file(f.follower().join("cgroup.stat.local")).unwrap();
    assert!(f.sample(&line(0)).is_empty());
    assert!(f.trace.is_none());
}

#[test]
fn check_memory_before_and_during_a_hold() {
    let mut f = Fixture::new("memory");
    f.warm();
    fs::write(f.roots.cgroup.join("system.slice/memory.max"), "250").unwrap();
    fs::write(f.roots.cgroup.join("system.slice/memory.current"), "200").unwrap();
    assert!(f.sample(&line(0)).is_empty());
    assert!(f.trace.is_none());
    fs::write(f.roots.cgroup.join("system.slice/memory.max"), "300").unwrap();
    f.warm();
    assert_eq!(f.sample(&line(0)), holds(&[SECOND]));
    f.frozen();
    fs::write(&f.roots.meminfo, "MemAvailable: 0 kB").unwrap();
    assert!(f.sample(&line(1)).is_empty());
    assert!(f.trace.is_none());
}

#[test]
fn three_units_follow_resize_and_release_on_slack() {
    let mut f = Fixture::new_with_units("triple", 3);
    for _ in 0..25 {
        assert!(f.sample(&line3(0, 0)).is_empty());
    }
    // Both followers (SECOND, THIRD) are sustained parallel; multi-hold requests both.
    assert_eq!(f.sample(&line3(0, 0)), holds(&[SECOND, THIRD]));
    f.set_frozen(2, true);
    f.set_frozen(3, true);
    // Subsequent tick stays stably held on both followers when line3(1, 1) is reported.
    assert_eq!(f.sample(&line3(1, 1)), holds(&[SECOND, THIRD]));
    // Memory budget fitting only 1 follower (300 cap, 200 current, 100 per unit)
    // rejects a 2-follower hold and clears the trace.
    fs::write(f.roots.cgroup.join("system.slice/memory.max"), "300").unwrap();
    fs::write(f.roots.cgroup.join("system.slice/memory.current"), "200").unwrap();
    assert!(f.sample(&line3(1, 1)).is_empty());
    assert!(f.trace.is_none());
    // Restore budget and re-establish both holds to test slack release.
    fs::write(f.roots.cgroup.join("system.slice/memory.max"), "max").unwrap();
    fs::remove_file(f.roots.cgroup.join("system.slice/memory.current")).unwrap();
    f.set_frozen(2, false);
    f.set_frozen(3, false);
    for _ in 0..25 {
        assert!(f.sample(&line3(0, 0)).is_empty());
    }
    assert_eq!(f.sample(&line3(0, 0)), holds(&[SECOND, THIRD]));
    f.set_frozen(2, true);
    f.set_frozen(3, true);
    assert_eq!(f.sample(&line3(1, 1)), holds(&[SECOND, THIRD]));
    // When the leader leaves slack, both held followers are cleared while keeping the trace.
    for tid in 10..13 {
        fs::write(f.proc.join(format!("{tid}/stat")), format!("{tid} (x) S 0")).unwrap();
    }
    assert!(f.sample(&line3(1, 1)).is_empty());
    assert!(f.trace.is_some());
    // Resizing the active set from 3 back to 2 clears the trace.
    assert!(f.sample(&line(0)).is_empty());
    assert!(f.trace.is_none());
    // Odd field count and duplicate inode/key are rejected.
    let mut bad_fields = line3(0, 0);
    bad_fields.push_str("\textra");
    assert!(f.sample(&bad_fields).is_empty());
    assert!(f.trace.is_none());
    let dup_inode = format!(
        "{FIRST}\t1\t/sys/fs/cgroup{}\t0\t{SECOND}\t2\t/sys/fs/cgroup{}\t0\t{THIRD}\t3\t/sys/fs/cgroup{}\t0",
        directory(1),
        directory(2),
        directory(1)
    );
    assert!(f.sample(&dup_inode).is_empty());
    assert!(f.trace.is_none());
}

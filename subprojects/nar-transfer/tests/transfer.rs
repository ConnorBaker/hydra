use std::env;
use std::fs;
use std::os::unix::fs::{PermissionsExt, symlink};
use std::path::Path;
use std::process::{Command, Output};

use hydra_nar_transfer::Manifest;
use sha2::{Digest, Sha256};

fn transfer(args: &[&Path]) -> Output {
    let binary =
        option_env!("HYDRA_NAR_TRANSFER_EXE").unwrap_or(env!("CARGO_BIN_EXE_hydra-nar-transfer"));
    Command::new(binary).args(args).output().unwrap()
}

fn checked(output: Output) -> Vec<u8> {
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    output.stdout
}

fn nix_dump(tree: &Path) -> Vec<u8> {
    let nix_store = env::var_os("NIX_STORE_EXE").expect("supply the pinned nix-store executable");
    checked(
        Command::new(nix_store)
            .env("NIX_CONFIG", "plugin-files =\n")
            .arg("--dump")
            .arg(tree)
            .output()
            .unwrap(),
    )
}

fn identity(nar: &[u8]) -> (String, String) {
    (hex::encode(Sha256::digest(nar)), nar.len().to_string())
}

#[test]
fn transfer_matches_nix_and_only_requests_missing_frames() {
    let directory = tempfile::tempdir().unwrap();
    let tree = directory.path().join("tree");
    let sender = directory.path().join("sender");
    let receiver = directory.path().join("receiver");
    let first = directory.path().join("first.manifest");
    let second = directory.path().join("second.manifest");
    let archive = directory.path().join("final.nar");
    fs::create_dir_all(tree.join("nested")).unwrap();
    fs::create_dir(&receiver).unwrap();
    let mut contents = vec![0; 5 << 20];
    blake3::Hasher::new().finalize_xof().fill(&mut contents);
    fs::write(tree.join("nested/member"), contents).unwrap();
    let executable = tree.join("executable");
    fs::write(&executable, b"fixture\n").unwrap();
    fs::set_permissions(&executable, fs::Permissions::from_mode(0o755)).unwrap();
    symlink("nested/member", tree.join("symlink")).unwrap();

    let original = nix_dump(&tree);
    let (sha, bytes) = identity(&original);
    checked(transfer(&[Path::new("pack"), &tree, &first, &sender]));
    let find_missing = |manifest, digest: &str, count: &str| {
        String::from_utf8(checked(transfer(&[
            Path::new("need"),
            manifest,
            &receiver,
            Path::new(digest),
            Path::new(count),
        ])))
        .unwrap()
    };
    let missing = find_missing(&first, &sha, &bytes);
    assert!(missing.lines().count() > 10);
    for frame in missing.lines() {
        fs::copy(sender.join(frame), receiver.join(frame)).unwrap();
    }
    assert!(find_missing(&first, &sha, &bytes).is_empty());
    let restore = |manifest, digest: &str, count: &str, output| {
        transfer(&[
            Path::new("restore"),
            manifest,
            &receiver,
            Path::new(digest),
            Path::new(count),
            output,
        ])
    };
    checked(restore(&first, &sha, &bytes, &archive));
    assert_eq!(fs::read(&archive).unwrap(), original);
    assert!(!restore(&first, &sha, &bytes, &archive).status.success());

    fs::rename(tree.join("nested/member"), tree.join("nested/new")).unwrap();
    fs::remove_file(tree.join("symlink")).unwrap();
    symlink("nested/new", tree.join("symlink")).unwrap();
    let changed = nix_dump(&tree);
    let (changed_sha, changed_bytes) = identity(&changed);
    checked(transfer(&[Path::new("pack"), &tree, &second, &sender]));
    let missing_again = find_missing(&second, &changed_sha, &changed_bytes);
    assert!(missing_again.lines().count() > 0);
    assert!(missing_again.lines().count() * 4 < missing.lines().count());
    for frame in missing_again.lines() {
        fs::copy(sender.join(frame), receiver.join(frame)).unwrap();
    }
    let next_archive = directory.path().join("changed.nar");
    assert!(
        !restore(&second, &sha, &bytes, &next_archive)
            .status
            .success()
    );
    assert!(!next_archive.exists());
    checked(restore(
        &second,
        &changed_sha,
        &changed_bytes,
        &next_archive,
    ));
    assert_eq!(fs::read(&next_archive).unwrap(), changed);

    let changed_frame = missing_again.lines().next().unwrap();
    fs::write(receiver.join(changed_frame), b"corrupt zstd frame").unwrap();
    assert_eq!(
        find_missing(&second, &changed_sha, &changed_bytes),
        format!("{changed_frame}\n")
    );
    let rejected = directory.path().join("rejected.nar");
    assert!(
        !restore(&second, &changed_sha, &changed_bytes, &rejected)
            .status
            .success()
    );
    assert!(!rejected.exists());
    fs::remove_file(receiver.join(changed_frame)).unwrap();
    assert!(
        !restore(&second, &changed_sha, &changed_bytes, &rejected)
            .status
            .success()
    );
    assert!(!rejected.exists());

    fs::copy(sender.join(changed_frame), receiver.join(changed_frame)).unwrap();
    let malformed = directory.path().join("malformed.manifest");
    let bytes = fs::read(&second).unwrap();
    let mut reversed = bytes.clone();
    let (first_chunk, rest) = reversed[52..].split_at_mut(36);
    first_chunk.swap_with_slice(&mut rest[..36]);
    assert!(Manifest::read(reversed.as_slice()).is_ok());
    fs::write(&malformed, reversed).unwrap();
    assert!(
        !restore(&malformed, &changed_sha, &changed_bytes, &rejected)
            .status
            .success()
    );
    assert!(!rejected.exists());

    let mut oversized = bytes.clone();
    oversized[48..52].copy_from_slice(&u32::MAX.to_le_bytes());
    assert!(Manifest::read(oversized.as_slice()).is_err());
    let mut trailing = bytes.clone();
    trailing.push(0);
    assert!(Manifest::read(trailing.as_slice()).is_err());
    assert!(Manifest::read(&bytes[..bytes.len() - 1]).is_err());
}

#[test]
fn shared_frame_bytes_depend_on_the_receiving_cache_at_copy_time() {
    use std::collections::BTreeSet;
    use std::path::PathBuf;

    struct Archive {
        recipe: PathBuf,
        nar: Vec<u8>,
        sha: String,
        bytes: String,
        hashes: BTreeSet<String>,
    }

    let directory = tempfile::tempdir().unwrap();
    let base = directory.path();
    let sender = base.join("sender");
    let receiver = base.join("receiver");
    fs::create_dir(&receiver).unwrap();
    let mut body = vec![0; 1 << 20];
    blake3::Hasher::new().finalize_xof().fill(&mut body);

    // Repeat the body inside one archive and across two distinct archives.
    // Keep both inputs and the sender's encoded frames fixed for every trial.
    let prepare = |name: &str, members: &[&str]| {
        let tree = base.join(name);
        fs::create_dir(&tree).unwrap();
        for member in members {
            fs::write(tree.join(member), &body).unwrap();
        }
        let nar = nix_dump(&tree);
        let (sha, bytes) = identity(&nar);
        let recipe = base.join(format!("{name}.manifest"));
        checked(transfer(&[Path::new("pack"), &tree, &recipe, &sender]));
        let manifest = Manifest::read(fs::File::open(&recipe).unwrap()).unwrap();
        let hashes = manifest
            .chunks()
            .iter()
            .map(|c| hex::encode(c.hash()))
            .collect::<BTreeSet<_>>();
        if members.len() > 1 {
            assert!(hashes.len() < manifest.chunks().len());
        }
        Archive {
            recipe,
            nar,
            sha,
            bytes,
            hashes,
        }
    };
    let left = prepare("left", &["one", "two"]);
    let right = prepare("right", &["other"]);
    assert_ne!(left.sha, right.sha);

    let missing = |archive: &Archive| {
        let lines = String::from_utf8(checked(transfer(&[
            Path::new("need"),
            &archive.recipe,
            &receiver,
            Path::new(&archive.sha),
            Path::new(&archive.bytes),
        ])))
        .unwrap();
        let wanted = lines.lines().map(str::to_owned).collect::<BTreeSet<_>>();
        assert_eq!(wanted.len(), lines.lines().count());
        wanted
    };
    let frame_bytes = |hashes: &BTreeSet<String>| -> u64 {
        hashes
            .iter()
            .map(|h| fs::metadata(sender.join(h)).unwrap().len())
            .sum()
    };
    let copy = |hashes: &BTreeSet<String>| -> u64 {
        hashes
            .iter()
            .map(|h| fs::copy(sender.join(h), receiver.join(h)).unwrap())
            .sum()
    };

    // One cold observation. Adding separate predictions charges shared frames twice.
    let a = missing(&left);
    let b = missing(&right);
    assert_eq!(a, left.hashes);
    assert_eq!(b, right.hashes);
    let cold = frame_bytes(&(&a | &b));
    let shared = &a & &b;
    let shared_bytes = frame_bytes(&shared);
    assert!(shared_bytes > 0);
    assert_eq!(frame_bytes(&a) + frame_bytes(&b), cold + shared_bytes);
    let first = copy(&a);
    let remaining = missing(&right);
    assert_eq!(remaining, &b - &a);
    let second = copy(&remaining);
    assert!(second > 0 && second < frame_bytes(&b));
    assert_eq!(first + second, cold);

    // A zero prediction goes stale when one shared frame changes in place.
    for item in [&left, &right] {
        assert!(missing(item).is_empty());
    }
    let hash = shared.first().unwrap();
    let path = receiver.join(hash);
    let mut damaged = fs::read(&path).unwrap();
    damaged[0] ^= 1;
    fs::write(path, damaged).unwrap();
    let repair = BTreeSet::from([hash.clone()]);
    let restore = |archive: &Archive, output: &Path| {
        transfer(&[
            Path::new("restore"),
            &archive.recipe,
            &receiver,
            Path::new(&archive.sha),
            Path::new(&archive.bytes),
            output,
        ])
    };
    for archive in [&left, &right] {
        assert_eq!(missing(archive), repair);
        let output = archive.recipe.with_extension("nar");
        assert!(!restore(archive, &output).status.success());
        assert!(!output.exists());
    }
    let retry = copy(&repair);
    assert_eq!(retry, frame_bytes(&repair));
    assert!(retry > 0);
    for archive in [&left, &right] {
        assert!(missing(archive).is_empty());
        let output = archive.recipe.with_extension("nar");
        checked(restore(archive, &output));
        assert_eq!(fs::read(output).unwrap(), archive.nar);
    }
    // File payloads only. Manifests, requests and network framing are excluded.
    println!(
        "zstd frame bytes: cold={cold} shared={shared_bytes} first={first} second={second} repair={retry}"
    );
}

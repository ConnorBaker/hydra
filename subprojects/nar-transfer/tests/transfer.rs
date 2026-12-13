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

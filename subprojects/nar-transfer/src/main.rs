use std::collections::HashSet;
use std::env;
use std::ffi::OsStr;
use std::fs::{self, File};
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use hydra_nar_transfer::{Chunk, Identity, Manifest, pack};
use tempfile::NamedTempFile;

fn frame_path(directory: &Path, chunk: Chunk) -> PathBuf {
    directory.join(hex::encode(chunk.hash()))
}

fn load_frame(directory: &Path, chunk: Chunk) -> io::Result<Vec<u8>> {
    let file = File::open(frame_path(directory, chunk))?;
    let mut frame = Vec::new();
    file.take(chunk.frame_limit() as u64 + 1)
        .read_to_end(&mut frame)?;
    if frame.len() > chunk.frame_limit() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "compressed file exceeds its frame limit",
        ));
    }
    Ok(frame)
}

fn valid_frame(directory: &Path, chunk: Chunk) -> bool {
    load_frame(directory, chunk)
        .and_then(|frame| chunk.decode(&frame))
        .is_ok()
}

fn staged_file(path: &Path) -> io::Result<NamedTempFile> {
    NamedTempFile::new_in(
        path.parent()
            .filter(|dir| !dir.as_os_str().is_empty())
            .unwrap_or_else(|| Path::new(".")),
    )
}

fn store_frame(directory: &Path, chunk: Chunk, raw: &[u8]) -> io::Result<()> {
    if valid_frame(directory, chunk) {
        return Ok(());
    }
    let path = frame_path(directory, chunk);
    let mut file = staged_file(&path)?;
    file.write_all(&chunk.encode(raw)?)?;
    file.persist(path)?;
    Ok(())
}

fn pack_tree(tree: &Path, manifest_path: &Path, frames: &Path) -> io::Result<()> {
    fs::create_dir_all(frames)?;
    let manifest = pack(tree, |chunk, raw| store_frame(frames, chunk, raw))?;
    let mut staged = staged_file(manifest_path)?;
    manifest.write(&mut staged)?;
    staged.persist_noclobber(manifest_path)?;
    let identity = manifest.identity();
    println!("{} {}", hex::encode(identity.sha256), identity.bytes);
    Ok(())
}

fn read_expected(
    manifest: &Path,
    sha256: &OsStr,
    bytes: &OsStr,
) -> io::Result<(Manifest, Identity)> {
    let mut expected = Identity {
        sha256: [0; 32],
        bytes: bytes
            .to_str()
            .and_then(|value| value.parse().ok())
            .ok_or_else(|| usage("expected a decimal NAR length"))?,
    };
    hex::decode_to_slice(sha256.as_encoded_bytes(), &mut expected.sha256)
        .map_err(|_| usage("expected a 64-digit hexadecimal SHA-256 digest"))?;
    let manifest = Manifest::read(File::open(manifest)?)?;
    if manifest.identity() != expected {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "manifest does not name the expected NAR",
        ));
    }
    Ok((manifest, expected))
}

fn need(manifest: &Path, frames: &Path, sha256: &OsStr, bytes: &OsStr) -> io::Result<()> {
    let (manifest, _) = read_expected(manifest, sha256, bytes)?;
    let mut seen = HashSet::new();
    for chunk in manifest.chunks() {
        if seen.insert(chunk.hash()) && !valid_frame(frames, *chunk) {
            println!("{}", hex::encode(chunk.hash()));
        }
    }
    Ok(())
}

fn restore(
    manifest: &Path,
    frames: &Path,
    sha256: &OsStr,
    bytes: &OsStr,
    output: &Path,
) -> io::Result<()> {
    let (manifest, expected) = read_expected(manifest, sha256, bytes)?;
    let mut staged = staged_file(output)?;
    manifest.assemble(expected, |chunk| load_frame(frames, chunk), &mut staged)?;
    staged.persist_noclobber(output)?;
    Ok(())
}

fn usage(message: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidInput, message)
}

fn run() -> io::Result<()> {
    let arguments: Vec<_> = env::args_os().skip(1).collect();
    match arguments.as_slice() {
        [verb, tree, manifest, frames] if verb == "pack" => {
            pack_tree(tree.as_ref(), manifest.as_ref(), frames.as_ref())
        }
        [verb, manifest, frames, sha256, bytes] if verb == "need" => {
            need(manifest.as_ref(), frames.as_ref(), sha256, bytes)
        }
        [verb, manifest, frames, sha256, bytes, output] if verb == "restore" => restore(
            manifest.as_ref(),
            frames.as_ref(),
            sha256,
            bytes,
            output.as_ref(),
        ),
        _ => Err(usage(
            "pack TREE MANIFEST FRAMES | need MANIFEST FRAMES SHA256 BYTES | restore MANIFEST FRAMES SHA256 BYTES OUTPUT",
        )),
    }
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("hydra-nar-transfer: {error}");
            ExitCode::FAILURE
        }
    }
}

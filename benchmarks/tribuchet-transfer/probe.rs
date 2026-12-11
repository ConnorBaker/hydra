//! Benchmark harness compiled inside the pinned Tribuchet workspace. Its
//! transfers are local cache operations followed by verified reconstruction.
#![allow(dead_code)]

mod chunker;
mod chunkstore;
mod nar {
    pub use crate::nar_pack as pack;
}
#[path = "nar/pack.rs"]
pub mod nar_pack;
mod proto {
    pub const MAX_NAR_BYTES: u64 = 64 * 1024 * 1024 * 1024;
}
mod rt {
    pub fn name_current_thread(_name: &str) {}
}
mod errors {
    pub type Error = Box<dyn std::error::Error + Send + Sync>;
    pub type Result<T> = std::result::Result<T, Error>;
    pub fn err_msg(message: impl Into<String>) -> Error {
        std::io::Error::other(message.into()).into()
    }
    pub fn err_ctx<E: Into<Error>>(message: impl Into<String>) -> impl FnOnce(E) -> Error {
        |error| err_msg(format!("{}: {}", message.into(), error.into()))
    }
}

use std::env;
use std::path::Path;
use std::process::Command;
use std::time::Instant;

use chunkstore::ChunkStore;
use errors::Result;

fn cpu_us() -> u128 {
    let mut time = libc::timespec {
        tv_sec: 0,
        tv_nsec: 0,
    };
    // SAFETY: time is a valid writable timespec for this call.
    let result = unsafe { libc::clock_gettime(libc::CLOCK_PROCESS_CPUTIME_ID, &mut time) };
    assert_eq!(result, 0);
    time.tv_sec as u128 * 1_000_000 + time.tv_nsec as u128 / 1_000
}

fn sample(label: &str, nix_store: &Path, store: &mut ChunkStore, tree: &Path) -> Result<()> {
    let dumped = Command::new(nix_store)
        .env("NIX_CONFIG", "plugin-files =\n")
        .arg("--dump")
        .arg(tree)
        .output()?;
    assert!(dumped.status.success(), "{:?}", dumped.stderr);
    let expected = dumped.stdout;

    let whole_cpu_begin = cpu_us();
    let whole_begin = Instant::now();
    let whole = zstd::stream::encode_all(expected.as_slice(), 3)?;
    let whole_copy = zstd::stream::decode_all(whole.as_slice())?;
    let whole_us = whole_begin.elapsed().as_micros();
    let whole_cpu_us = cpu_us() - whole_cpu_begin;
    assert!(whole_copy == expected, "whole-NAR reconstruction differs");

    let chunks_cpu_begin = cpu_us();
    let begin = Instant::now();
    let mut actual = Vec::with_capacity(expected.len());
    let mut misses = 0;
    let mut misses_raw = 0;
    let mut misses_zstd = 0;
    let mut hits = 0;
    let mut hit_zstd = 0;
    chunker::chunk_store_path(tree, |chunk| {
        let frame = if let Some(located) = store.locate(&chunk.hash) {
            let frame = located.read()?;
            hits += 1;
            hit_zstd += frame.len();
            frame
        } else {
            let frame = zstd::bulk::compress(&chunk.data, 3)?;
            store.insert(chunk.hash, &frame)?;
            misses += 1;
            misses_raw += chunk.data.len();
            misses_zstd += frame.len();
            frame
        };
        actual.extend(chunker::decode_chunk(
            &frame,
            &chunk.hash,
            chunk.data.len(),
        )?);
        Ok(true)
    })?;
    let chunks_us = begin.elapsed().as_micros();
    let chunks_cpu_us = cpu_us() - chunks_cpu_begin;
    assert!(
        actual == expected,
        "chunked reconstruction differs from Nix dump"
    );
    let raw = expected.len();
    let whole_zstd = whole.len();
    println!(
        r#"{{"sample":"{label}","raw":{raw},"whole_zstd":{whole_zstd},"missing_zstd":{misses_zstd},"missing_raw":{misses_raw},"cached_zstd":{hit_zstd},"missing":{misses},"cached":{hits},"whole_us":{whole_us},"chunks_us":{chunks_us},"whole_cpu_us":{whole_cpu_us},"chunks_cpu_us":{chunks_cpu_us}}}"#
    );
    Ok(())
}

fn main() -> Result<()> {
    let args: Vec<_> = env::args_os().collect();
    assert_eq!(args.len(), 5, "NIX_STORE OLD_TREE NEW_TREE CACHE_DIRECTORY");
    let nix_store = Path::new(&args[1]);
    let old_tree = Path::new(&args[2]);
    let new_tree = Path::new(&args[3]);
    let cache = Path::new(&args[4]);
    assert!(!cache.exists(), "start with an empty cache");
    let mut store = ChunkStore::open(cache.to_path_buf(), 128 << 20)?;
    sample("initial", nix_store, &mut store, old_tree)?;
    sample("repeated", nix_store, &mut store, old_tree)?;
    sample("changed", nix_store, &mut store, new_tree)?;
    sample("repeated-change", nix_store, &mut store, new_tree)?;
    Ok(())
}

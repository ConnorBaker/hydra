//! Transport-independent, content-defined transfer of exact NAR bytes.
//! A manifest describes the transport. The receiver compares reconstructed
//! bytes with a separate SHA-256 identity from its trusted store boundary.

use std::collections::HashMap;
use std::io::{self, Read, Write};
use std::path::Path;

use sha2::{Digest, Sha256};

mod chunker;
mod nar;

/// BLAKE3 identity of an uncompressed chunk.
pub type ChunkHash = [u8; 32];

const MANIFEST_V1: &[u8; 8] = b"HYDRAN1\0";
const MAX_NAR_BYTES: u64 = 64 * 1024 * 1024 * 1024;
const MAX_CHUNKS: usize = 1 << 20;
pub const MAX_CHUNK_BYTES: usize = 1 << 20;
const ZSTD_LEVEL: i32 = 3;

/// The exact whole NAR identity, supplied independently to the receiver.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Identity {
    pub sha256: [u8; 32],
    pub bytes: u64,
}

/// One position of the ordered recipe.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Chunk {
    hash: ChunkHash,
    bytes: u32,
}

impl Chunk {
    pub fn hash(self) -> ChunkHash {
        self.hash
    }

    /// Upper bound accepted for a single compressed frame at this position.
    /// A frame source can use this bound before reading a blob into memory.
    pub fn frame_limit(self) -> usize {
        zstd::zstd_safe::compress_bound(self.bytes as usize)
    }

    /// Compress the raw bytes for this recipe item. Validating an already
    /// available frame first lets a sender avoid recompressing a cache hit.
    pub fn encode(self, raw: &[u8]) -> io::Result<Vec<u8>> {
        if raw.len() != self.bytes as usize || blake3::hash(raw).as_bytes() != &self.hash {
            return Err(invalid("plaintext does not match its manifest position"));
        }
        zstd::bulk::compress(raw, ZSTD_LEVEL)
    }

    /// Open a frame only after checking its size, plaintext length and hash.
    pub fn decode(self, frame: &[u8]) -> io::Result<Vec<u8>> {
        if frame.len() > self.frame_limit() {
            return Err(invalid("compressed chunk exceeds its frame limit"));
        }
        let decoded = zstd::bulk::decompress(frame, self.bytes as usize)?;
        if decoded.len() != self.bytes as usize || blake3::hash(&decoded).as_bytes() != &self.hash {
            return Err(invalid("chunk does not match its manifest position"));
        }
        Ok(decoded)
    }
}

/// Versioned recipe. Repeated chunk hashes remain repeated in reconstruction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Manifest {
    identity: Identity,
    chunks: Vec<Chunk>,
}

impl Manifest {
    pub fn identity(&self) -> Identity {
        self.identity
    }

    pub fn chunks(&self) -> &[Chunk] {
        &self.chunks
    }

    pub fn write(&self, mut output: impl Write) -> io::Result<()> {
        output.write_all(MANIFEST_V1)?;
        output.write_all(&self.identity.sha256)?;
        output.write_all(&self.identity.bytes.to_le_bytes())?;
        output.write_all(&(self.chunks.len() as u32).to_le_bytes())?;
        for chunk in &self.chunks {
            output.write_all(&chunk.hash)?;
            output.write_all(&chunk.bytes.to_le_bytes())?;
        }
        Ok(())
    }

    pub fn read(mut input: impl Read) -> io::Result<Self> {
        if read_fixed::<8>(&mut input)? != *MANIFEST_V1 {
            return Err(invalid("unsupported NAR manifest version"));
        }
        let identity = Identity {
            sha256: read_fixed(&mut input)?,
            bytes: u64::from_le_bytes(read_fixed(&mut input)?),
        };
        let count = u32::from_le_bytes(read_fixed(&mut input)?) as usize;
        if count == 0 || count > MAX_CHUNKS || identity.bytes == 0 || identity.bytes > MAX_NAR_BYTES
        {
            return Err(invalid("NAR manifest exceeds its size or entry limits"));
        }
        let mut bytes = 0;
        let mut chunks = Vec::new();
        let mut lengths = HashMap::new();
        for _ in 0..count {
            let chunk = Chunk {
                hash: read_fixed(&mut input)?,
                bytes: u32::from_le_bytes(read_fixed(&mut input)?),
            };
            if chunk.bytes == 0 || chunk.bytes as usize > MAX_CHUNK_BYTES {
                return Err(invalid("invalid chunk length in NAR manifest"));
            }
            if lengths
                .insert(chunk.hash, chunk.bytes)
                .is_some_and(|previous| previous != chunk.bytes)
            {
                return Err(invalid("one chunk hash announces different lengths"));
            }
            bytes += u64::from(chunk.bytes);
            if bytes > identity.bytes {
                return Err(invalid("chunk lengths exceed the announced NAR length"));
            }
            chunks.push(chunk);
        }
        let mut end = [0];
        if bytes != identity.bytes || input.read(&mut end)? != 0 {
            return Err(invalid("NAR manifest length mismatch or trailing bytes"));
        }
        Ok(Self { identity, chunks })
    }

    /// Fetch and validate each frame, then compare the reconstructed archive
    /// with the caller's expected identity. Output is provisional until this
    /// call returns successfully. The caller controls how it is published.
    pub fn assemble(
        &self,
        expected: Identity,
        mut fetch: impl FnMut(Chunk) -> io::Result<Vec<u8>>,
        mut output: impl Write,
    ) -> io::Result<()> {
        if self.identity != expected {
            return Err(invalid("manifest does not name the expected NAR"));
        }
        let mut digest = Sha256::new();
        let mut bytes = 0;
        for chunk in &self.chunks {
            let raw = chunk.decode(&fetch(*chunk)?)?;
            output.write_all(&raw)?;
            digest.update(&raw);
            bytes += raw.len() as u64;
        }
        let actual = Identity {
            sha256: digest.finalize().into(),
            bytes,
        };
        if actual != expected {
            return Err(invalid(
                "reconstructed NAR differs from its expected identity",
            ));
        }
        Ok(())
    }
}

/// Pack a tree into a NAR with per-file content-defined chunking and send
/// each raw chunk to caller-owned storage. A failed call can leave
/// unreferenced frames in the sink.
pub fn pack(
    path: &Path,
    mut store: impl FnMut(Chunk, &[u8]) -> io::Result<()>,
) -> io::Result<Manifest> {
    let mut chunks = Vec::new();
    let mut bytes = 0;
    let mut digest = Sha256::new();
    chunker::chunk_store_path(path, |packed| {
        if packed.data.is_empty() {
            return Ok(true);
        }
        let size = packed.data.len() as u32;
        bytes += u64::from(size);
        if bytes > MAX_NAR_BYTES || chunks.len() == MAX_CHUNKS {
            return Err(invalid("packed NAR exceeds its size or entry limits"));
        }
        let entry = Chunk {
            hash: packed.hash,
            bytes: size,
        };
        digest.update(&packed.data);
        store(entry, &packed.data)?;
        chunks.push(entry);
        Ok(true)
    })?;
    let identity = Identity {
        sha256: digest.finalize().into(),
        bytes,
    };
    Ok(Manifest { identity, chunks })
}

fn read_fixed<const SIZE: usize>(input: &mut impl Read) -> io::Result<[u8; SIZE]> {
    let mut bytes = [0; SIZE];
    input.read_exact(&mut bytes)?;
    Ok(bytes)
}

fn invalid(message: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message)
}

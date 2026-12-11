// Adapted from Tribuchet at efbdf3d82a1e869805195527d8cb106b3e47d780. See LICENSE.

//! Chunk a store path so identical files dedup regardless of path:
//! FastCDC over each file body, NAR framing and small files
//! coalesced into literal chunks in between. The chunk list is flat:
//! concatenation yields the NAR, no parsing on reassembly.

use std::io;
use std::mem;
use std::path::Path;

use crate::nar::{BODY_MIN, Piece, pack};
use crate::{ChunkHash, MAX_CHUNK_BYTES};
use fastcdc::v2020::FastCDC;

const CDC_MIN: usize = BODY_MIN;
const CDC_AVG: usize = 64 * 1024;
const CDC_MAX: usize = 256 * 1024;

const _: () = assert!(CDC_MAX <= MAX_CHUNK_BYTES);

pub(crate) struct Chunk {
    pub(crate) hash: ChunkHash,
    pub(crate) data: Vec<u8>,
}

struct Chunker<F> {
    /// Framing and small files awaiting coalesced emission.
    lit: Vec<u8>,
    /// Carry-over of a file body streamed in parts.
    body: Vec<u8>,
    sink: F,
}

impl<F: FnMut(Chunk) -> io::Result<bool>> Chunker<F> {
    /// The only constructor of `Chunk`, so the bound holds for all.
    fn emit(&mut self, data: Vec<u8>) -> io::Result<bool> {
        if data.len() > MAX_CHUNK_BYTES {
            for part in data.chunks(MAX_CHUNK_BYTES) {
                if !self.emit(part.to_vec())? {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        let hash = *blake3::hash(&data).as_bytes();
        (self.sink)(Chunk { hash, data })
    }

    fn flush_lit(&mut self) -> io::Result<bool> {
        if self.lit.is_empty() {
            return Ok(true);
        }
        let lit = mem::take(&mut self.lit);
        self.emit(lit)
    }

    fn push(&mut self, piece: Piece) -> io::Result<bool> {
        match piece {
            Piece::Framing(b) => {
                self.lit.extend_from_slice(b);
                if self.lit.len() >= CDC_MAX {
                    return self.flush_lit();
                }
                Ok(true)
            }
            Piece::Body { data, last } => {
                // A body starts a chunk of its own, so the framing
                // before it ends one.
                if !self.flush_lit()? {
                    return Ok(false);
                }
                if self.body.is_empty() && last {
                    return self.split(data);
                }
                self.body.extend_from_slice(data);
                // The first cut of a window at least CDC_MAX long
                // is final. One drain at the end: draining per cut
                // would memmove the tail quadratically.
                let mut start = 0;
                while self.body.len() - start >= CDC_MAX {
                    let cut = start + first_cut(&self.body[start..]);
                    if !self.emit(self.body[start..cut].to_vec())? {
                        return Ok(false);
                    }
                    start = cut;
                }
                if last {
                    let body = mem::take(&mut self.body);
                    self.split(&body[start..])
                } else {
                    self.body.drain(..start);
                    Ok(true)
                }
            }
        }
    }

    fn split(&mut self, data: &[u8]) -> io::Result<bool> {
        for piece in cdc_split(data) {
            if !self.emit(piece.to_vec())? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// Serialize a store path to NAR, chunk it, and feed each chunk to
/// `sink`. Stops early when `sink` returns false. Blocking.
pub(crate) fn chunk_store_path(
    store_path: &Path,
    sink: impl FnMut(Chunk) -> io::Result<bool>,
) -> io::Result<()> {
    let mut chunker = Chunker {
        lit: Vec::new(),
        body: Vec::new(),
        sink,
    };
    let mut more = Ok(true);
    pack(store_path, |p| {
        more = chunker.push(p);
        Ok(matches!(more, Ok(true)))
    })?;
    if more? {
        chunker.flush_lit()?;
    }
    Ok(())
}

fn first_cut(data: &[u8]) -> usize {
    FastCDC::new(data, CDC_MIN, CDC_AVG, CDC_MAX)
        .next()
        .map_or(data.len(), |c| c.length)
}

fn cdc_split(data: &[u8]) -> impl Iterator<Item = &[u8]> {
    FastCDC::new(data, CDC_MIN, CDC_AVG, CDC_MAX).map(|c| &data[c.offset..c.offset + c.length])
}

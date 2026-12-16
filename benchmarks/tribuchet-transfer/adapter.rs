// Environment for the pinned Tribuchet packer inside the Hydra transfer crate.
// The adapter supplies no serialization, chunking or manifest logic.
pub mod chunker;

mod chunkstore {
    pub type Hash = crate::ChunkHash;
}

mod errors {
    use std::io;
    pub use std::io::Result;

    pub fn err_msg(message: impl Into<String>) -> io::Error {
        io::Error::other(message.into())
    }

    pub fn err_ctx(message: impl Into<String>) -> impl FnOnce(io::Error) -> io::Error {
        let message = message.into();
        move |error| err_msg(format!("{message}: {error}"))
    }
}

mod proto {
    pub const MAX_NAR_BYTES: u64 = crate::MAX_NAR_BYTES;
}

mod rt {
    pub fn name_current_thread(_name: &str) {}
}

const _: () = assert!(chunker::MAX_CHUNK_BYTES == MAX_CHUNK_BYTES);

//! Four private streams, one tokenizer. Only Bend supplies text and asks for controls.
#![forbid(unsafe_code)]

use std::fs::{File, OpenOptions};
use std::io::{self, Read, Write};
use std::{process, thread};
use tokenizers::Tokenizer;

const LIMIT: u32 = 64 << 20;

fn lane(fd: u8) -> io::Result<File> {
    OpenOptions::new()
        .read(true)
        .write(true)
        .open(format!("/dev/fd/{fd}"))
}

fn word(stream: &mut File) -> io::Result<u32> {
    let mut bytes = [0; 4];
    stream.read_exact(&mut bytes)?;
    Ok(u32::from_le_bytes(bytes))
}

fn text<'a>(stream: &mut File, buf: &'a mut Vec<u8>) -> io::Result<&'a str> {
    let size = word(stream)?;
    if size > LIMIT {
        return Err(io::ErrorKind::InvalidData.into());
    }
    buf.resize(usize::try_from(size).map_err(io::Error::other)?, 0);
    stream.read_exact(buf)?;
    str::from_utf8(buf).map_err(io::Error::other)
}

// Replies start with a count of little-endian words, or the failure sentinel.
fn reply(stream: &mut File, buf: &mut Vec<u8>, ids: &[u32]) -> io::Result<()> {
    let n = u32::try_from(ids.len()).map_err(io::Error::other)?;
    if n > LIMIT / 4 {
        return failed(stream);
    }
    buf.clear();
    buf.extend_from_slice(&n.to_le_bytes());
    for id in ids {
        buf.extend_from_slice(&id.to_le_bytes());
    }
    stream.write_all(buf)
}

fn failed(stream: &mut File) -> io::Result<()> {
    stream.write_all(&u32::MAX.to_le_bytes())
}

fn serve(mut stream: File, tokenizer: &Tokenizer) -> io::Result<()> {
    let mut input = Vec::new();
    let mut output = Vec::new();
    loop {
        let op = word(&mut stream)?;
        let value = text(&mut stream, &mut input)?;
        match op {
            2 => match tokenizer.token_to_id(value) {
                Some(id) => reply(&mut stream, &mut output, &[id])?,
                None => failed(&mut stream)?,
            },
            3 => match tokenizer.encode_fast(value, false) {
                Ok(encoded) => reply(&mut stream, &mut output, encoded.get_ids())?,
                Err(_) => failed(&mut stream)?,
            },
            _ => return Err(io::ErrorKind::InvalidData.into()),
        }
    }
}

fn main() -> io::Result<()> {
    // Only the launcher holds the write end. Even a blocked encode cannot
    // keep this process alive if the launcher is killed.
    thread::spawn(|| match io::stdin().read(&mut [0]) {
        Ok(_) => process::exit(0),
        Err(e) => {
            eprintln!("words: launcher pipe: {e}");
            process::exit(1);
        }
    });
    let mut first = lane(3)?;
    if word(&mut first)? != 1 {
        return Err(io::ErrorKind::InvalidData.into());
    }
    let mut path = Vec::new();
    let mut tokenizer = Tokenizer::from_file(text(&mut first, &mut path)?)
        .map_err(|_| io::Error::other("tokenizer.json cannot be read"))?;
    tokenizer.set_encode_special_tokens(true);
    let others = [lane(4)?, lane(5)?, lane(6)?];
    first.write_all(&0_u32.to_le_bytes())?;
    thread::scope(|scope| {
        for stream in [first].into_iter().chain(others) {
            let tokenizer = &tokenizer;
            scope.spawn(move || {
                if let Err(e) = serve(stream, tokenizer) {
                    eprintln!("words: stream: {e}");
                    process::exit(1);
                }
            });
        }
    });
    Ok(())
}

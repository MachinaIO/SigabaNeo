//! The loadable ELF subset shared with SigabaNeoHardware.X86.Elf.
//! Read integers explicitly, without forming unaligned references to file data.

const PAGE: usize = 4096;
const MAX_IMAGE: usize = 64 * 1024 * 1024;
const HEADER: usize = 64;
const PHDR: usize = 56;

#[derive(Debug)]
pub(super) struct Segment {
    pub offset: usize,
    pub addr: usize,
    pub len: usize,
}

pub(super) struct Image {
    pub text: Segment,
    pub rodata: Option<Segment>,
    pub entry: usize,
    pub size: usize,
}

fn u16_at(b: &[u8], pos: usize) -> u16 {
    u16::from_le_bytes(b[pos..pos + 2].try_into().unwrap())
}

fn u32_at(b: &[u8], pos: usize) -> u32 {
    u32::from_le_bytes(b[pos..pos + 4].try_into().unwrap())
}

// This module is built only on Linux x86-64. All uses of a file-supplied
// offset first check it against the file or the reserved mapping size.
fn word(b: &[u8], pos: usize) -> usize {
    usize::from_le_bytes(b[pos..pos + 8].try_into().unwrap())
}

fn segment(
    b: &[u8],
    pos: usize,
    flags: u32,
    min_offset: usize,
    min_addr: usize,
) -> Result<Segment, String> {
    let offset = word(b, pos + 8);
    let addr = word(b, pos + 16);
    let len = word(b, pos + 32);
    if u32_at(b, pos) != 1
        || u32_at(b, pos + 4) != flags
        || word(b, pos + 48) != PAGE
        || len == 0
        || word(b, pos + 40) != len
        || offset % PAGE != 0
        || offset < min_offset
        || offset > b.len()
        || len > b.len() - offset
        || addr % PAGE != 0
        || addr < min_addr
        || addr > MAX_IMAGE
        || len > MAX_IMAGE - addr
    {
        return Err("invalid ELF64 load segment".into());
    }
    Ok(Segment { offset, addr, len })
}

pub(super) fn parse(b: &[u8]) -> Result<Image, String> {
    if !(HEADER..=MAX_IMAGE).contains(&b.len())
        || &b[..7] != b"\x7fELF\x02\x01\x01"
        || !matches!(b[7], 0 | 3)
        || b[8] != 0
        || u16_at(b, 16) != 3
        || u16_at(b, 18) != 62
        || u32_at(b, 20) != 1
        || u32_at(b, 48) != 0
        || u16_at(b, 52) as usize != HEADER
        || u16_at(b, 54) as usize != PHDR
    {
        return Err("expected a little-endian x86-64 ET_DYN ELF".into());
    }
    let entry = word(b, 24);
    let phoff = word(b, 32);
    let count = u16_at(b, 56) as usize;
    if !(1..=2).contains(&count)
        || phoff < HEADER
        || phoff % 8 != 0
        || phoff > b.len()
        || count * PHDR > b.len() - phoff
    {
        return Err("invalid ELF64 program header table".into());
    }
    let text = segment(b, phoff, 5, phoff + count * PHDR, PAGE)?;
    let text_end = text.addr + text.len;
    if !(text.addr..text_end).contains(&entry) {
        return Err("entry outside ELF64 text".into());
    }
    let rodata = if count == 2 {
        Some(segment(
            b,
            phoff + PHDR,
            4,
            text.offset + text.len,
            text_end,
        )?)
    } else {
        None
    };
    let end = rodata.as_ref().map_or(text_end, |r| r.addr + r.len);
    Ok(Image {
        text,
        rodata,
        entry,
        size: end.next_multiple_of(PAGE),
    })
}

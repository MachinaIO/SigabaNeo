use libc::*;
use sha2::{Digest, Sha256};
#[cfg(feature = "gpu")]
pub mod gpu;
#[derive(Clone, Copy, Debug)]
#[repr(C)]
pub struct RawView {
    pub ptr: u64,
    pub len: u64,
}
pub fn verify(bytes: &[u8], expected: &str) -> Result<(), String> {
    if format!("{:x}", Sha256::digest(bytes)) != expected {
        return Err("payload digest mismatch".into());
    }
    Ok(())
}
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod elf;

pub struct SigabaX86Image {
    base: *mut u8,
    len: usize,
    entry: usize,
}
impl Drop for SigabaX86Image {
    fn drop(&mut self) {
        unsafe {
            munmap(self.base.cast(), self.len);
        }
    }
}
impl SigabaX86Image {
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    pub fn load(b: &[u8], digest: &str) -> Result<Self, String> {
        verify(b, digest)?;
        let layout = elf::parse(b)?;
        // Reserve the whole virtual span. Header pages and holes stay inaccessible.
        // Drop releases the entire mapping on every error after mmap succeeds.
        unsafe {
            let p = mmap(
                std::ptr::null_mut(),
                layout.size,
                PROT_NONE,
                MAP_PRIVATE | MAP_ANONYMOUS,
                -1,
                0,
            );
            if p == MAP_FAILED {
                return Err(std::io::Error::last_os_error().to_string());
            }
            let image = Self {
                base: p.cast(),
                len: layout.size,
                entry: layout.entry,
            };
            let install = |seg: &elf::Segment, prot: i32| -> Result<(), String> {
                let dst = image.base.add(seg.addr);
                if mprotect(dst.cast(), seg.len, PROT_READ | PROT_WRITE) != 0 {
                    return Err(std::io::Error::last_os_error().to_string());
                }
                std::ptr::copy_nonoverlapping(b.as_ptr().add(seg.offset), dst, seg.len);
                if mprotect(dst.cast(), seg.len, prot) != 0 {
                    return Err(std::io::Error::last_os_error().to_string());
                }
                Ok(())
            };
            install(&layout.text, PROT_READ | PROT_EXEC)?;
            if let Some(rodata) = &layout.rodata {
                install(rodata, PROT_READ)?;
            }
            Ok(image)
        }
    }
    /// # Safety
    /// The image must implement ABI v1 and respect all supplied memory bounds and lifetimes.
    pub unsafe fn call(
        &self,
        p: &[u64],
        i: &[RawView],
        o: &[RawView],
        s: &mut [u8],
        c: &[u8],
    ) -> u32 {
        unsafe {
            let f: unsafe extern "sysv64" fn(
                *const u64,
                *const RawView,
                *const RawView,
                *mut u8,
                *const u8,
                *mut u32,
            ) -> u64 = std::mem::transmute(self.base.add(self.entry));
            let mut status = 0;
            static EMPTY_ALIGNED: [u128; 1] = [0];
            let empty = EMPTY_ALIGNED.as_ptr();
            if f(
                if p.is_empty() {
                    empty.cast()
                } else {
                    p.as_ptr()
                },
                if i.is_empty() {
                    empty.cast()
                } else {
                    i.as_ptr()
                },
                if o.is_empty() {
                    empty.cast()
                } else {
                    o.as_ptr()
                },
                if s.is_empty() {
                    empty.cast_mut().cast()
                } else {
                    s.as_mut_ptr()
                },
                if c.is_empty() {
                    std::ptr::null()
                } else {
                    c.as_ptr()
                },
                &mut status,
            ) != 0
            {
                2
            } else {
                status.min(2)
            }
        }
    }
}
#[cfg(test)]
#[path = "../tests/common/mod.rs"]
mod fixtures;

#[test]
fn separate_pages() {
    // The first byte is not the entry point. Both virtual addresses differ
    // from file offsets. The RIP-relative load crosses a full unmapped page.
    let mut b = fixtures::elf(
        &[0xcc, 15, 182, 5, 248, 31, 0, 0, 65, 137, 1, 49, 192, 195],
        &[1],
    );
    for (offset, addr) in [(24, 8193u64), (80, 8192), (136, 16384)] {
        b[offset..offset + 8].copy_from_slice(&addr.to_le_bytes());
    }
    b.extend_from_slice(b"metadata");
    let hash = format!("{:x}", Sha256::digest(&b));
    let image = SigabaX86Image::load(&b, &hash).unwrap();
    assert_eq!(unsafe { image.call(&[], &[], &[], &mut [], &[]) }, 1);
    let maps = std::fs::read_to_string("/proc/self/maps").unwrap();
    for (off, perm) in [
        (0, "---p"),
        (8192, "r-xp"),
        (12288, "---p"),
        (16384, "r--p"),
    ] {
        assert!(maps.lines().any(|l| {
            let (range, rest) = l.split_once(' ').unwrap();
            let (a, z) = range.split_once('-').unwrap();
            let p = image.base as usize + off;
            usize::from_str_radix(a, 16).unwrap() <= p
                && p < usize::from_str_radix(z, 16).unwrap()
                && rest.starts_with(perm)
        }))
    }
    b[8192] = 2;
    assert!(SigabaX86Image::load(&b, &hash).is_err());
}

#[test]
fn reject_malformed_elf_before_mapping() {
    let valid = fixtures::elf(&[0xc3], &[1]);
    assert!(elf::parse(&valid).is_ok());
    for end in [0, 32, 63, 64, 119, 175, 4096, 8192] {
        assert!(elf::parse(&valid[..end]).is_err());
    }
    for (pos, value) in [
        (0, 0),
        (4, 1),
        (5, 2),
        (6, 0),
        (7, 8),
        (8, 1),
        (16, 2),
        (18, 3),
        (20, 2),
        (24, 1),
        (25, 0),
        (32, 65),
        (48, 1),
        (52, 63),
        (54, 64),
        (56, 0),
        (56, 3),
        (64, 2),
        (68, 7),
        (72, 1),
        (73, 0),
        (81, 0),
        (96, 0),
        (104, 2),
        (113, 32),
        (120, 3),
        (124, 5),
        (129, 16),
        (137, 16),
    ] {
        let mut b = valid.clone();
        b[pos] = value;
        assert!(elf::parse(&b).is_err(), "accepted change at {pos}");
    }
    for pos in [24, 32, 72, 80, 96, 104, 112, 128, 136, 152, 160, 168] {
        let mut b = valid.clone();
        b[pos..pos + 8].copy_from_slice(&u64::MAX.to_le_bytes());
        assert!(elf::parse(&b).is_err(), "accepted oversized word at {pos}");
    }
}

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
        if b.len() < 32 || &b[..8] != b"SGBX8601" {
            return Err("invalid image header".into());
        }
        let [abi, entry, t, n, r, m] = std::array::from_fn(|i| {
            u32::from_le_bytes(b[8 + i * 4..12 + i * 4].try_into().unwrap()) as usize
        });
        if abi != 1
            || entry >= n
            || t < 4096
            || t % 4096 != 0
            || r % 4096 != 0
            || r < t + n
            || r + m != b.len()
        {
            return Err("invalid image layout".into());
        }
        unsafe {
            let len = b.len() - t;
            let p = mmap(
                std::ptr::null_mut(),
                len,
                PROT_READ | PROT_WRITE,
                MAP_PRIVATE | MAP_ANONYMOUS,
                -1,
                0,
            );
            if p == MAP_FAILED {
                return Err(std::io::Error::last_os_error().to_string());
            }
            let image = Self {
                base: p.cast(),
                len,
                entry,
            };
            std::ptr::copy_nonoverlapping(b.as_ptr().add(t), image.base, len);
            if mprotect(p, len, PROT_READ) != 0 || mprotect(p, n, PROT_READ | PROT_EXEC) != 0 {
                return Err(std::io::Error::last_os_error().to_string());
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
#[test]
fn separate_pages() {
    let mut b = vec![0; 8193];
    b[..8].copy_from_slice(b"SGBX8601");
    for (i, x) in [1u32, 0, 4096, 12, 8192, 1].into_iter().enumerate() {
        b[8 + i * 4..12 + i * 4].copy_from_slice(&x.to_le_bytes())
    }
    b[4096..4108].copy_from_slice(&[15, 182, 5, 249, 15, 0, 0, 65, 137, 1, 49, 192]);
    b.insert(4108, 195);
    b.remove(4109);
    b[20] = 13;
    b[8192] = 1;
    let hash = format!("{:x}", Sha256::digest(&b));
    let image = SigabaX86Image::load(&b, &hash).unwrap();
    assert_eq!(unsafe { image.call(&[], &[], &[], &mut [], &[]) }, 1);
    let maps = std::fs::read_to_string("/proc/self/maps").unwrap();
    for (off, perm) in [(0, "r-xp"), (4096, "r--p")] {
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

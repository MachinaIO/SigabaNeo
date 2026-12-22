use std::{
    collections::HashMap,
    ffi::{CStr, CString, c_void},
    ptr::null_mut,
};
type Ptr = *mut c_void;
pub const BACKEND: &str = if cfg!(hip) { "hsaco" } else { "ptx" };
#[repr(C)]
#[derive(Clone, Copy, Hash, PartialEq, Eq, Default)]
pub struct Control {
    pub max: u64,
    pub until: i32,
    pub flag_bytes: u32,
    pub flag: u64,
    pub stride: u64,
    pub tape: u64,
    pub coins: u64,
    pub status: u64,
    pub result: u64,
    pub counter: u64,
    pub views: u64,
    pub increments: u64,
    pub count: u64,
}
#[repr(C)]
pub struct Info {
    pub id: i32,
    pub driver: i32,
    pub runtime: i32,
    pub major: i32,
    pub minor: i32,
    pub total: u64,
    pub free: u64,
    uuid: [u8; 64],
    name: [u8; 128],
}
impl Info {
    pub fn uuid(&self) -> String {
        String::from_utf8_lossy(&self.uuid[..32]).into()
    }
}
unsafe extern "C" {
    fn sigaba_gpu_activate(c: Ptr) -> i32;
    fn sigaba_gpu_device_info(id: i32, p: *mut Info) -> i32;
    fn sigaba_gpu_last_error(b: *mut i8, n: usize) -> i32;
    fn sigaba_gpu_context_create(id: i32, p: *mut Ptr) -> i32;
    fn sigaba_gpu_context_destroy(p: Ptr);
    fn sigaba_gpu_malloc(c: Ptr, n: u64, p: *mut u64) -> i32;
    fn sigaba_gpu_free(c: Ptr, p: u64) -> i32;
    fn sigaba_gpu_host_alloc_mapped(c: Ptr, n: u64, p: *mut Ptr, d: *mut u64) -> i32;
    fn sigaba_gpu_host_free(p: Ptr) -> i32;
    fn sigaba_gpu_memcpy_h2d(c: Ptr, d: u64, s: *const u8, n: u64) -> i32;
    fn sigaba_gpu_memcpy_d2h(c: Ptr, d: *mut u8, s: u64, n: u64) -> i32;
    fn sigaba_gpu_memset(c: Ptr, d: u64, v: u8, n: u64) -> i32;
    fn sigaba_gpu_reduce_status_max(c: Ptr, d: u64, s: *const u64, n: usize) -> i32;
    fn sigaba_gpu_event_create(event: *mut Ptr) -> i32;
    fn sigaba_gpu_event_record(c: Ptr, event: Ptr) -> i32;
    fn sigaba_gpu_event_wait(event: Ptr) -> i32;
    fn sigaba_gpu_event_destroy(event: Ptr);
    fn sigaba_gpu_sync(c: Ptr) -> i32;
    fn sigaba_gpu_module_load_ptx(c: Ptr, p: *const u8, n: usize, m: *mut Ptr) -> i32;
    fn sigaba_gpu_module_get_function(m: Ptr, s: *const i8, f: *mut Ptr) -> i32;
    fn sigaba_gpu_module_unload(m: Ptr);
    fn sigaba_gpu_graph_create(c: Ptr, g: *mut Ptr) -> i32;
    fn sigaba_gpu_graph_new_lane(g: Ptr);
    fn sigaba_gpu_graph_destroy(g: Ptr);
    fn sigaba_gpu_graph_add_abi_v1_node(
        g: Ptr,
        f: Ptr,
        x: u32,
        y: u32,
        z: u32,
        a: u32,
        b: u32,
        h: u32,
        sm: u32,
        coop: i32,
        p: u64,
        i: u64,
        o: u64,
        s: u64,
        r: u64,
        t: u64,
    ) -> i32;
    fn sigaba_gpu_graph_add_control_loop(
        g: Ptr,
        q: *const Control,
        f: Ptr,
        x: u32,
        y: u32,
        z: u32,
        a: u32,
        b: u32,
        h: u32,
        sm: u32,
        coop: i32,
        p: u64,
        i: u64,
        o: u64,
        s: u64,
    ) -> i32;
    fn sigaba_gpu_graph_instantiate(c: Ptr, g: Ptr, e: *mut Ptr) -> i32;
    fn sigaba_gpu_graph_launch(c: Ptr, e: Ptr) -> i32;
    fn sigaba_gpu_graph_exec_destroy(e: Ptr);
}
fn check(x: i32) -> Result<(), String> {
    if x == 0 {
        return Ok(());
    }
    let mut b = [0; 512];
    unsafe {
        sigaba_gpu_last_error(b.as_mut_ptr(), 512);
        Err(format!(
            "GPU {x}: {}",
            CStr::from_ptr(b.as_ptr()).to_string_lossy()
        ))
    }
}
pub fn info(id: i32) -> Result<Info, String> {
    unsafe {
        let mut i = std::mem::zeroed();
        check(sigaba_gpu_device_info(id, &mut i))?;
        Ok(i)
    }
}
type Key = (Ptr, [u32; 8], [u64; 6], Option<Control>, usize, u64);
pub struct Device {
    ctx: Ptr,
    modules: HashMap<String, (Ptr, Ptr)>,
    graphs: HashMap<Key, Ptr>,
    allocs: Vec<(u64, Ptr)>,
}
impl Drop for Device {
    fn drop(&mut self) {
        unsafe {
            sigaba_gpu_activate(self.ctx);
            sigaba_gpu_sync(self.ctx);
            for e in self.graphs.values() {
                sigaba_gpu_graph_exec_destroy(*e)
            }
            for (m, _) in self.modules.values() {
                sigaba_gpu_module_unload(*m)
            }
            for &(d, h) in &self.allocs {
                if h.is_null() {
                    sigaba_gpu_free(self.ctx, d);
                } else {
                    sigaba_gpu_host_free(h);
                }
            }
            sigaba_gpu_context_destroy(self.ctx)
        }
    }
}
impl Device {
    pub fn new(id: i32) -> Result<Self, String> {
        let mut ctx = null_mut();
        unsafe { check(sigaba_gpu_context_create(id, &mut ctx))? };
        Ok(Self {
            ctx,
            modules: HashMap::new(),
            graphs: HashMap::new(),
            allocs: vec![],
        })
    }
    pub fn context(&self) -> usize {
        self.ctx as usize
    }
    pub fn load(&mut self, id: &str, b: &[u8], hash: &str, sym: &str) -> Result<(), String> {
        super::verify(b, hash)?;
        let s = CString::new(sym).map_err(|e| e.to_string())?;
        if self.modules.contains_key(id) {
            return Err("duplicate module".into());
        }
        let (mut m, mut f) = (null_mut(), null_mut());
        unsafe {
            check(sigaba_gpu_module_load_ptx(
                self.ctx,
                b.as_ptr(),
                b.len(),
                &mut m,
            ))?;
            if let Err(e) = check(sigaba_gpu_module_get_function(m, s.as_ptr(), &mut f)) {
                sigaba_gpu_module_unload(m);
                return Err(e);
            }
        }
        self.modules.insert(id.into(), (m, f));
        Ok(())
    }
    pub fn alloc(&mut self, n: u64, host: bool) -> Result<u64, String> {
        let (mut p, mut h) = (0, null_mut());
        unsafe {
            check(if host {
                sigaba_gpu_host_alloc_mapped(self.ctx, n, &mut h, &mut p)
            } else {
                sigaba_gpu_malloc(self.ctx, n, &mut p)
            })?
        }
        self.allocs.push((p, h));
        Ok(p)
    }
    pub fn staging(&mut self, n: u64) -> Result<Staging, String> {
        let mut host = null_mut();
        let mut ptr = 0;
        unsafe {
            check(sigaba_gpu_host_alloc_mapped(
                self.ctx, n, &mut host, &mut ptr,
            ))?
        }
        unsafe { std::ptr::write_bytes(host.cast::<u8>(), 0, n as usize) };
        let mut staging = Staging(host, n as usize, null_mut());
        check(unsafe { sigaba_gpu_event_create(&mut staging.2) })?;
        Ok(staging)
    }
    /// # Safety
    /// All addresses must belong to this device and remain valid throughout replay.
    /// The exclusive borrow covers binding, launch and completion, including error paths.
    pub unsafe fn replay(
        &mut self,
        id: &str,
        dims: [u32; 8],
        args: [u64; 6],
        control: Option<Control>,
        lanes: usize,
        stride: u64,
        uploads: &[(u64, &[u8])],
        downloads: &mut [(u64, &mut [u8])],
    ) -> Result<(), String> {
        let run = (|| unsafe {
            for &(dst, src) in uploads {
                self.upload(dst, src)?;
            }
            self.launch(id, dims, args, control, lanes, stride)
        })();
        let done = unsafe { self.finish(downloads) };
        run.and(done)
    }
    fn activate(&self) -> Result<(), String> {
        check(unsafe { sigaba_gpu_activate(self.ctx) })
    }
    /// # Safety
    /// Keep the source immutable and both regions live until the copy completes.
    pub unsafe fn upload(&self, dst: u64, src: &[u8]) -> Result<(), String> {
        self.activate()?;
        if src.is_empty() {
            return Ok(());
        }
        check(unsafe { sigaba_gpu_memcpy_h2d(self.ctx, dst, src.as_ptr(), src.len() as u64) })
    }
    /// # Safety
    /// All addresses must remain valid until finish.
    pub unsafe fn reduce(&self, dst: u64, src: &[u64], reset: bool) -> Result<(), String> {
        self.activate()?;
        unsafe {
            if reset {
                check(sigaba_gpu_memset(self.ctx, dst, 0, 4))?;
            }
            check(sigaba_gpu_reduce_status_max(
                self.ctx,
                dst,
                src.as_ptr(),
                src.len(),
            ))
        }
    }
    /// # Safety
    /// Sources must be readable device regions of the indicated lengths.
    pub unsafe fn finish(&self, downloads: &mut [(u64, &mut [u8])]) -> Result<(), String> {
        self.activate()?;
        unsafe {
            let copied = downloads.iter_mut().try_for_each(|(src, dst)| {
                if dst.is_empty() {
                    return Ok(());
                }
                check(sigaba_gpu_memcpy_d2h(
                    self.ctx,
                    dst.as_mut_ptr(),
                    *src,
                    dst.len() as u64,
                ))
            });
            copied.and(check(sigaba_gpu_sync(self.ctx)))
        }
    }
    /// # Safety
    /// All kernel arguments and referenced regions must remain valid until finish.
    pub unsafe fn launch(
        &mut self,
        id: &str,
        dims: [u32; 8],
        args: [u64; 6],
        control: Option<Control>,
        lanes: usize,
        stride: u64,
    ) -> Result<(), String> {
        check(unsafe { sigaba_gpu_activate(self.ctx) })?;
        let f = self.modules.get(id).ok_or("missing function")?.1;
        let key = (f, dims, args, control, lanes, stride);
        unsafe {
            if !self.graphs.contains_key(&key) {
                let mut g = null_mut();
                let mut e = null_mut();
                check(sigaba_gpu_graph_create(self.ctx, &mut g))?;
                let [x, y, z, a, b, h, sm, coop] = dims;
                let [p, i, o, s, r, t] = args;
                let rc = if let Some(q) = control {
                    sigaba_gpu_graph_add_control_loop(
                        g,
                        &q,
                        f,
                        x,
                        y,
                        z,
                        a,
                        b,
                        h,
                        sm,
                        coop as i32,
                        p,
                        i,
                        o,
                        s,
                    )
                } else {
                    let mut rc = 0;
                    for lane in 0..lanes {
                        sigaba_gpu_graph_new_lane(g);
                        let delta = lane as u64 * stride;
                        rc = sigaba_gpu_graph_add_abi_v1_node(
                            g,
                            f,
                            x,
                            y,
                            z,
                            a,
                            b,
                            h,
                            sm,
                            coop as i32,
                            p + delta,
                            i + delta,
                            o + delta,
                            s + delta,
                            if r == 0 { 0 } else { r + delta },
                            t + delta,
                        );
                        if rc != 0 {
                            break;
                        }
                    }
                    rc
                };
                let res = check(rc)
                    .and_then(|_| check(sigaba_gpu_graph_instantiate(self.ctx, g, &mut e)));
                sigaba_gpu_graph_destroy(g);
                res?;
                self.graphs.insert(key, e);
            }
            check(sigaba_gpu_graph_launch(self.ctx, self.graphs[&key]))
        }
    }
}
#[cfg(not(hip))]
#[test]
fn driver_graph() {
    let b = include_bytes!("status.ptx");
    use sha2::{Digest, Sha256};
    let mut d = Device::new(0).unwrap();
    d.load("test", b, &format!("{:x}", Sha256::digest(b)), "test")
        .unwrap();
    let p = d.alloc(64, false).unwrap();
    let mut output = [0; 4];
    unsafe {
        d.replay(
            "test",
            [1, 1, 1, 1, 1, 1, 0, 0],
            [0, 0, p, p, p + 40, p + 48],
            None,
            1,
            0,
            &[(p, &(p + 32).to_le_bytes()), (p + 40, &[2])],
            &mut [(p + 48, &mut output)],
        )
        .unwrap();
    }
    assert_eq!(output, [2, 0, 0, 0]);
}

pub struct Staging(Ptr, usize, Ptr);
impl Staging {
    pub fn record(&self, device: &Device) -> Result<(), String> {
        check(unsafe { sigaba_gpu_event_record(device.ctx, self.2) })
    }
    pub fn wait(&self) -> Result<(), String> {
        check(unsafe { sigaba_gpu_event_wait(self.2) })
    }
    pub fn bytes(&mut self) -> &mut [u8] {
        unsafe { std::slice::from_raw_parts_mut(self.0.cast(), self.1) }
    }
}
impl Drop for Staging {
    fn drop(&mut self) {
        unsafe {
            if !self.2.is_null() {
                sigaba_gpu_event_destroy(self.2);
            }
            sigaba_gpu_host_free(self.0);
        }
    }
}

use crate::{Result, execution_plan::*};
pub fn backend() -> Result<&'static str> {
    #[cfg(feature = "gpu")]
    {
        Ok(sigaba_kernel_abi::gpu::BACKEND)
    }
    #[cfg(not(feature = "gpu"))]
    {
        Err("rebuild with --features gpu".into())
    }
}
pub fn identity(
    graph: String,
    manifest: String,
    audit: Option<String>,
    gpu: bool,
    host: bool,
) -> Result<(Identity, u64)> {
    let mut id = Identity {
        graph,
        manifest,
        audit,
        backend: "x86_64".into(),
        driver: 0,
        mapping: vec![0],
        uuid: "cpu".into(),
        control: GpuControlExecution::HostScheduledRegions,
    };
    if gpu {
        id.backend = backend()?.into();
        if id.backend == "hsaco" && id.audit.is_some() {
            return Err("HIP requires --allow-unaudited".into());
        }
        if !host && id.backend == "ptx" {
            id.control = GpuControlExecution::NativeConditional
        }
        #[cfg(feature = "gpu")]
        {
            if let Ok(raw) = std::env::var("SIGABA_GPU_DEVICES") {
                id.mapping = raw
                    .split(',')
                    .map(str::parse)
                    .collect::<std::result::Result<Vec<i32>, _>>()?;
            }
            let mut available = u64::MAX;
            let mut uuids = vec![];
            for &device in &id.mapping {
                let info = sigaba_kernel_abi::gpu::info(device)?;
                if uuids.contains(&info.uuid()) {
                    return Err("duplicate device".into());
                }
                uuids.push(info.uuid());
                id.driver = info.driver;
                available = available.min(info.free)
            }
            id.uuid = uuids.join(",");
            return Ok((id, available));
        }
    }
    Ok((id, u64::MAX))
}
#[cfg(feature = "gpu")]
pub(crate) mod driver {
    use super::*;
    use crate::gpu_memory::Arena;
    use sigaba_exec_graph::EvaluatedPtxLaunch;
    use sigaba_kernel_abi::{RawView, gpu::*};
    pub struct Gpu {
        pub device: Device,
        pub locations: std::collections::BTreeMap<PhysicalValueId, StorageRef>,
        base: u64,
        host: u64,
        table: u64,
        staging: Staging,
        stride: u64,
    }
    impl Gpu {
        pub fn new(
            device_id: i32,
            arena: Arena,
            table: u64,
            align: u64,
            width: u64,
        ) -> Result<Self> {
            let mut device = Device::new(device_id)?;
            let mut alloc = |n: u64, h| -> Result<u64> {
                if n == 0 {
                    return Ok(0);
                }
                Ok(device
                    .alloc(n.checked_add(align - 1).ok_or("overflow")?, h)?
                    .next_multiple_of(align))
            };
            let base = alloc(arena.device, false)?;
            let host = alloc(arena.pinned, true)?;
            let staging = device.staging(table.max(1))?;
            let stride = table / width;
            let table = if table == 0 {
                0
            } else {
                device
                    .alloc(table + align - 1, false)?
                    .next_multiple_of(align)
            };
            Ok(Self {
                device,
                locations: arena.slots,
                base,
                host,
                table,
                staging,
                stride,
            })
        }
        pub fn ptr(&self, id: u32) -> u64 {
            match self.locations[&PhysicalValueId(id)] {
                StorageRef::Device(x) => self.base + x,
                StorageRef::Pinned(x) => self.host + x,
            }
        }
        pub fn call(
            &mut self,
            id: &str,
            l: EvaluatedPtxLaunch,
            params: &[u64],
            inputs: &[(RawView, u64)],
            outputs: &[(RawView, u64)],
            scratch: u64,
            coins: &[u8],
            repeat: Option<(u64, u64, u32, bool)>,
            lanes: usize,
            increments: &[u64],
            extra_in: &[(RawView, u64)],
            extra_out: &[(RawView, u64)],
        ) -> Result<u32> {
            if lanes == 0 {
                return Ok(0);
            }
            let ni = inputs.len() / lanes;
            let no = outputs.len() / lanes;
            let i = self.table + 16 + 8 * params.len() as u64;
            let o = i + 16 * ni as u64;
            let steps = o + 16 * no as u64;
            let s = (steps + 8 * increments.len() as u64).next_multiple_of(16);
            let tape = (s + scratch).next_multiple_of(8);
            let status = self.table;
            let slot = self.stride as usize;
            let bytes = self.staging.bytes();
            let coin_len = coins.len() / lanes;
            for lane in 0..lanes {
                let row = &mut bytes[lane * slot..(lane + 1) * slot];
                row[..16].fill(0);
                let words = params.iter().copied().chain(
                    inputs[lane * ni..(lane + 1) * ni]
                        .iter()
                        .chain(&outputs[lane * no..(lane + 1) * no])
                        .flat_map(|(view, address)| [*address, view.len]),
                );
                for (chunk, v) in row[16..]
                    .chunks_exact_mut(8)
                    .zip(words.chain(increments.iter().copied()))
                {
                    chunk.copy_from_slice(&v.to_le_bytes())
                }
                if coin_len > 0 {
                    let offset = (tape - status) as usize;
                    row[offset..offset + coin_len]
                        .copy_from_slice(&coins[lane * coin_len..(lane + 1) * coin_len]);
                }
            }
            let control = repeat.map(|(max, flag, flag_bytes, host)| Control {
                max,
                until: if host { 2 } else { (flag != 0) as i32 },
                flag_bytes,
                flag,
                stride: coins.len() as u64 / max,
                tape,
                coins: if coins.is_empty() {
                    0
                } else {
                    (tape + coins.len() as u64).next_multiple_of(8)
                },
                status,
                result: status + 4,
                counter: status + 8,
                views: i,
                increments: steps,
                count: increments.len() as u64,
            });
            let used = if coins.is_empty() {
                s - status
            } else {
                tape - status + coin_len as u64
            };
            let mut up = vec![(self.table, &bytes[..(lanes - 1) * slot + used as usize])];
            let mut results = vec![[0; 4]; lanes];
            let mut down = results
                .iter_mut()
                .enumerate()
                .map(|(lane, v)| {
                    (
                        status + lane as u64 * self.stride + if control.is_some() { 4 } else { 0 },
                        v.as_mut_slice(),
                    )
                })
                .collect::<Vec<_>>();
            // Stage outputs separately so an authorized input alias never creates overlapping Rust references.
            let outputs = outputs.iter().chain(extra_out).copied().collect::<Vec<_>>();
            let mut staged: Vec<_> = outputs
                .iter()
                .map(|(v, _)| vec![0; v.len as usize])
                .collect();
            for ((_, ptr), buf) in outputs.iter().zip(&mut staged) {
                down.push((*ptr, buf))
            }
            let [x, y, z] = l.grid;
            let [a, b, c] = l.block;
            unsafe {
                for (v, d) in inputs.iter().chain(extra_in) {
                    up.push((
                        *d,
                        std::slice::from_raw_parts(v.ptr as *const u8, v.len as usize),
                    ))
                }
                self.device.replay(
                    id,
                    [x, y, z, a, b, c, l.shared_bytes, l.cooperative as u32],
                    [
                        self.table + 16,
                        i,
                        o,
                        s,
                        if coins.is_empty() { 0 } else { tape },
                        status,
                    ],
                    control,
                    lanes,
                    self.stride,
                    &up,
                    &mut down,
                )?;
                for ((v, _), data) in outputs.iter().zip(staged) {
                    std::ptr::copy_nonoverlapping(data.as_ptr(), v.ptr as *mut u8, data.len());
                }
            }
            Ok(results
                .into_iter()
                .map(u32::from_le_bytes)
                .max()
                .unwrap_or(0)
                .min(2))
        }
    }
}

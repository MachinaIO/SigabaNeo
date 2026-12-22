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
        staging: Vec<Staging>,
        pending: usize,
        uploads: Vec<Vec<u8>>,
        pub syncs: usize,
        pub downloads: usize,
        pub upload_count: usize,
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
            let stride = table / width;
            // Reserve the first 16 bytes for the stream's aggregate status.
            let table = alloc(table.max(16).checked_add(16).ok_or("overflow")?, false)? + 16;
            Ok(Self {
                device,
                locations: arena.slots,
                base,
                host,
                table,
                staging: vec![],
                pending: 0,
                uploads: vec![],
                syncs: 0,
                downloads: 0,
                upload_count: 0,
                stride,
            })
        }
        pub fn ptr(&self, id: u32) -> u64 {
            match self.locations[&PhysicalValueId(id)] {
                StorageRef::Device(x) => self.base + x,
                StorageRef::Pinned(x) => self.host + x,
            }
        }
        pub fn upload(&mut self, id: u32, data: &[u8]) -> Result<()> {
            // Own the snapshot until the stream has consumed it, even on errors.
            self.uploads.push(data.to_vec());
            self.upload_count += 1;
            unsafe {
                self.device
                    .upload(self.ptr(id), self.uploads.last().unwrap())?;
            }
            Ok(())
        }
        pub fn finish(&mut self, mut down: Vec<(u64, &mut [u8])>) -> Result<u32> {
            if self.pending == 0 && down.is_empty() && self.uploads.is_empty() {
                return Ok(0);
            }
            let mut status = [0; 4];
            self.downloads += down.len();
            self.syncs += 1;
            let mut copies = down
                .iter_mut()
                .map(|(p, b)| (*p, &mut **b))
                .collect::<Vec<_>>();
            if self.pending != 0 {
                copies.push((self.table - 16, &mut status));
            }
            unsafe {
                self.device.finish(&mut copies)?;
            }
            self.pending = 0;
            self.uploads.clear();
            Ok(u32::from_le_bytes(status))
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
        ) -> Result<u32> {
            if lanes == 0 {
                return Ok(0);
            }
            // Stream order serializes device table reuse after reduction. Host
            // descriptors need separate storage until their copies complete.
            const SLOTS: usize = 16;
            let index = self.pending % SLOTS;
            if self.pending >= SLOTS {
                self.staging[index].wait()?;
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
            let size = (lanes as u64) * self.stride;
            if index == self.staging.len() {
                self.staging.push(self.device.staging(size)?);
            }
            if self.staging[index].bytes().len() < size as usize {
                self.staging[index] = self.device.staging(size)?;
            }
            let bytes = self.staging[index].bytes();
            self.pending += 1;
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
            let statuses = (0..lanes)
                .map(|lane| {
                    status + lane as u64 * self.stride + if control.is_some() { 4 } else { 0 }
                })
                .collect::<Vec<_>>();
            let [x, y, z] = l.grid;
            let [a, b, c] = l.block;
            unsafe {
                self.device
                    .upload(self.table, &bytes[..(lanes - 1) * slot + used as usize])?;
                self.staging[index].record(&self.device)?;
                self.device.launch(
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
                )?;
                self.device
                    .reduce(self.table - 16, &statuses, self.pending == 1)?;
            }
            Ok(0)
        }
    }
}

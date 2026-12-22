use crate::{Result, artifact_store::*, execution_plan::*, gpu_memory::*, gpu_planner::*};
use sigaba_exec_graph::{ExecNode::*, audit::*, validate::*, *};
use sigaba_kernel_abi::{RawView, SigabaX86Image};
use std::{
    collections::{BTreeMap, BTreeSet},
    io::Read,
    time::Instant,
};

struct Buffer {
    resident: Option<usize>,
    device_dirty: bool,
    host_dirty: bool,
    raw: Vec<u8>,
    base: usize,
    stride: u64,
    size: u64,
    count: u64,
}
impl Buffer {
    fn new(b: &BufferDesc) -> Result<Self> {
        let stride = stride(b)?;
        let count = b.family_count.unwrap_or(1);
        let n = stride
            .checked_mul(count)
            .and_then(|x| x.checked_add(b.align))
            .ok_or("buffer overflow")? as usize;
        let mut raw = vec![];
        raw.try_reserve_exact(n)?;
        raw.resize(n, 0u8);
        let base = raw.as_ptr().align_offset(b.align as usize);
        Ok(Self {
            resident: None,
            device_dirty: false,
            host_dirty: false,
            raw,
            base,
            stride,
            size: b.element_bytes,
            count,
        })
    }
    #[cfg(feature = "gpu")]
    fn bytes(&mut self) -> &mut [u8] {
        &mut self.raw[self.base..self.base + (self.stride * self.count) as usize]
    }
    fn member(&self, j: u64) -> &[u8] {
        let a = self.base + (self.stride * j) as usize;
        &self.raw[a..a + self.size as usize]
    }
    fn set(&mut self, b: &[u8]) -> Result<()> {
        if b.len() as u64 != self.size * self.count {
            return Err("input size mismatch".into());
        }
        for j in 0..self.count {
            let a = self.base + (self.stride * j) as usize;
            let start = (self.size * j) as usize;
            self.raw[a..a + self.size as usize]
                .copy_from_slice(&b[start..start + self.size as usize])
        }
        Ok(())
    }
    fn number(&self) -> u64 {
        let mut n = [0; 8];
        let b = self.member(0);
        let len = b.len().min(8);
        n[..len].copy_from_slice(&b[..len]);
        u64::from_le_bytes(n)
    }
}
type Axes = BTreeMap<u32, (u64, u64)>;
type Loops = BTreeMap<u32, u64>;
pub type Oracle = fn(u32, &str, &[Vec<u8>]) -> Result<Vec<Vec<u8>>>;
pub struct Runner<'a> {
    g: &'a ExecGraph,
    buf: BTreeMap<u32, Buffer>,
    cpu: BTreeMap<String, SigabaX86Image>,
    #[cfg(feature = "gpu")]
    gpu: Vec<crate::gpu_executor::driver::Gpu>,
    owner: usize,
    plan: FrozenGpuPlan,
    pub store: Store,
    pub oracle: Option<Oracle>,
    pub profile: BTreeMap<String, f64>,
    pub nodes: BTreeMap<String, f64>,
    node_ids: BTreeMap<usize, usize>,
    draws: BTreeMap<usize, (usize, usize)>,
    tape: Vec<u8>,
    limits: BTreeMap<usize, u64>,
    trial: bool,
    full_regions: BTreeSet<usize>,
    pending_status: u32,
    extrapolated: f64,
}
fn key(n: &ExecNode) -> usize {
    n as *const _ as usize
}
// Follow buffer dependencies to a fixed point, including loop-carried values.
// Dynamic gathers are represented by a slice with a dynamic family index.
fn control_regions(root: &ExecNode) -> Result<BTreeSet<usize>> {
    let mut required = BTreeSet::new();
    let mut sources = BTreeMap::<u32, Vec<u32>>::new();
    let mut writers = Vec::new();
    visit(root, &mut |n| {
        let mut index = |expr| {
            if let Some(IndexExpr::Dynamic { index_buffer }) = expr {
                required.insert(index_buffer);
            }
        };
        let (reads, writes): (&[BufferSlice], &[BufferSlice]) = match n {
            Call {
                inputs, outputs, ..
            }
            | OracleCall {
                inputs, outputs, ..
            } => (inputs, outputs),
            Copy { src, dst } => (std::slice::from_ref(src), std::slice::from_ref(dst)),
            Select {
                selector_buf,
                candidates,
                dst,
            } => {
                required.insert(*selector_buf);
                (candidates, std::slice::from_ref(dst))
            }
            ImportArtifact { member, dst, .. } => {
                index(*member);
                (&[], std::slice::from_ref(dst))
            }
            ExportArtifact { member, src, .. } => {
                index(*member);
                (std::slice::from_ref(src), &[])
            }
            Until { flag_buffer, .. } => {
                required.insert(*flag_buffer);
                return Ok(());
            }
            _ => return Ok(()),
        };
        for v in reads.iter().chain(writes) {
            if let Some(IndexExpr::Dynamic { index_buffer }) = v.family_index {
                required.insert(index_buffer);
            }
        }
        for dst in writes {
            writers.push((key(n), dst.buffer));
            sources
                .entry(dst.buffer)
                .or_default()
                .extend(reads.iter().map(|v| v.buffer));
        }
        Ok(())
    })?;
    let mut work: Vec<_> = required.iter().copied().collect();
    while let Some(id) = work.pop() {
        for src in sources.remove(&id).unwrap_or_default() {
            if required.insert(src) {
                work.push(src);
            }
        }
    }
    let mut full: BTreeSet<_> = writers
        .into_iter()
        .filter_map(|(k, id)| required.contains(&id).then_some(k))
        .collect();
    fn mark(n: &ExecNode, full: &mut BTreeSet<usize>) -> bool {
        let writes = match n {
            Seq { nodes } => nodes.iter().fold(false, |any, x| mark(x, full) || any),
            Loop { body, .. }
            | Until { body, .. }
            | Parallel { body, .. }
            | TileParallel { body, .. } => mark(body, full),
            _ => full.contains(&key(n)),
        };
        if writes && matches!(n, Loop { .. } | Parallel { .. } | TileParallel { .. }) {
            full.insert(key(n));
        }
        writes
    }
    mark(root, &mut full);
    Ok(full)
}
fn plus(a: u64, b: u64) -> Result<u64> {
    a.checked_add(b).ok_or_else(|| "size overflow".into())
}
fn mul(a: u64, b: u64) -> Result<u64> {
    a.checked_mul(b).ok_or_else(|| "size overflow".into())
}
#[derive(Default)]
struct Layout {
    draws: BTreeMap<usize, (usize, usize)>,
    table: u64,
    bytes: u64,
}
impl Layout {
    fn walk(
        &mut self,
        n: &ExecNode,
        axes: &mut Axes,
        tiles: &Tiles,
        reps: u64,
        inner: u64,
    ) -> Result<()> {
        match n {
            Call {
                inputs,
                outputs,
                scalar_params,
                coin_bytes,
                scratch_bytes,
                ..
            } => {
                let coins = coin_bytes.eval(axes)?;
                let header = plus(
                    16 + 24 * (inputs.len() + outputs.len()) as u64
                        + 8 * scalar_params.len() as u64,
                    15,
                )? & !15;
                let scratch_aligned = plus(scratch_bytes.eval(axes)?, 7)? & !7;
                let stream_aligned = plus(mul(coins, inner)?, 7)? & !7;
                let size = plus(plus(header, scratch_aligned)?, plus(stream_aligned, coins)?)?;
                self.table = self.table.max(size);
                let d = self.draws.entry(key(n)).or_default();
                d.1 = plus(d.1 as u64, mul(coins, reps)?)? as usize;
            }
            Seq { nodes } => {
                for x in nodes {
                    self.walk(x, axes, tiles, reps, inner)?
                }
            }
            Parallel { count, body, .. } => self.walk(body, axes, tiles, mul(reps, *count)?, 1)?,
            Loop { count, body, .. }
            | Until {
                max_count: count,
                body,
                ..
            } => self.walk(body, axes, tiles, mul(reps, *count)?, *count)?,
            TileParallel { axis_var, body, .. } => {
                for &t in &tiles[axis_var] {
                    axes.insert(*axis_var, t);
                    self.walk(body, axes, tiles, reps, 1)?
                }
                axes.remove(axis_var);
            }
            _ => {}
        }
        Ok(())
    }
}
impl<'a> Runner<'a> {
    /// # Safety
    /// Native code must be trusted to implement the declared ABI and memory access contract.
    pub unsafe fn new(
        g: &'a ExecGraph,
        m: &KernelManifest,
        audit: Option<&AuditRecord>,
        id: Identity,
        w: u64,
        c: u64,
        budget: u64,
        host: u64,
    ) -> Result<Self> {
        let ts = tiles(&g.root, c, id.mapping.len())?;
        validate_graph(
            g,
            &ValidationOptions {
                backend: &id.backend,
                audit_record: audit,
                allow_unaudited: audit.is_none(),
                planned_tiles: ts.clone(),
            },
        )?;
        if id.graph != g.canonical_digest()?
            || id.manifest != m.manifest_digest
            || id.audit.as_deref() != audit.map(|a| a.audit_digest.as_str())
            || w == 0
        {
            return Err("plan identity mismatch".into());
        }
        let mut node_ids = BTreeMap::new();
        let mut layout = Layout::default();
        layout.walk(&g.root, &mut Axes::new(), &ts, 1, 1)?;
        visit(&g.root, &mut |n| {
            node_ids.insert(key(n), node_ids.len());
            if let Some(d) = layout.draws.get_mut(&key(n)) {
                d.0 = layout.bytes as usize;
                layout.bytes = plus(layout.bytes, d.1 as u64)?
            }
            Ok(())
        })?;
        let align = g
            .buffers
            .iter()
            .map(|b| b.align)
            .max()
            .unwrap_or(16)
            .max(16);
        let tables = mul(plus(layout.table, 15)? & !15, w)?;
        let reserve = plus(
            if id.backend == "x86_64" {
                tables
            } else {
                plus(tables.max(16), 16)?
            },
            mul(2, align - 1)?,
        )?;
        let arena = allocate(
            spans(g)?,
            budget
                .checked_sub(reserve)
                .ok_or("descriptor budget exceeded")?,
            host,
        )?;
        let plan = FrozenGpuPlan {
            identity: id.clone(),
            selected_w: w,
            selected_c: c,
            peak_device_bytes: arena.device + reserve,
            pinned_bytes: arena.pinned,
            predicted_seconds: 0.,
            tiles: ts,
        };
        #[cfg(feature = "gpu")]
        let mut gpu = if id.backend != "x86_64" {
            id.mapping
                .iter()
                .map(|&device| {
                    crate::gpu_executor::driver::Gpu::new(device, arena.clone(), tables, align, w)
                })
                .collect::<Result<Vec<_>>>()?
        } else {
            vec![]
        };
        let mut cpu = BTreeMap::new();
        let mut loaded = std::collections::BTreeSet::new();
        visit(&g.root, &mut |n| {
            if let Call {
                artifacts, op_id, ..
            } = n
            {
                let entry = m.get(op_id, &id.backend).ok_or("missing manifest entry")?;
                let a =
                    select_backend_artifact(artifacts, &id.backend).ok_or("missing artifact")?;
                if entry.sha256 != a.sha256 || entry.symbol != a.symbol {
                    return Err("manifest mismatch".into());
                }
                if loaded.insert(op_id.clone()) {
                    let bytes = std::fs::read(m.resolve_path(entry))?;
                    if id.backend == "x86_64" {
                        cpu.insert(op_id.clone(), SigabaX86Image::load(&bytes, &entry.sha256)?);
                    } else {
                        #[cfg(feature = "gpu")]
                        for device in &mut gpu {
                            device
                                .device
                                .load(op_id, &bytes, &entry.sha256, &entry.symbol)?;
                        }
                        #[cfg(not(feature = "gpu"))]
                        return Err("GPU unavailable".into());
                    }
                }
            }
            Ok(())
        })?;
        let mut buf = BTreeMap::new();
        for b in &g.buffers {
            buf.insert(b.id, Buffer::new(b)?);
        }
        let mut tape = vec![];
        tape.try_reserve_exact(layout.bytes as usize)?;
        tape.resize(layout.bytes as usize, 0);
        Ok(Self {
            g,
            buf,
            cpu,
            #[cfg(feature = "gpu")]
            gpu,
            owner: 0,
            plan,
            store: Store::default(),
            oracle: None,
            profile: BTreeMap::new(),
            nodes: BTreeMap::new(),
            node_ids,
            draws: layout.draws,
            tape,
            limits: BTreeMap::new(),
            trial: false,
            full_regions: BTreeSet::new(),
            pending_status: 0,
            extrapolated: 0.,
        })
    }
    pub fn plan(&self) -> &FrozenGpuPlan {
        &self.plan
    }
    pub fn input(&mut self, id: u32, b: &[u8]) -> Result<()> {
        self.buf.get_mut(&id).ok_or("unknown input")?.set(b)
    }
    pub fn output(&self, id: u32) -> Vec<u8> {
        let b = &self.buf[&id];
        (0..b.count)
            .flat_map(|j| b.member(j).iter().copied())
            .collect()
    }
    #[cfg(feature = "gpu")]
    /// Cumulative data uploads, data downloads and stream synchronizations.
    pub fn gpu_counts(&self) -> (usize, usize, usize) {
        self.gpu.iter().fold((0, 0, 0), |(u, d, s), g| {
            (u + g.upload_count, d + g.downloads, s + g.syncs)
        })
    }
    fn boundary(&mut self, ids: &[u32]) -> Result<()> {
        #[cfg(feature = "gpu")]
        for (owner, gpu) in self.gpu.iter_mut().enumerate() {
            let mut down = vec![];
            for (&id, b) in &mut self.buf {
                if b.resident == Some(owner) && b.device_dirty && ids.contains(&id) {
                    b.device_dirty = false;
                    down.push((gpu.ptr(id), b.bytes()));
                }
            }
            self.pending_status = self.pending_status.max(gpu.finish(down)?);
        }
        #[cfg(not(feature = "gpu"))]
        let _ = ids;
        Ok(())
    }
    #[cfg(feature = "gpu")]
    fn prepare(&mut self, inputs: &[BufferSlice], outputs: &[BufferSlice]) -> Result<()> {
        for v in inputs.iter().chain(outputs) {
            let id = v.buffer;
            if self.buf[&id].resident == Some(self.owner) {
                continue;
            }
            if self.buf[&id].device_dirty {
                self.boundary(&[id])?;
            }
            let b = self.buf.get_mut(&id).unwrap();
            // Preserve other members and tile ranges across partial writes.
            if b.host_dirty || b.resident.is_some() || inputs.iter().any(|v| v.buffer == id) {
                self.gpu[self.owner].upload(id, b.bytes())?;
            }
            b.host_dirty = false;
            b.resident = Some(self.owner);
        }
        for v in outputs {
            self.buf.get_mut(&v.buffer).unwrap().device_dirty = true;
        }
        Ok(())
    }
    fn index(&mut self, e: Option<IndexExpr>, vars: &Loops, id: u32) -> Result<u64> {
        let j = match e {
            None => 0,
            Some(IndexExpr::Static(k)) => k,
            Some(IndexExpr::LoopVar {
                loop_var,
                offset,
                scale,
            }) => offset + scale * vars[&loop_var],
            Some(IndexExpr::Dynamic { index_buffer }) => {
                self.boundary(&[index_buffer])?;
                self.buf[&index_buffer].number()
            }
        };
        if j >= self.buf[&id].count {
            return Err("dynamic index fault".into());
        }
        Ok(j)
    }
    fn view(&mut self, v: &BufferSlice, a: &Axes, l: &Loops) -> Result<(RawView, u64)> {
        let j = self.index(v.family_index, l, v.buffer)?;
        let b = self.buf.get_mut(&v.buffer).ok_or("unknown buffer")?;
        let off = j * b.stride + v.byte_offset.eval(a)?;
        let len = v.byte_len.eval(a)?;
        let ptr = b.raw.as_mut_ptr() as u64 + b.base as u64 + off;
        #[cfg(feature = "gpu")]
        let device = self
            .gpu
            .get(self.owner)
            .map_or(0, |g| g.ptr(v.buffer) + off);
        #[cfg(not(feature = "gpu"))]
        let device = 0;
        Ok((RawView { ptr, len }, device))
    }
    fn read(&mut self, v: &BufferSlice, a: &Axes, l: &Loops) -> Result<Vec<u8>> {
        self.boundary(&[v.buffer])?;
        let b = self.view(v, a, l)?.0;
        Ok(unsafe { std::slice::from_raw_parts(b.ptr as *const u8, b.len as usize) }.to_vec())
    }
    fn write(&mut self, v: &BufferSlice, a: &Axes, l: &Loops, data: &[u8]) -> Result<()> {
        self.boundary(&[v.buffer])?;
        let b = self.view(v, a, l)?.0;
        let buffer = self.buf.get_mut(&v.buffer).unwrap();
        buffer.resident = None;
        buffer.host_dirty = true;
        if b.len != data.len() as u64 {
            return Err("output length mismatch".into());
        }
        unsafe { std::ptr::copy_nonoverlapping(data.as_ptr(), b.ptr as *mut u8, data.len()) }
        Ok(())
    }
    pub fn run(&mut self, coins: Option<&[u8]>) -> Result<u32> {
        if let Some(bytes) = coins {
            let len = self.tape.len();
            self.tape
                .copy_from_slice(bytes.get(..len).ok_or("short coin tape")?)
        } else if !self.tape.is_empty() {
            std::fs::File::open("/dev/urandom")?.read_exact(&mut self.tape)?
        }
        self.pending_status = 0;
        self.extrapolated = 0.;
        for b in self.buf.values_mut() {
            b.resident = None;
            b.device_dirty = false;
            b.host_dirty = false;
        }
        for port in &self.g.inputs {
            self.buf.get_mut(&port.buffer).unwrap().host_dirty = true;
        }
        self.owner = 0;
        self.profile.clear();
        self.nodes.clear();
        self.store.discard();
        let mut cursor = self
            .draws
            .iter()
            .map(|(&k, &(start, _))| (k, start))
            .collect();
        let mut status = self.eval(
            &self.g.root,
            &mut Axes::new(),
            &mut Loops::new(),
            &mut cursor,
            None,
        );
        if matches!(&status, Err(e) if e.to_string()=="dynamic index fault") {
            status = Ok(2)
        }
        let outputs = self.g.outputs.iter().map(|p| p.buffer).collect::<Vec<_>>();
        if let Err(e) = self.boundary(&outputs) {
            status = Err(e)
        }
        status = status.map(|v| v.max(self.pending_status));
        if !matches!(status, Ok(0)) || self.trial {
            self.store.discard()
        }
        status
    }
    fn charge(&mut self, n: &ExecNode, id: &str, start: Instant) {
        if self.trial {
            let elapsed = start.elapsed().as_secs_f64();
            *self.profile.entry(id.into()).or_default() += elapsed;
            *self
                .nodes
                .entry(format!("{} {id}", self.node_ids[&key(n)]))
                .or_default() += elapsed;
        }
    }
    fn sample_start(&mut self, mult: u64) -> Result<Option<(Instant, f64)>> {
        if mult <= 1 {
            return Ok(None);
        }
        self.boundary(&[])?;
        Ok(Some((Instant::now(), self.extrapolated)))
    }
    fn sample_end(&mut self, start: Option<(Instant, f64)>, mult: u64) -> Result<()> {
        if let Some((start, prior)) = start {
            self.boundary(&[])?;
            self.extrapolated +=
                (start.elapsed().as_secs_f64() + self.extrapolated - prior) * (mult - 1) as f64;
        }
        Ok(())
    }
    fn eval(
        &mut self,
        n: &ExecNode,
        a: &mut Axes,
        l: &mut Loops,
        cur: &mut BTreeMap<usize, usize>,
        repeat: Option<(u64, Option<u32>, u32)>,
    ) -> Result<u32> {
        let mut status = 0;
        match n {
            Seq { nodes } => {
                for x in nodes {
                    status = status.max(self.eval(x, a, l, cur, None)?)
                }
            }
            TileParallel {
                axis_var,
                body,
                total,
                max_tile,
                ..
            } => {
                let previous = self.owner;
                let devices = self.plan.identity.mapping.len();
                if self.trial && !self.full_regions.contains(&key(n)) {
                    let schedule =
                        fleet_schedule(*total, self.plan.selected_c.min(*max_tile), devices)?;
                    for class in schedule.wave_classes() {
                        let mult = class.multiplicity as u64;
                        let start = self.sample_start(mult)?;
                        for job in class.jobs {
                            self.owner = job.device;
                            a.insert(*axis_var, (job.start as u64, (job.end - job.start) as u64));
                            status = status.max(self.eval(body, a, l, cur, None)?);
                        }
                        self.sample_end(start, mult)?;
                    }
                } else {
                    for t in self.plan.tiles[axis_var].clone() {
                        self.owner =
                            (((t.0 as u128 + 1) * devices as u128 - 1) / (*total as u128)) as usize;
                        a.insert(*axis_var, t);
                        status = status.max(self.eval(body, a, l, cur, None)?);
                    }
                }
                self.owner = previous;
                a.remove(axis_var);
            }
            Loop {
                count,
                body,
                loop_var,
                ..
            }
            | Parallel {
                count,
                body,
                loop_var,
            }
            | Until {
                max_count: count,
                body,
                loop_var,
                ..
            } => {
                let bound = self.limits.get(&key(n)).copied().unwrap_or(*count);
                let width = self.plan.selected_w;
                let sample = self.trial
                    && !self.full_regions.contains(&key(n))
                    && matches!(n, Parallel { .. })
                    && bound > width;
                let mult = if sample { bound / width } else { 1 };
                let bound = if sample { width + bound % width } else { bound };
                let flag = if let Until { flag_buffer, .. } = n {
                    Some(*flag_buffer)
                } else {
                    None
                };
                #[cfg(feature = "gpu")]
                if matches!(n, Parallel { .. })
                    && !self.gpu.is_empty()
                    && let Call {
                        inputs,
                        outputs,
                        artifacts,
                        op_id,
                        scalar_params,
                        coin_bytes,
                        scratch_bytes,
                        ..
                    } = body.as_ref()
                {
                    let start = Instant::now();
                    let launch = select_backend_artifact(artifacts, &self.plan.identity.backend)
                        .and_then(|x| x.ptx_launch.as_ref())
                        .ok_or("missing launch")?
                        .eval(a)?;
                    let p = scalar_params
                        .iter()
                        .map(|x| x.eval(a))
                        .collect::<std::result::Result<Vec<_>, _>>()?;
                    if bound > 0 {
                        self.prepare(inputs, outputs)?;
                    }
                    for first in (0..bound).step_by(width as usize) {
                        let factor = if first == 0 { mult } else { 1 };
                        let timer = self.sample_start(factor)?;
                        let lanes = width.min(bound - first);
                        let mut ins = Vec::new();
                        let mut outs = Vec::new();
                        for j in first..first + lanes {
                            l.insert(*loop_var, j);
                            for v in inputs {
                                ins.push(self.view(v, a, l)?)
                            }
                            for v in outputs {
                                outs.push(self.view(v, a, l)?)
                            }
                        }
                        let pos = cur.get_mut(&key(body)).unwrap();
                        let end = *pos + mul(coin_bytes.eval(a)?, lanes)? as usize;
                        let coins = &self.tape[*pos..end];
                        *pos = end;
                        status = status.max(self.gpu[self.owner].call(
                            op_id,
                            launch,
                            &p,
                            &ins,
                            &outs,
                            scratch_bytes.eval(a)?,
                            coins,
                            None,
                            lanes as usize,
                            &[],
                        )?);
                        self.sample_end(timer, factor)?;
                    }
                    self.charge(body, op_id, start);
                    l.remove(loop_var);
                    return Ok(status);
                }
                let before = cur.clone();
                if bound > 0
                    && !matches!(n, Parallel { .. })
                    && self.plan.identity.control == GpuControlExecution::NativeConditional
                    && let Call {
                        inputs, outputs, ..
                    } = body.as_ref()
                    && inputs
                        .iter()
                        .chain(outputs)
                        .all(|v| !matches!(v.family_index, Some(IndexExpr::Dynamic { .. })))
                    && flag.is_none_or(|id| {
                        outputs.iter().any(|v| {
                            v.buffer == id && v.byte_len.eval(a).ok() == Some(self.buf[&id].size)
                        })
                    })
                {
                    l.insert(*loop_var, 0);
                    let result = self.eval(body, a, l, cur, Some((bound, flag, *loop_var)));
                    l.remove(loop_var);
                    return result;
                }
                // Retry statuses are local to each attempt.
                let prior = if flag.is_some() {
                    self.boundary(&[])?;
                    std::mem::take(&mut self.pending_status)
                } else {
                    0
                };
                let timer = self.sample_start(mult)?;
                for j in 0..bound {
                    l.insert(*loop_var, j);
                    let local = if self.plan.identity.backend != "x86_64"
                        && let Some(id) = flag
                        && let Call { outputs, .. } = body.as_ref()
                        && outputs.iter().any(|v| {
                            v.buffer == id && v.byte_len.eval(a).ok() == Some(self.buf[&id].size)
                        }) {
                        Some((1, flag, *loop_var))
                    } else {
                        None
                    };
                    let attempt = self.eval(body, a, l, cur, local)?;
                    if j + 1 == width {
                        self.sample_end(timer, mult)?;
                    }
                    if let Some(id) = flag {
                        self.boundary(&[id])?;
                        let attempt = attempt.max(std::mem::take(&mut self.pending_status));
                        if attempt >= 2 || attempt == 0 && self.buf[&id].number() != 0 {
                            status = attempt;
                            for (k, v) in cur.iter_mut() {
                                *v =
                                    before[k] + (*v - before[k]) / (j + 1) as usize * bound as usize
                            }
                            break;
                        }
                        status = 1;
                    } else {
                        status = status.max(attempt)
                    }
                }
                status = status.max(prior);
                l.remove(loop_var);
            }
            Call {
                op_id,
                artifacts,
                inputs,
                outputs,
                scalar_params,
                scratch_bytes,
                coin_bytes,
                ..
            } => {
                let start = Instant::now();
                let p = scalar_params
                    .iter()
                    .map(|x| x.eval(a))
                    .collect::<std::result::Result<Vec<_>, _>>()?;
                let ins = inputs
                    .iter()
                    .map(|v| self.view(v, a, l))
                    .collect::<Result<Vec<_>>>()?;
                let outs = outputs
                    .iter()
                    .map(|v| self.view(v, a, l))
                    .collect::<Result<Vec<_>>>()?;
                let pos = cur.get_mut(&key(n)).unwrap();
                let end = *pos + mul(coin_bytes.eval(a)?, repeat.map_or(1, |x| x.0))? as usize;
                let coin_start = *pos;
                *pos = end;
                let scratch = scratch_bytes.eval(a)?;
                if let Some(cpu) = self.cpu.get(op_id) {
                    let raw = |v: &[(RawView, u64)]| v.iter().map(|v| v.0).collect::<Vec<_>>();
                    let mut tmp_words = vec![0u128; (scratch as usize).div_ceil(16)];
                    let tmp = unsafe {
                        std::slice::from_raw_parts_mut(
                            tmp_words.as_mut_ptr().cast::<u8>(),
                            scratch as usize,
                        )
                    };
                    let coin_slice = &self.tape[coin_start..end];
                    let mut coin_words = vec![0u64; coin_slice.len().div_ceil(8)];
                    let aligned_coins = unsafe {
                        let dst = std::slice::from_raw_parts_mut(
                            coin_words.as_mut_ptr().cast::<u8>(),
                            coin_slice.len(),
                        );
                        dst.copy_from_slice(coin_slice);
                        &*dst
                    };
                    status = unsafe { cpu.call(&p, &raw(&ins), &raw(&outs), tmp, aligned_coins) }
                } else {
                    #[cfg(feature = "gpu")]
                    {
                        let mut steps = vec![];
                        self.prepare(inputs, outputs)?;
                        if let Some((bound, _, axis)) = repeat {
                            for v in inputs.iter().chain(outputs) {
                                let delta = match v.family_index {
                                    Some(IndexExpr::LoopVar {
                                        loop_var, scale, ..
                                    }) if loop_var == axis && bound > 1 => {
                                        mul(self.buf[&v.buffer].stride, scale)?
                                    }
                                    _ => 0,
                                };
                                steps.push(delta);
                            }
                        }
                        let gpu = &mut self.gpu[self.owner];
                        let launch =
                            select_backend_artifact(artifacts, &self.plan.identity.backend)
                                .and_then(|x| x.ptx_launch.as_ref())
                                .ok_or("missing launch")?
                                .eval(a)?;
                        let spec = repeat.map(|(bound, flag, _)| {
                            (
                                bound,
                                flag.map_or(0, |id| gpu.ptr(id)),
                                flag.map_or(0, |id| self.buf[&id].size as u32),
                                self.plan.identity.control
                                    == GpuControlExecution::HostScheduledRegions,
                            )
                        });
                        status = gpu.call(
                            op_id,
                            launch,
                            &p,
                            &ins,
                            &outs,
                            scratch,
                            &self.tape[coin_start..end],
                            spec,
                            1,
                            &steps,
                        )?
                    }
                    #[cfg(not(feature = "gpu"))]
                    {
                        let _ = artifacts;
                        return Err("unknown opcode".into());
                    }
                }
                self.charge(n, op_id, start);
            }
            Copy { src, dst } => {
                let v = self.read(src, a, l)?;
                self.write(dst, a, l, &v)?
            }
            Select {
                selector_buf,
                candidates,
                dst,
            } => {
                self.boundary(&[*selector_buf])?;
                let Some(src) = candidates.get(self.buf[selector_buf].number() as usize) else {
                    return Ok(2);
                };
                let v = self.read(src, a, l)?;
                self.write(dst, a, l, &v)?
            }
            ImportArtifact {
                artifact_id,
                member,
                dst,
            }
            | ExportArtifact {
                artifact_id,
                member,
                src: dst,
            } => {
                let art = self.g.artifact(*artifact_id).ok_or("unknown artifact")?;
                let k = Key(
                    art.production_id.clone(),
                    art.name.clone(),
                    member
                        .map(|_| self.index(*member, l, art.buffer))
                        .transpose()?,
                );
                if matches!(n, ImportArtifact { .. }) {
                    let v = if self.trial {
                        vec![0; dst.byte_len.eval(a)? as usize]
                    } else {
                        self.store.read(&k)?
                    };
                    self.write(dst, a, l, &v)?
                } else {
                    let data = self.read(dst, a, l)?;
                    self.store.stage(k, data)
                }
            }
            OracleCall {
                impl_id,
                channel,
                inputs,
                outputs,
            } => {
                self.boundary(&inputs.iter().map(|v| v.buffer).collect::<Vec<_>>())?;
                let args = inputs
                    .iter()
                    .map(|v| self.read(v, a, l))
                    .collect::<Result<Vec<_>>>()?;
                let values =
                    self.oracle.ok_or("oracle implementation required")?(*channel, impl_id, &args)?;
                if values.len() != outputs.len() {
                    return Ok(2);
                }
                for (v, data) in outputs.iter().zip(values) {
                    self.write(v, a, l, &data)?
                }
            }
        }
        Ok(status)
    }
    pub fn estimate(&mut self) -> Result<(f64, BTreeMap<String, f64>)> {
        self.full_regions = control_regions(&self.g.root)?;
        let mut roots = vec![];
        fn collect(
            n: &ExecNode,
            weight: f64,
            full: &BTreeSet<usize>,
            roots: &mut Vec<(Vec<usize>, f64)>,
        ) {
            match n {
                Loop { count, body, .. } => {
                    let full_loop = full.contains(&key(n));
                    if *count > 1 && !full_loop {
                        roots.push((vec![key(n)], weight * (*count - 1) as f64))
                    }
                    if *count > 0 {
                        let inner = if full_loop {
                            weight
                        } else {
                            weight * *count as f64
                        };
                        collect(body, inner, full, roots)
                    }
                }
                Seq { nodes } => {
                    let mut siblings = BTreeMap::<u64, Vec<usize>>::new();
                    for child in nodes {
                        if let Loop { count, body, .. } = child {
                            let full_loop = full.contains(&key(child));
                            if *count > 1 && !full_loop {
                                siblings.entry(*count).or_default().push(key(child))
                            }
                            if *count > 0 {
                                let inner = if full_loop {
                                    weight
                                } else {
                                    weight * *count as f64
                                };
                                collect(body, inner, full, roots)
                            }
                        } else {
                            collect(child, weight, full, roots)
                        }
                    }
                    for (count, group) in siblings {
                        roots.push((group, weight * (count - 1) as f64))
                    }
                }
                Parallel { body, .. } | Until { body, .. } | TileParallel { body, .. } => {
                    collect(body, weight, full, roots)
                }
                _ => {}
            }
        }
        collect(&self.g.root, 1., &self.full_regions, &mut roots);
        let mut kernels = vec![];
        let mut retries = BTreeMap::new();
        visit(&self.g.root, &mut |n| {
            match n {
                Call { artifacts, .. } => kernels.push(
                    select_backend_artifact(artifacts, &self.plan.identity.backend)
                        .ok_or("missing artifact")?
                        .sha256
                        .clone(),
                ),
                Until {
                    max_count,
                    expected_iters,
                    loop_var,
                    ..
                } => {
                    retries.insert(
                        loop_var.to_string(),
                        expected_iters.unwrap_or(*max_count as f64),
                    );
                }
                _ => {}
            }
            Ok(())
        })?;
        let saved: Vec<_> = self
            .buf
            .iter()
            .map(|(&id, b)| (id, b.raw.clone()))
            .collect();
        let restore = |r: &mut Self| {
            for (id, v) in &saved {
                r.buf.get_mut(id).unwrap().raw.copy_from_slice(v)
            }
        };
        let production_store = std::mem::take(&mut self.store);
        self.trial = true;
        let result = (|| {
            visit(&self.g.root, &mut |n| {
                if matches!(n, Until { .. })
                    || (matches!(n, Loop { count: 1.., .. })
                        && !self.full_regions.contains(&key(n)))
                {
                    self.limits.insert(key(n), 1);
                }
                Ok(())
            })?;
            let probe = |r: &mut Self| -> Result<f64> {
                restore(r);
                let mut limits = vec![r.plan.selected_w, r.plan.selected_c];
                visit(&r.g.root, &mut |n| {
                    if let Some(limit) = r.limits.get(&key(n)) {
                        limits.push(*limit)
                    }
                    Ok(())
                })?;
                let id = &r.plan.identity;
                #[cfg(feature = "gpu")]
                let context = r.gpu.first().map_or(0, |g| g.device.context());
                #[cfg(not(feature = "gpu"))]
                let context = 0;
                let cache_key = crate::gpu_timing_cache::ProbeKey {
                    mapping: id.mapping.clone(),
                    uuid: id.uuid.clone(),
                    driver: id.driver,
                    context,
                    native_build: format!(
                        "{}-{}-{:?}",
                        env!("CARGO_PKG_VERSION"),
                        id.backend,
                        id.control
                    ),
                    region_dag: format!("{}-{}-{:?}", id.graph, id.manifest, id.audit),
                    limits,
                    kernels: kernels.clone(),
                };
                crate::gpu_timing_cache::measure(cache_key, || {
                    let mut total = 0.;
                    for trial in 0..3 {
                        restore(r);
                        let now = Instant::now();
                        if r.run(None)? == 2 {
                            return Err("probe fault".into());
                        }
                        if trial > 0 {
                            total += now.elapsed().as_secs_f64() + r.extrapolated
                        }
                    }
                    Ok(total / 2.)
                })
            };
            // Warm up graph instantiation and establish a profile even for cached timings.
            if self.run(None)? == 2 {
                return Err("warmup fault".into());
            }
            let base = probe(self)?;
            let baseline = self.profile.clone();
            let baseline_nodes = self.nodes.clone();
            let mut estimate = base;
            for (group, count) in roots {
                for &k in &group {
                    self.limits.insert(k, 2);
                }
                let two = probe(self)?;
                for k in group {
                    self.limits.insert(k, 1);
                }
                estimate += count * (two - base);
            }
            self.profile = baseline;
            self.nodes = baseline_nodes;
            Ok((estimate.max(base), retries))
        })();
        self.trial = false;
        self.limits.clear();
        restore(self);
        self.store = production_store;
        result
    }
}

//! Plan-time validation of `ExecGraph` enforcing all rules in specification §4.1:
//! 1. Checked `u64` slice and family-member bounds (`Static`, `LoopVar`, read-only `Dynamic`).
//! 2. Exact byte-range initialization and carried-buffer compatibility.
//! 3. Conservative cross-iteration WW/RW conflict checks, single-`Call` disjoint inputs and outputs,
//!    exact `in_place` byte-range equality, alignment checks, and `TileParallel` coverage/tail checks.
//! 4. Plan-time `audit-record.json` matching across all materialized `Call`s (unless unaudited).

use crate::audit::{AuditError, AuditRecord, CallAuditQuery};
use crate::{
    BufferDesc, BufferSlice, EXEC_GRAPH_ABI_VERSION, EXEC_GRAPH_FORMAT_VERSION, ExecGraph,
    ExecNode, IndexExpr,
};
use std::collections::{BTreeMap, BTreeSet};
use thiserror::Error;

#[derive(Debug, Error)]
pub enum ValidationError {
    #[error("unsupported ExecGraph format version {0}")]
    UnsupportedFormat(u32),
    #[error("unsupported ExecGraph ABI version {0}")]
    UnsupportedAbi(u32),
    #[error("duplicate buffer id {0}")]
    DuplicateBuffer(u32),
    #[error("duplicate artifact id {0}")]
    DuplicateArtifact(u32),
    #[error("buffer {id} has invalid alignment {align} (must be power of two >= 8)")]
    InvalidAlignment { id: u32, align: u64 },
    #[error("buffer {id} has zero family_count")]
    ZeroFamilyCount { id: u32 },
    #[error("unknown buffer id {0}")]
    UnknownBuffer(u32),
    #[error("unknown artifact id {0}")]
    UnknownArtifact(u32),
    #[error("invalid port binding '{name}': {detail}")]
    InvalidPort { name: String, detail: String },
    #[error("slice bounds error on buffer {buffer}: {detail}")]
    SliceBounds { buffer: u32, detail: String },
    #[error("family index error on buffer {buffer}: {detail}")]
    FamilyIndex { buffer: u32, detail: String },
    #[error("uninitialized byte range read on buffer {buffer}: [{start}, {end})")]
    UninitializedRead { buffer: u32, start: u64, end: u64 },
    #[error("loop/until error: {0}")]
    LoopError(String),
    #[error("tile parallel error: {0}")]
    TileError(String),
    #[error("parallel conflict on buffer {buffer}: {detail}")]
    ParallelConflict { buffer: u32, detail: String },
    #[error("call aliasing/alignment error in '{op_id}': {detail}")]
    CallError { op_id: String, detail: String },
    #[error(transparent)]
    Audit(#[from] AuditError),
}

#[derive(Clone, Debug, Default)]
pub struct ValidationOptions<'a> {
    pub backend: &'a str,
    pub audit_record: Option<&'a AuditRecord>,
    pub allow_unaudited: bool,
    /// Optional planned `(start, len)` intervals per `TileParallel.axis_var` to validate
    /// (including every multi-GPU tail). When empty for an axis, validates canonical tiles
    /// `[0, max_tile]` and any tail `[total - tail, tail]`.
    pub planned_tiles: BTreeMap<u32, Vec<(u64, u64)>>,
}

/// Half-open byte-range set `[start, end)` per buffer id for exact initialization tracking.
#[derive(Clone, Debug, Default)]
struct InitState {
    ranges: BTreeMap<u32, Vec<(u64, u64)>>,
}

impl InitState {
    fn mark_written(&mut self, buf: u32, start: u64, end: u64) {
        if start >= end {
            return;
        }
        let entry = self.ranges.entry(buf).or_default();
        entry.push((start, end));
        entry.sort_unstable();
        let mut merged: Vec<(u64, u64)> = Vec::with_capacity(entry.len());
        for (s, e) in entry.drain(..) {
            if let Some(last) = merged.last_mut()
                && s <= last.1
            {
                last.1 = last.1.max(e);
            } else {
                merged.push((s, e));
            }
        }
        *entry = merged;
    }

    fn is_covered(&self, buf: u32, start: u64, end: u64) -> bool {
        if start >= end {
            return true;
        }
        let Some(intervals) = self.ranges.get(&buf) else {
            return false;
        };
        let mut cur = start;
        for &(s, e) in intervals {
            if s > cur {
                return false;
            }
            if e > cur {
                cur = e;
                if cur >= end {
                    return true;
                }
            }
        }
        cur >= end
    }
}

#[derive(Clone, Copy, Debug)]
struct AccessRecord {
    buffer: u32,
    start: u64,
    end: u64,
    /// If `Some(var)`, this access is indexed exclusively by enclosing parallel `var` (non-overlapping across iterations).
    #[allow(dead_code)]
    disjoint_by_var: Option<u32>,
    is_write: bool,
}

#[derive(Clone, Debug)]
struct ArtifactAccess {
    production_id: String,
    name: String,
    member: Option<u64>,
    is_dynamic: bool,
    is_write: bool,
}

#[derive(Clone, Debug, Default)]
struct AccessLog {
    buffers: Vec<AccessRecord>,
    artifacts: Vec<ArtifactAccess>,
}

impl AccessLog {
    fn extend(&mut self, other: AccessLog) {
        self.buffers.extend(other.buffers);
        self.artifacts.extend(other.artifacts);
    }
}

struct Validator<'a> {
    indices: BTreeMap<u32, u64>,
    buffers: BTreeMap<u32, &'a BufferDesc>,
    artifacts: BTreeMap<u32, &'a crate::ArtifactDesc>,
    opts: &'a ValidationOptions<'a>,
    loop_bounds: BTreeMap<u32, u64>,
    tile_axes: BTreeMap<u32, (u64, u64)>,
    active_tile_var: Option<u32>,
}

fn extent(b: &BufferDesc) -> Result<u64, ValidationError> {
    b.element_bytes
        .checked_mul(b.family_count.unwrap_or(1))
        .ok_or_else(|| ValidationError::SliceBounds {
            buffer: b.id,
            detail: "family extent overflow".into(),
        })
}
pub fn validate_graph(
    graph: &ExecGraph,
    opts: &ValidationOptions<'_>,
) -> Result<(), ValidationError> {
    if graph.format_version != EXEC_GRAPH_FORMAT_VERSION {
        return Err(ValidationError::UnsupportedFormat(graph.format_version));
    }
    if graph.abi_version != EXEC_GRAPH_ABI_VERSION {
        return Err(ValidationError::UnsupportedAbi(graph.abi_version));
    }
    if opts.audit_record.is_none() && !opts.allow_unaudited {
        return Err(ValidationError::Audit(AuditError::Manifest(
            "certified execution requires --audit-record (or explicit --allow-unaudited)"
                .to_owned(),
        )));
    }

    let mut buffers = BTreeMap::new();
    for b in &graph.buffers {
        extent(b)?;
        if b.align < 8 || !b.align.is_power_of_two() {
            return Err(ValidationError::InvalidAlignment {
                id: b.id,
                align: b.align,
            });
        }
        if b.family_count == Some(0) {
            return Err(ValidationError::ZeroFamilyCount { id: b.id });
        }
        if buffers.insert(b.id, b).is_some() {
            return Err(ValidationError::DuplicateBuffer(b.id));
        }
    }

    let mut artifacts = BTreeMap::new();
    for a in &graph.artifacts {
        if !buffers.contains_key(&a.buffer) {
            return Err(ValidationError::UnknownBuffer(a.buffer));
        }
        if artifacts.insert(a.id, a).is_some() {
            return Err(ValidationError::DuplicateArtifact(a.id));
        }
    }

    let mut init = InitState::default();
    let mut input_names = BTreeSet::new();
    for inp in &graph.inputs {
        if !input_names.insert(&inp.name) {
            return Err(ValidationError::InvalidPort {
                name: inp.name.clone(),
                detail: "duplicate input port name".to_owned(),
            });
        }
        let b = buffers
            .get(&inp.buffer)
            .ok_or(ValidationError::UnknownBuffer(inp.buffer))?;
        init.mark_written(b.id, 0, extent(b)?);
    }

    let mut output_names = BTreeSet::new();
    for out in &graph.outputs {
        if !output_names.insert(&out.name) {
            return Err(ValidationError::InvalidPort {
                name: out.name.clone(),
                detail: "duplicate output port name".to_owned(),
            });
        }
        if !buffers.contains_key(&out.buffer) {
            return Err(ValidationError::UnknownBuffer(out.buffer));
        }
    }

    let mut validator = Validator {
        indices: BTreeMap::new(),
        buffers,
        artifacts,
        opts,
        loop_bounds: BTreeMap::new(),
        tile_axes: BTreeMap::new(),
        active_tile_var: None,
    };
    let mut accesses = AccessLog::default();
    validator.check_node(&graph.root, &mut init, &mut accesses)?;

    // Check every declared output buffer is initialized
    for out in &graph.outputs {
        let b = validator.buffers[&out.buffer];
        if !init.is_covered(b.id, 0, extent(b)?) {
            return Err(ValidationError::InvalidPort {
                name: out.name.clone(),
                detail: format!(
                    "output buffer {} is not fully initialized [0, {})",
                    b.id, b.element_bytes
                ),
            });
        }
    }

    Ok(())
}

impl<'a> Validator<'a> {
    fn check_index_expr(
        &self,
        buffer_id: u32,
        family_count: Option<u64>,
        idx: Option<IndexExpr>,
        allow_dynamic: bool,
        init: &InitState,
    ) -> Result<Option<u32>, ValidationError> {
        match (family_count, idx) {
            (None, None) => Ok(None),
            (None, Some(_)) => Err(ValidationError::FamilyIndex {
                buffer: buffer_id,
                detail: "non-family buffer must have family_index = None".to_owned(),
            }),
            (Some(_), None) => Err(ValidationError::FamilyIndex {
                buffer: buffer_id,
                detail: "family buffer must supply family_index".to_owned(),
            }),
            (Some(n), Some(IndexExpr::Static(k))) => {
                if k >= n {
                    return Err(ValidationError::FamilyIndex {
                        buffer: buffer_id,
                        detail: format!("static family_index {k} >= family_count {n}"),
                    });
                }
                Ok(None)
            }
            (
                Some(n),
                Some(IndexExpr::LoopVar {
                    loop_var,
                    scale,
                    offset,
                }),
            ) => {
                let Some(&bound) = self.loop_bounds.get(&loop_var) else {
                    return Err(ValidationError::FamilyIndex {
                        buffer: buffer_id,
                        detail: format!("LoopVar references non-enclosing loop_var {loop_var}"),
                    });
                };
                if bound > 0 {
                    let max_idx = scale
                        .checked_mul(bound - 1)
                        .and_then(|v| v.checked_add(offset))
                        .ok_or_else(|| ValidationError::FamilyIndex {
                            buffer: buffer_id,
                            detail: format!(
                                "LoopVar affine overflow: offset={offset}, scale={scale}, bound={bound}"
                            ),
                        })?;
                    if max_idx >= n {
                        return Err(ValidationError::FamilyIndex {
                            buffer: buffer_id,
                            detail: format!(
                                "LoopVar max index {max_idx} >= family_count {n} (offset={offset}, scale={scale}, bound={bound})"
                            ),
                        });
                    }
                }
                Ok(if scale > 0 { Some(loop_var) } else { None })
            }
            (Some(_), Some(IndexExpr::Dynamic { index_buffer })) => {
                if !allow_dynamic {
                    return Err(ValidationError::FamilyIndex {
                        buffer: buffer_id,
                        detail: "Dynamic family_index is forbidden on write destinations"
                            .to_owned(),
                    });
                }
                let ib = self
                    .buffers
                    .get(&index_buffer)
                    .ok_or(ValidationError::UnknownBuffer(index_buffer))?;
                if ib.family_count.is_some() || ib.element_bytes < 8 {
                    return Err(ValidationError::FamilyIndex {
                        buffer: buffer_id,
                        detail: format!(
                            "Dynamic index_buffer {index_buffer} must be a non-family >= 8-byte buffer"
                        ),
                    });
                }
                if !init.is_covered(index_buffer, 0, 8) {
                    return Err(ValidationError::UninitializedRead {
                        buffer: index_buffer,
                        start: 0,
                        end: 8,
                    });
                }
                Ok(None)
            }
        }
    }

    fn eval_slice(
        &self,
        slice: &BufferSlice,
        allow_dynamic: bool,
        init: &InitState,
    ) -> Result<(u64, u64, u64, Option<u32>), ValidationError> {
        let buf = self
            .buffers
            .get(&slice.buffer)
            .ok_or(ValidationError::UnknownBuffer(slice.buffer))?;
        let idx_var = self.check_index_expr(
            buf.id,
            buf.family_count,
            slice.family_index,
            allow_dynamic,
            init,
        )?;
        let offset = slice.byte_offset.eval(&self.tile_axes).map_err(|detail| {
            ValidationError::SliceBounds {
                buffer: buf.id,
                detail,
            }
        })?;
        let len = slice.byte_len.eval(&self.tile_axes).map_err(|detail| {
            ValidationError::SliceBounds {
                buffer: buf.id,
                detail,
            }
        })?;
        let end = offset
            .checked_add(len)
            .ok_or_else(|| ValidationError::SliceBounds {
                buffer: buf.id,
                detail: format!("slice overflow: offset={offset}, len={len}"),
            })?;
        if end > buf.element_bytes {
            return Err(ValidationError::SliceBounds {
                buffer: buf.id,
                detail: format!(
                    "slice [{offset}, {end}) exceeds buffer element_bytes {}",
                    buf.element_bytes
                ),
            });
        }
        // Effective alignment of `base + offset`
        let eff_align = if offset == 0 {
            buf.align
        } else {
            buf.align.min(1u64 << offset.trailing_zeros().min(63))
        };
        let disjoint_var = idx_var.or_else(|| match slice.byte_offset {
            crate::TileExpr::Affine {
                axis_var,
                start_coeff,
                ..
            } if start_coeff > 0 => Some(axis_var),
            _ => None,
        });
        let member = match slice.family_index {
            Some(IndexExpr::Static(i)) => i,
            Some(IndexExpr::LoopVar {
                loop_var,
                scale,
                offset,
            }) => {
                if self.loop_bounds.get(&loop_var).copied() == Some(0) {
                    0
                } else {
                    self.indices
                        .get(&loop_var)
                        .copied()
                        .unwrap_or(0)
                        .checked_mul(scale)
                        .and_then(|v| v.checked_add(offset))
                        .ok_or_else(|| ValidationError::FamilyIndex {
                            buffer: buf.id,
                            detail: "LoopVar member index overflow".to_owned(),
                        })?
                }
            }
            Some(IndexExpr::Dynamic { .. }) => {
                for i in 0..buf.family_count.unwrap() {
                    let a = i * buf.element_bytes + offset;
                    if !init.is_covered(buf.id, a, a + len) {
                        return Err(ValidationError::UninitializedRead {
                            buffer: buf.id,
                            start: a,
                            end: a + len,
                        });
                    }
                }
                0
            }
            None => 0,
        };
        let byte_pos = member
            .checked_mul(buf.element_bytes)
            .and_then(|v| v.checked_add(offset))
            .ok_or_else(|| ValidationError::SliceBounds {
                buffer: buf.id,
                detail: "slice member byte offset overflow".to_owned(),
            })?;
        Ok((byte_pos, len, eff_align, disjoint_var))
    }

    fn check_node(
        &mut self,
        node: &ExecNode,
        init: &mut InitState,
        accesses: &mut AccessLog,
    ) -> Result<(), ValidationError> {
        match node {
            ExecNode::Seq { nodes } => {
                for child in nodes {
                    self.check_node(child, init, accesses)?;
                }
                Ok(())
            }
            ExecNode::Call {
                op_id,
                artifacts,
                shape_key,
                scalar_params,
                inputs,
                outputs,
                scratch_bytes,
                coin_bytes,
                in_place,
            } => {
                if !in_place.is_empty() && self.opts.audit_record.is_none() {
                    return Err(ValidationError::CallError {
                        op_id: op_id.clone(),
                        detail: "aliases require audit".into(),
                    });
                }
                for expr in shape_key {
                    expr.eval(&self.tile_axes)
                        .map_err(|detail| ValidationError::CallError {
                            op_id: op_id.clone(),
                            detail,
                        })?;
                }
                let mut eval_params = Vec::with_capacity(scalar_params.len());
                for expr in scalar_params {
                    eval_params.push(expr.eval(&self.tile_axes).map_err(|detail| {
                        ValidationError::CallError {
                            op_id: op_id.clone(),
                            detail,
                        }
                    })?);
                }
                let scratch = scratch_bytes.eval(&self.tile_axes).map_err(|detail| {
                    ValidationError::CallError {
                        op_id: op_id.clone(),
                        detail,
                    }
                })?;
                let coins = coin_bytes.eval(&self.tile_axes).map_err(|detail| {
                    ValidationError::CallError {
                        op_id: op_id.clone(),
                        detail,
                    }
                })?;

                // Validate inputs
                let mut in_eval = Vec::with_capacity(inputs.len());
                let mut in_sizes = Vec::with_capacity(inputs.len());
                let mut in_aligns = Vec::with_capacity(inputs.len());
                for slice in inputs {
                    let (off, len, eff_align, dvar) = self.eval_slice(slice, false, init)?;
                    if !init.is_covered(slice.buffer, off, off + len) {
                        return Err(ValidationError::UninitializedRead {
                            buffer: slice.buffer,
                            start: off,
                            end: off + len,
                        });
                    }
                    in_eval.push((slice, off, len, eff_align, dvar));
                    in_sizes.push(len);
                    in_aligns.push(eff_align);
                    accesses.buffers.push(AccessRecord {
                        buffer: slice.buffer,
                        start: off,
                        end: off + len,
                        disjoint_by_var: dvar,
                        is_write: false,
                    });
                }

                // Validate outputs (no dynamic family_index)
                let mut out_eval = Vec::with_capacity(outputs.len());
                let mut out_sizes = Vec::with_capacity(outputs.len());
                let mut out_aligns = Vec::with_capacity(outputs.len());
                for slice in outputs {
                    let (off, len, eff_align, dvar) = self.eval_slice(slice, false, init)?;
                    out_eval.push((slice, off, len, eff_align, dvar));
                    out_sizes.push(len);
                    out_aligns.push(eff_align);
                }

                // Check in_place indices are in range and exact byte-range equal
                for &(i, j) in in_place {
                    if i >= inputs.len() || j >= outputs.len() {
                        return Err(ValidationError::CallError {
                            op_id: op_id.clone(),
                            detail: format!("in_place pair ({i}, {j}) out of bounds"),
                        });
                    }
                    let (in_s, in_off, in_len, _, _) = in_eval[i];
                    let (out_s, out_off, out_len, _, _) = out_eval[j];
                    if in_s.buffer != out_s.buffer
                        || in_off != out_off
                        || in_len != out_len
                        || in_s.family_index != out_s.family_index
                    {
                        return Err(ValidationError::CallError {
                            op_id: op_id.clone(),
                            detail: format!(
                                "in_place pair ({i}, {j}) does not have exact byte-range equality"
                            ),
                        });
                    }
                }

                for (kind, views) in [("inputs", &in_eval), ("outputs", &out_eval)] {
                    for a in 0..views.len() {
                        for b in (a + 1)..views.len() {
                            let (sa, oa, la, _, _) = views[a];
                            let (sb, ob, lb, _, _) = views[b];
                            if sa.buffer == sb.buffer && ranges_overlap(oa, oa + la, ob, ob + lb) {
                                return Err(ValidationError::CallError {
                                    op_id: op_id.clone(),
                                    detail: format!(
                                        "{kind} {a} and {b} overlap on buffer {}",
                                        sa.buffer
                                    ),
                                });
                            }
                        }
                    }
                }
                // Check input/output overlap requires explicit in_place + exact equality
                for (i, &(in_s, in_off, in_len, _, _)) in in_eval.iter().enumerate() {
                    for (j, &(out_s, out_off, out_len, _, _)) in out_eval.iter().enumerate() {
                        if in_s.buffer == out_s.buffer
                            && ranges_overlap(in_off, in_off + in_len, out_off, out_off + out_len)
                            && !in_place.contains(&(i, j))
                        {
                            return Err(ValidationError::CallError {
                                op_id: op_id.clone(),
                                detail: format!(
                                    "input {i} and output {j} overlap on buffer {} without in_place permission",
                                    in_s.buffer
                                ),
                            });
                        }
                    }
                }

                // Audit-record matching at plan time
                if let Some(audit) = self.opts.audit_record {
                    let art_ref = select_backend_artifact(artifacts, self.opts.backend)
                        .ok_or_else(|| ValidationError::CallError {
                            op_id: op_id.clone(),
                            detail: format!(
                                "no artifact entry for backend '{}'",
                                self.opts.backend
                            ),
                        })?;
                    let ptx_launch = match &art_ref.ptx_launch {
                        Some(expr) => Some(expr.eval(&self.tile_axes).map_err(|detail| {
                            ValidationError::CallError {
                                op_id: op_id.clone(),
                                detail,
                            }
                        })?),
                        None => None,
                    };
                    let tile_coords = self
                        .active_tile_var
                        .and_then(|v| self.tile_axes.get(&v).copied());
                    let query = CallAuditQuery {
                        op_id,
                        backend: self.opts.backend,
                        symbol: &art_ref.symbol,
                        payload_sha256: &art_ref.sha256,
                        scalar_params: &eval_params,
                        in_sizes: &in_sizes,
                        out_sizes: &out_sizes,
                        in_aligns: &in_aligns,
                        out_aligns: &out_aligns,
                        scratch_bytes: scratch,
                        coin_bytes: coins,
                        in_place,
                        ptx_launch,
                        tile_coords,
                    };
                    audit.match_call(&query)?;
                }

                // Record output writes
                for (slice, off, len, _, dvar) in out_eval {
                    init.mark_written(slice.buffer, off, off + len);
                    accesses.buffers.push(AccessRecord {
                        buffer: slice.buffer,
                        start: off,
                        end: off + len,
                        disjoint_by_var: dvar,
                        is_write: true,
                    });
                }
                Ok(())
            }
            ExecNode::Parallel {
                count,
                loop_var,
                body,
            } => {
                if self.loop_bounds.contains_key(loop_var) {
                    return Err(ValidationError::LoopError(format!(
                        "shadowed loop_var {loop_var}"
                    )));
                }
                self.loop_bounds.insert(*loop_var, *count);
                let mut all = AccessLog::default();
                let mut merged = init.clone();
                if *count == 0 {
                    self.indices.insert(*loop_var, 0);
                    let mut local = init.clone();
                    let mut lane = AccessLog::default();
                    let res = self.check_node(body, &mut local, &mut lane);
                    self.indices.remove(loop_var);
                    self.loop_bounds.remove(loop_var);
                    res?;
                    return Ok(());
                }
                for i in 0..*count {
                    self.indices.insert(*loop_var, i);
                    let mut local = init.clone();
                    let mut lane = AccessLog::default();
                    self.check_node(body, &mut local, &mut lane)?;
                    check_parallel_conflicts(&all, &lane)?;
                    for (id, ranges) in local.ranges {
                        for (a, b) in ranges {
                            merged.mark_written(id, a, b)
                        }
                    }
                    all.extend(lane);
                }
                self.indices.remove(loop_var);
                self.loop_bounds.remove(loop_var);
                *init = merged;
                accesses.extend(all);
                Ok(())
            }
            ExecNode::TileParallel {
                total,
                axis_var,
                min_tile,
                max_tile,
                body,
            } => {
                if *total == 0 || *min_tile == 0 || *min_tile > *max_tile {
                    return Err(ValidationError::TileError(format!(
                        "invalid TileParallel bounds: total={total}, min_tile={min_tile}, max_tile={max_tile}"
                    )));
                }
                if self.tile_axes.contains_key(axis_var) {
                    return Err(ValidationError::TileError(format!(
                        "shadowed axis_var {axis_var}"
                    )));
                }
                let tiles: Vec<(u64, u64)> = match self.opts.planned_tiles.get(axis_var) {
                    Some(planned) => {
                        // Verify full [0, total) coverage and min_tile/max_tile constraints
                        let mut sorted = planned.clone();
                        sorted.sort_unstable();
                        let mut cursor = 0u64;
                        for &(s, l) in &sorted {
                            if s != cursor {
                                return Err(ValidationError::TileError(format!(
                                    "TileParallel axis {axis_var} gap/overlap at {cursor} (got start={s})"
                                )));
                            }
                            if l < *min_tile || l > *max_tile {
                                return Err(ValidationError::TileError(format!(
                                    "TileParallel axis {axis_var} tile length {l} outside [{min_tile}, {max_tile}]"
                                )));
                            }
                            cursor = cursor.checked_add(l).ok_or_else(|| {
                                ValidationError::TileError("tile sum overflow".to_owned())
                            })?;
                        }
                        if cursor != *total {
                            return Err(ValidationError::TileError(format!(
                                "TileParallel axis {axis_var} covers {cursor} != total {total}"
                            )));
                        }
                        sorted
                    }
                    None => {
                        let w = (*max_tile).min(*total);
                        if w < *min_tile {
                            return Err(ValidationError::TileError(format!(
                                "TileParallel total {total} < min_tile {min_tile}"
                            )));
                        }
                        let mut out = Vec::new();
                        let full = *total / w;
                        let tail = *total % w;
                        for i in 0..full {
                            out.push((i * w, w));
                        }
                        if tail > 0 {
                            if tail < *min_tile {
                                return Err(ValidationError::TileError(format!(
                                    "TileParallel tail length {tail} < min_tile {min_tile}"
                                )));
                            }
                            out.push((full * w, tail));
                        }
                        out
                    }
                };

                let prev_tile_var = self.active_tile_var;
                self.active_tile_var = Some(*axis_var);
                let mut merged_init = init.clone();
                let mut body_accesses = AccessLog::default();
                for &(start, len) in &tiles {
                    self.tile_axes.insert(*axis_var, (start, len));
                    let mut tile_init = init.clone();
                    let mut tile_accesses = AccessLog::default();
                    let res = self.check_node(body, &mut tile_init, &mut tile_accesses);
                    self.tile_axes.remove(axis_var);
                    res?;
                    if tiles.len() > 1 {
                        check_parallel_conflicts(&body_accesses, &tile_accesses)?;
                    }
                    for (buf, ranges) in tile_init.ranges {
                        for (s, e) in ranges {
                            merged_init.mark_written(buf, s, e);
                        }
                    }
                    body_accesses.extend(tile_accesses);
                }
                self.active_tile_var = prev_tile_var;
                *init = merged_init;
                accesses.extend(body_accesses);
                Ok(())
            }
            ExecNode::Loop {
                count,
                loop_var,
                carried,
                body,
            } => {
                if self.loop_bounds.contains_key(loop_var) {
                    return Err(ValidationError::LoopError(format!(
                        "shadowed loop_var {loop_var}"
                    )));
                }
                for &cid in carried {
                    let b = self
                        .buffers
                        .get(&cid)
                        .ok_or(ValidationError::UnknownBuffer(cid))?;
                    if !init.is_covered(cid, 0, extent(b)?) {
                        return Err(ValidationError::LoopError(format!(
                            "carried buffer {cid} must be initialized before Loop"
                        )));
                    }
                }
                self.loop_bounds.insert(*loop_var, *count);
                if *count == 0 {
                    self.indices.insert(*loop_var, 0);
                    let mut dry_init = init.clone();
                    let mut dry_accesses = AccessLog::default();
                    let res = self.check_node(body, &mut dry_init, &mut dry_accesses);
                    self.indices.remove(loop_var);
                    self.loop_bounds.remove(loop_var);
                    res?;
                    return Ok(());
                }
                for i in 0..if uses_index(body, *loop_var) {
                    *count
                } else {
                    (*count).min(1)
                } {
                    self.indices.insert(*loop_var, i);
                    self.check_node(body, init, accesses)?;
                }
                self.indices.remove(loop_var);
                self.loop_bounds.remove(loop_var);
                Ok(())
            }
            ExecNode::Until {
                max_count,
                loop_var,
                carried,
                flag_buffer,
                body,
                ..
            } => {
                if *max_count == 0 {
                    return Err(ValidationError::LoopError(
                        "Until max_count must be >= 1".to_owned(),
                    ));
                }
                if self.loop_bounds.contains_key(loop_var) {
                    return Err(ValidationError::LoopError(format!(
                        "shadowed loop_var {loop_var}"
                    )));
                }
                let fb = *self
                    .buffers
                    .get(flag_buffer)
                    .ok_or(ValidationError::UnknownBuffer(*flag_buffer))?;
                if fb.family_count.is_some() || (fb.element_bytes != 1 && fb.element_bytes != 8) {
                    return Err(ValidationError::LoopError(format!(
                        "Until flag_buffer {} must be a 1-byte or 8-byte non-family buffer",
                        flag_buffer
                    )));
                }
                for &cid in carried {
                    let b = self
                        .buffers
                        .get(&cid)
                        .ok_or(ValidationError::UnknownBuffer(cid))?;
                    if !init.is_covered(cid, 0, extent(b)?) {
                        return Err(ValidationError::LoopError(format!(
                            "carried buffer {cid} must be initialized before Until"
                        )));
                    }
                }
                self.loop_bounds.insert(*loop_var, *max_count);
                self.indices.insert(*loop_var, 0);
                let mut body_init = init.clone();
                let res = self.check_node(body, &mut body_init, accesses);
                res?;
                let mut subsequent = body_init.clone();
                for i in 1..if uses_index(body, *loop_var) {
                    *max_count
                } else {
                    1
                } {
                    self.indices.insert(*loop_var, i);
                    self.check_node(body, &mut subsequent, accesses)?;
                }
                self.indices.remove(loop_var);
                self.loop_bounds.remove(loop_var);
                accesses
                    .buffers
                    .push(read_access(*flag_buffer, fb.element_bytes));
                if !body_init.is_covered(*flag_buffer, 0, fb.element_bytes) {
                    return Err(ValidationError::LoopError(format!(
                        "Until body must initialize flag_buffer {}",
                        flag_buffer
                    )));
                }
                *init = body_init;
                Ok(())
            }
            ExecNode::Copy { src, dst } => {
                if let Some(IndexExpr::Dynamic { index_buffer }) = src.family_index {
                    accesses.buffers.push(read_access(index_buffer, 8));
                    if let Some(b) = self.buffers.get(&src.buffer) {
                        accesses.buffers.push(read_access(b.id, extent(b)?))
                    }
                }
                let (so, sl, _, sd) = self.eval_slice(src, true, init)?;
                if !init.is_covered(src.buffer, so, so + sl) {
                    return Err(ValidationError::UninitializedRead {
                        buffer: src.buffer,
                        start: so,
                        end: so + sl,
                    });
                }
                let (doff, dlen, _, dd) = self.eval_slice(dst, false, init)?;
                if sl != dlen {
                    return Err(ValidationError::SliceBounds {
                        buffer: dst.buffer,
                        detail: format!("Copy length mismatch: src={sl}, dst={dlen}"),
                    });
                }
                accesses.buffers.push(AccessRecord {
                    buffer: src.buffer,
                    start: so,
                    end: so + sl,
                    disjoint_by_var: sd,
                    is_write: false,
                });
                init.mark_written(dst.buffer, doff, doff + dlen);
                accesses.buffers.push(AccessRecord {
                    buffer: dst.buffer,
                    start: doff,
                    end: doff + dlen,
                    disjoint_by_var: dd,
                    is_write: true,
                });
                Ok(())
            }
            ExecNode::Select {
                selector_buf,
                candidates,
                dst,
            } => {
                if candidates.is_empty() {
                    return Err(ValidationError::CallError {
                        op_id: "Select".to_owned(),
                        detail: "Select requires at least one candidate".to_owned(),
                    });
                }
                let sb = self
                    .buffers
                    .get(selector_buf)
                    .ok_or(ValidationError::UnknownBuffer(*selector_buf))?;
                if sb.family_count.is_some() || sb.element_bytes < 8 {
                    return Err(ValidationError::CallError {
                        op_id: "Select".to_owned(),
                        detail: format!("selector_buf {selector_buf} must be >= 8 bytes"),
                    });
                }
                if !init.is_covered(*selector_buf, 0, 8) {
                    return Err(ValidationError::UninitializedRead {
                        buffer: *selector_buf,
                        start: 0,
                        end: 8,
                    });
                }
                let (doff, dlen, _, dd) = self.eval_slice(dst, false, init)?;
                accesses.buffers.push(read_access(*selector_buf, 8));
                for cand in candidates {
                    if let Some(IndexExpr::Dynamic { index_buffer }) = cand.family_index {
                        accesses.buffers.push(read_access(index_buffer, 8));
                        if let Some(b) = self.buffers.get(&cand.buffer) {
                            accesses.buffers.push(read_access(b.id, extent(b)?))
                        }
                    }
                    let (co, cl, _, cd) = self.eval_slice(cand, true, init)?;
                    if !init.is_covered(cand.buffer, co, co + cl) {
                        return Err(ValidationError::UninitializedRead {
                            buffer: cand.buffer,
                            start: co,
                            end: co + cl,
                        });
                    }
                    if cl != dlen {
                        return Err(ValidationError::SliceBounds {
                            buffer: cand.buffer,
                            detail: format!("Select candidate length {cl} != dst length {dlen}"),
                        });
                    }
                    accesses.buffers.push(AccessRecord {
                        buffer: cand.buffer,
                        start: co,
                        end: co + cl,
                        disjoint_by_var: cd,
                        is_write: false,
                    });
                }
                init.mark_written(dst.buffer, doff, doff + dlen);
                accesses.buffers.push(AccessRecord {
                    buffer: dst.buffer,
                    start: doff,
                    end: doff + dlen,
                    disjoint_by_var: dd,
                    is_write: true,
                });
                Ok(())
            }
            ExecNode::ImportArtifact {
                artifact_id,
                member,
                dst,
            } => {
                let art = *self
                    .artifacts
                    .get(artifact_id)
                    .ok_or(ValidationError::UnknownArtifact(*artifact_id))?;
                let art_buf = self.buffers[&art.buffer];
                self.check_index_expr(art_buf.id, art_buf.family_count, *member, true, init)?;
                if let Some(IndexExpr::Dynamic { index_buffer }) = member {
                    accesses.buffers.push(read_access(*index_buffer, 8))
                }
                if dst.byte_len.eval(&self.tile_axes) != Ok(art_buf.element_bytes) {
                    return Err(ValidationError::SliceBounds {
                        buffer: dst.buffer,
                        detail: "import size mismatch".into(),
                    });
                }
                let (doff, dlen, _, dd) = self.eval_slice(dst, false, init)?;
                init.mark_written(dst.buffer, doff, doff + dlen);
                accesses.buffers.push(AccessRecord {
                    buffer: dst.buffer,
                    start: doff,
                    end: doff + dlen,
                    disjoint_by_var: dd,
                    is_write: true,
                });
                let (member_idx, is_dynamic) = self.eval_artifact_member(*member)?;
                accesses.artifacts.push(ArtifactAccess {
                    production_id: art.production_id.clone(),
                    name: art.name.clone(),
                    member: member_idx,
                    is_dynamic,
                    is_write: false,
                });
                Ok(())
            }
            ExecNode::ExportArtifact {
                artifact_id,
                member,
                src,
            } => {
                let art = *self
                    .artifacts
                    .get(artifact_id)
                    .ok_or(ValidationError::UnknownArtifact(*artifact_id))?;
                let art_buf = self.buffers[&art.buffer];
                self.check_index_expr(art_buf.id, art_buf.family_count, *member, false, init)?;
                if src.byte_len.eval(&self.tile_axes) != Ok(art_buf.element_bytes) {
                    return Err(ValidationError::SliceBounds {
                        buffer: src.buffer,
                        detail: "export size mismatch".into(),
                    });
                }
                let (so, sl, _, sd) = self.eval_slice(src, false, init)?;
                if !init.is_covered(src.buffer, so, so + sl) {
                    return Err(ValidationError::UninitializedRead {
                        buffer: src.buffer,
                        start: so,
                        end: so + sl,
                    });
                }
                accesses.buffers.push(AccessRecord {
                    buffer: src.buffer,
                    start: so,
                    end: so + sl,
                    disjoint_by_var: sd,
                    is_write: false,
                });
                let (member_idx, is_dynamic) = self.eval_artifact_member(*member)?;
                accesses.artifacts.push(ArtifactAccess {
                    production_id: art.production_id.clone(),
                    name: art.name.clone(),
                    member: member_idx,
                    is_dynamic,
                    is_write: true,
                });
                Ok(())
            }
            ExecNode::OracleCall {
                inputs, outputs, ..
            } => {
                for slice in inputs {
                    let (so, sl, _, sd) = self.eval_slice(slice, false, init)?;
                    if !init.is_covered(slice.buffer, so, so + sl) {
                        return Err(ValidationError::UninitializedRead {
                            buffer: slice.buffer,
                            start: so,
                            end: so + sl,
                        });
                    }
                    accesses.buffers.push(AccessRecord {
                        buffer: slice.buffer,
                        start: so,
                        end: so + sl,
                        disjoint_by_var: sd,
                        is_write: false,
                    });
                }
                for slice in outputs {
                    let (doff, dlen, _, dd) = self.eval_slice(slice, false, init)?;
                    init.mark_written(slice.buffer, doff, doff + dlen);
                    accesses.buffers.push(AccessRecord {
                        buffer: slice.buffer,
                        start: doff,
                        end: doff + dlen,
                        disjoint_by_var: dd,
                        is_write: true,
                    });
                }
                Ok(())
            }
        }
    }

    fn eval_artifact_member(
        &self,
        member: Option<IndexExpr>,
    ) -> Result<(Option<u64>, bool), ValidationError> {
        match member {
            None => Ok((None, false)),
            Some(IndexExpr::Static(k)) => Ok((Some(k), false)),
            Some(IndexExpr::LoopVar {
                loop_var,
                scale,
                offset,
            }) => {
                if self.loop_bounds.get(&loop_var).copied() == Some(0) {
                    Ok((Some(0), false))
                } else {
                    let idx = self
                        .indices
                        .get(&loop_var)
                        .copied()
                        .unwrap_or(0)
                        .checked_mul(scale)
                        .and_then(|v| v.checked_add(offset))
                        .ok_or_else(|| ValidationError::FamilyIndex {
                            buffer: 0,
                            detail: "artifact member index overflow".to_owned(),
                        })?;
                    Ok((Some(idx), false))
                }
            }
            Some(IndexExpr::Dynamic { .. }) => Ok((None, true)),
        }
    }
}
fn uses_index(node: &ExecNode, var: u32) -> bool {
    use ExecNode::*;
    let indexed = |idx: Option<IndexExpr>| matches!(idx,Some(IndexExpr::LoopVar{loop_var,..})if loop_var==var);
    match node {
        Call {
            inputs, outputs, ..
        }
        | OracleCall {
            inputs, outputs, ..
        } => inputs
            .iter()
            .chain(outputs)
            .any(|s| indexed(s.family_index)),
        Copy { src, dst } => indexed(src.family_index) || indexed(dst.family_index),
        Select {
            candidates, dst, ..
        } => indexed(dst.family_index) || candidates.iter().any(|s| indexed(s.family_index)),
        ImportArtifact { dst, member, .. }
        | ExportArtifact {
            src: dst, member, ..
        } => indexed(*member) || indexed(dst.family_index),
        Seq { nodes } => nodes.iter().any(|n| uses_index(n, var)),
        Loop { body, .. }
        | Until { body, .. }
        | Parallel { body, .. }
        | TileParallel { body, .. } => uses_index(body, var),
    }
}
fn read_access(buffer: u32, end: u64) -> AccessRecord {
    AccessRecord {
        buffer,
        start: 0,
        end,
        disjoint_by_var: None,
        is_write: false,
    }
}
fn ranges_overlap(a0: u64, a1: u64, b0: u64, b1: u64) -> bool {
    !(a1 <= b0 || b1 <= a0)
}

/// Conservative cross-iteration WW and RW conflict check for `Parallel` / `TileParallel`
/// over both buffer byte ranges and exported/imported artifact keys.
fn check_parallel_conflicts(
    previous: &AccessLog,
    current: &AccessLog,
) -> Result<(), ValidationError> {
    for a in &previous.buffers {
        for b in &current.buffers {
            if (a.is_write || b.is_write)
                && a.buffer == b.buffer
                && a.start < a.end
                && b.start < b.end
                && ranges_overlap(a.start, a.end, b.start, b.end)
            {
                return Err(ValidationError::ParallelConflict {
                    buffer: a.buffer,
                    detail: "overlapping access across iterations".into(),
                });
            }
        }
    }
    for a in &previous.artifacts {
        for b in &current.artifacts {
            if (a.is_write || b.is_write)
                && a.production_id == b.production_id
                && a.name == b.name
                && (a.is_dynamic || b.is_dynamic || a.member == b.member)
            {
                return Err(ValidationError::ParallelConflict {
                    buffer: 0,
                    detail: format!(
                        "conflicting parallel artifact access on ({:?}, {:?}, {:?})",
                        a.production_id, a.name, a.member
                    ),
                });
            }
        }
    }
    Ok(())
}

pub fn select_backend_artifact<'a>(
    artifacts: &'a BTreeMap<String, crate::BackendArtifactRef>,
    backend: &str,
) -> Option<&'a crate::BackendArtifactRef> {
    artifacts.get(backend).or_else(|| {
        if backend == "ptx" {
            artifacts
                .iter()
                .find(|(k, _)| k.starts_with("ptx"))
                .map(|(_, v)| v)
        } else if backend.starts_with("ptx") {
            artifacts.get("ptx")
        } else {
            None
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{BackendArtifactRef, PortBinding, TileExpr};

    fn make_simple_call(in_buf: u32, out_buf: u32, len: u64) -> ExecNode {
        let mut artifacts = BTreeMap::new();
        artifacts.insert(
            "x86_64".to_owned(),
            BackendArtifactRef {
                sha256: "0".repeat(64),
                symbol: "op_entry".to_owned(),
                ptx_launch: None,
            },
        );
        ExecNode::Call {
            op_id: "test_op".to_owned(),
            artifacts,
            shape_key: vec![],
            scalar_params: vec![],
            inputs: vec![BufferSlice {
                buffer: in_buf,
                byte_offset: TileExpr::Const(0),
                byte_len: TileExpr::Const(len),
                family_index: None,
            }],
            outputs: vec![BufferSlice {
                buffer: out_buf,
                byte_offset: TileExpr::Const(0),
                byte_len: TileExpr::Const(len),
                family_index: None,
            }],
            scratch_bytes: TileExpr::Const(0),
            coin_bytes: TileExpr::Const(0),
            in_place: vec![],
        }
    }

    #[test]
    fn rejects_static_and_loopvar_family_oob() {
        let graph_static_oob = ExecGraph {
            format_version: 1,
            abi_version: 1,
            name: "oob_static".to_owned(),
            buffers: vec![
                BufferDesc {
                    id: 0,
                    element_bytes: 8,
                    align: 8,
                    family_count: Some(4),
                },
                BufferDesc {
                    id: 1,
                    element_bytes: 8,
                    align: 8,
                    family_count: None,
                },
            ],
            inputs: vec![PortBinding {
                name: "in".to_owned(),
                buffer: 0,
            }],
            outputs: vec![PortBinding {
                name: "out".to_owned(),
                buffer: 1,
            }],
            artifacts: vec![],
            root: ExecNode::Copy {
                src: BufferSlice {
                    buffer: 0,
                    byte_offset: TileExpr::Const(0),
                    byte_len: TileExpr::Const(8),
                    family_index: Some(IndexExpr::Static(4)),
                },
                dst: BufferSlice {
                    buffer: 1,
                    byte_offset: TileExpr::Const(0),
                    byte_len: TileExpr::Const(8),
                    family_index: None,
                },
            },
        };
        let opts = ValidationOptions {
            backend: "x86_64",
            audit_record: None,
            allow_unaudited: true,
            planned_tiles: BTreeMap::new(),
        };
        assert!(matches!(
            validate_graph(&graph_static_oob, &opts),
            Err(ValidationError::FamilyIndex { .. })
        ));

        let graph_loop_oob = ExecGraph {
            format_version: 1,
            abi_version: 1,
            name: "oob_loop".to_owned(),
            buffers: vec![
                BufferDesc {
                    id: 0,
                    element_bytes: 8,
                    align: 8,
                    family_count: Some(4),
                },
                BufferDesc {
                    id: 1,
                    element_bytes: 8,
                    align: 8,
                    family_count: Some(4),
                },
            ],
            inputs: vec![PortBinding {
                name: "in".to_owned(),
                buffer: 0,
            }],
            outputs: vec![PortBinding {
                name: "out".to_owned(),
                buffer: 1,
            }],
            artifacts: vec![],
            root: ExecNode::Parallel {
                count: 5,
                loop_var: 0,
                body: Box::new(ExecNode::Copy {
                    src: BufferSlice {
                        buffer: 0,
                        byte_offset: TileExpr::Const(0),
                        byte_len: TileExpr::Const(8),
                        family_index: Some(IndexExpr::LoopVar {
                            loop_var: 0,
                            scale: 1,
                            offset: 0,
                        }),
                    },
                    dst: BufferSlice {
                        buffer: 1,
                        byte_offset: TileExpr::Const(0),
                        byte_len: TileExpr::Const(8),
                        family_index: Some(IndexExpr::LoopVar {
                            loop_var: 0,
                            scale: 1,
                            offset: 0,
                        }),
                    },
                }),
            },
        };
        assert!(matches!(
            validate_graph(&graph_loop_oob, &opts),
            Err(ValidationError::FamilyIndex { .. })
        ));
    }

    #[test]
    fn rejects_dynamic_write_destination() {
        let graph = ExecGraph {
            format_version: 1,
            abi_version: 1,
            name: "dyn_dst".to_owned(),
            buffers: vec![
                BufferDesc {
                    id: 0,
                    element_bytes: 8,
                    align: 8,
                    family_count: None,
                },
                BufferDesc {
                    id: 1,
                    element_bytes: 8,
                    align: 8,
                    family_count: None,
                },
                BufferDesc {
                    id: 2,
                    element_bytes: 8,
                    align: 8,
                    family_count: Some(4),
                },
            ],
            inputs: vec![
                PortBinding {
                    name: "src".to_owned(),
                    buffer: 0,
                },
                PortBinding {
                    name: "idx".to_owned(),
                    buffer: 1,
                },
            ],
            outputs: vec![PortBinding {
                name: "dst".to_owned(),
                buffer: 2,
            }],
            artifacts: vec![],
            root: ExecNode::Copy {
                src: BufferSlice {
                    buffer: 0,
                    byte_offset: TileExpr::Const(0),
                    byte_len: TileExpr::Const(8),
                    family_index: None,
                },
                dst: BufferSlice {
                    buffer: 2,
                    byte_offset: TileExpr::Const(0),
                    byte_len: TileExpr::Const(8),
                    family_index: Some(IndexExpr::Dynamic { index_buffer: 1 }),
                },
            },
        };
        let opts = ValidationOptions {
            backend: "x86_64",
            audit_record: None,
            allow_unaudited: true,
            planned_tiles: BTreeMap::new(),
        };
        assert!(matches!(
            validate_graph(&graph, &opts),
            Err(ValidationError::FamilyIndex { .. })
        ));
    }

    #[test]
    fn rejects_empty_input_inside_another_input() {
        check_input_overlap(8, 0);
    }

    #[test]
    fn rejects_overlapping_inputs_in_call() {
        check_input_overlap(0, 16);
    }

    fn check_input_overlap(offset: u64, len: u64) {
        let mut graph = ExecGraph {
            format_version: 1,
            abi_version: 1,
            name: "overlap".to_owned(),
            buffers: vec![BufferDesc {
                id: 0,
                element_bytes: 16,
                align: 8,
                family_count: None,
            }],
            inputs: vec![PortBinding {
                name: "x".to_owned(),
                buffer: 0,
            }],
            outputs: vec![PortBinding {
                name: "y".to_owned(),
                buffer: 0,
            }],
            artifacts: vec![],
            root: make_simple_call(0, 0, 16),
        };
        if let ExecNode::Call {
            inputs, outputs, ..
        } = &mut graph.root
        {
            inputs.push(inputs[0].clone());
            inputs[1].byte_offset = TileExpr::Const(offset);
            inputs[1].byte_len = TileExpr::Const(len);
            outputs.clear();
        }
        let opts = ValidationOptions {
            backend: "x86_64",
            audit_record: None,
            allow_unaudited: true,
            planned_tiles: BTreeMap::new(),
        };
        assert!(matches!(
            validate_graph(&graph, &opts),
            Err(ValidationError::CallError { detail, .. }) if detail.contains("inputs 0 and 1 overlap")
        ));
    }

    #[test]
    fn rejects_overlapping_in_out_without_in_place() {
        let graph = ExecGraph {
            format_version: 1,
            abi_version: 1,
            name: "overlap".to_owned(),
            buffers: vec![BufferDesc {
                id: 0,
                element_bytes: 16,
                align: 8,
                family_count: None,
            }],
            inputs: vec![PortBinding {
                name: "x".to_owned(),
                buffer: 0,
            }],
            outputs: vec![PortBinding {
                name: "y".to_owned(),
                buffer: 0,
            }],
            artifacts: vec![],
            root: make_simple_call(0, 0, 16),
        };
        let opts = ValidationOptions {
            backend: "x86_64",
            audit_record: None,
            allow_unaudited: true,
            planned_tiles: BTreeMap::new(),
        };
        assert!(matches!(
            validate_graph(&graph, &opts),
            Err(ValidationError::CallError { .. })
        ));
    }

    #[test]
    fn rejects_parallel_duplicate_artifact_export() {
        let graph = ExecGraph {
            format_version: 1,
            abi_version: 1,
            name: "dup_export".to_owned(),
            buffers: vec![BufferDesc {
                id: 0,
                element_bytes: 8,
                align: 8,
                family_count: None,
            }],
            inputs: vec![PortBinding {
                name: "x".to_owned(),
                buffer: 0,
            }],
            outputs: vec![],
            artifacts: vec![crate::ArtifactDesc {
                id: 0,
                production_id: String::new(),
                name: "shared".to_owned(),
                availability: crate::ArtifactAvailability::Transferred,
                buffer: 0,
            }],
            root: ExecNode::Parallel {
                count: 2,
                loop_var: 0,
                body: Box::new(ExecNode::ExportArtifact {
                    artifact_id: 0,
                    member: None,
                    src: BufferSlice {
                        buffer: 0,
                        byte_offset: TileExpr::Const(0),
                        byte_len: TileExpr::Const(8),
                        family_index: None,
                    },
                }),
            },
        };
        let opts = ValidationOptions {
            backend: "x86_64",
            audit_record: None,
            allow_unaudited: true,
            planned_tiles: BTreeMap::new(),
        };
        assert!(matches!(
            validate_graph(&graph, &opts),
            Err(ValidationError::ParallelConflict { .. })
        ));
    }

    #[test]
    fn rejects_invalid_body_in_zero_count_loop() {
        let graph = ExecGraph {
            format_version: 1,
            abi_version: 1,
            name: "zero_loop_bad_body".to_owned(),
            buffers: vec![BufferDesc {
                id: 0,
                element_bytes: 8,
                align: 8,
                family_count: None,
            }],
            inputs: vec![PortBinding {
                name: "x".to_owned(),
                buffer: 0,
            }],
            outputs: vec![PortBinding {
                name: "y".to_owned(),
                buffer: 0,
            }],
            artifacts: vec![],
            root: ExecNode::Loop {
                count: 0,
                loop_var: 0,
                carried: vec![],
                body: Box::new(ExecNode::Copy {
                    src: BufferSlice {
                        buffer: 99,
                        byte_offset: TileExpr::Const(0),
                        byte_len: TileExpr::Const(8),
                        family_index: None,
                    },
                    dst: BufferSlice {
                        buffer: 0,
                        byte_offset: TileExpr::Const(0),
                        byte_len: TileExpr::Const(8),
                        family_index: None,
                    },
                }),
            },
        };
        let opts = ValidationOptions {
            backend: "x86_64",
            audit_record: None,
            allow_unaudited: true,
            planned_tiles: BTreeMap::new(),
        };
        assert!(matches!(
            validate_graph(&graph, &opts),
            Err(ValidationError::UnknownBuffer(99))
        ));
    }
}

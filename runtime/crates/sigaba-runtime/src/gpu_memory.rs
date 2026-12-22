use crate::{Result, execution_plan::*};
use sigaba_exec_graph::{BufferDesc, ExecGraph, ExecNode::*};
use std::collections::BTreeMap;
#[derive(Clone, Debug)]
pub struct Span {
    pub begin: usize,
    pub end: usize,
    pub bytes: u64,
    pub align: u64,
    pub id: PhysicalValueId,
}
pub fn stride(b: &BufferDesc) -> Result<u64> {
    Ok(b.element_bytes
        .checked_add(b.align - 1)
        .ok_or("stride overflow")?
        & !(b.align - 1))
}
pub fn spans(g: &ExecGraph) -> Result<Vec<Span>> {
    let mut spans = BTreeMap::new();
    for b in &g.buffers {
        let id = PhysicalValueId(b.id);
        spans.insert(
            b.id,
            Span {
                begin: usize::MAX,
                end: 0,
                bytes: stride(b)?
                    .checked_mul(b.family_count.unwrap_or(1))
                    .ok_or("size overflow")?,
                align: b.align,
                id,
            },
        );
    }
    fn visit(
        n: &sigaba_exec_graph::ExecNode,
        t: &mut usize,
        m: &mut BTreeMap<u32, Span>,
    ) -> Result<()> {
        let start = *t;
        *t += 1;
        let mut touch = |id: u32| -> Result<()> {
            let s = m.get_mut(&id).ok_or("unknown buffer")?;
            s.begin = s.begin.min(start);
            s.end = start + 1;
            Ok(())
        };
        // A GPU-produced dynamic index stays live until the host reads it.
        let index = |expr| match expr {
            Some(sigaba_exec_graph::IndexExpr::Dynamic { index_buffer }) => Some(index_buffer),
            _ => None,
        };
        match n {
            Seq { nodes } => {
                for child in nodes {
                    visit(child, t, m)?
                }
            }
            Loop { body, .. }
            | Until { body, .. }
            | TileParallel { body, .. }
            | Parallel { body, .. } => {
                if let Until { flag_buffer, .. } = n {
                    touch(*flag_buffer)?
                }
                visit(body, t, m)?;
                // Any value touched during replay must survive the entire region, including read-ahead.
                for s in m.values_mut() {
                    if s.end > start {
                        s.begin = s.begin.min(start);
                        s.end = *t;
                    }
                }
            }
            Call {
                inputs, outputs, ..
            }
            | OracleCall {
                inputs, outputs, ..
            } => {
                for v in inputs.iter().chain(outputs) {
                    touch(v.buffer)?
                }
            }
            Copy { src, dst } => {
                if let Some(id) = index(src.family_index) {
                    touch(id)?;
                }
                touch(src.buffer)?;
                touch(dst.buffer)?
            }
            Select {
                selector_buf,
                candidates,
                dst,
            } => {
                touch(*selector_buf)?;
                touch(dst.buffer)?;
                for v in candidates {
                    if let Some(id) = index(v.family_index) {
                        touch(id)?;
                    }
                    touch(v.buffer)?
                }
            }
            ImportArtifact { dst, member, .. } => {
                if let Some(id) = index(*member) {
                    touch(id)?;
                }
                touch(dst.buffer)?;
            }
            ExportArtifact { src, .. } => touch(src.buffer)?,
        }
        Ok(())
    }
    for p in &g.inputs {
        let s = spans.get_mut(&p.buffer).ok_or("unknown input buffer")?;
        s.begin = 0;
        s.end = 1
    }
    let mut time = 1;
    visit(&g.root, &mut time, &mut spans)?;
    for p in &g.outputs {
        spans.get_mut(&p.buffer).ok_or("unknown output buffer")?.end = time + 1
    }
    Ok(spans
        .into_values()
        .filter(|s| s.begin != usize::MAX)
        .collect())
}
#[derive(Clone, Debug, Default)]
pub struct Arena {
    pub device: u64,
    pub pinned: u64,
    pub slots: BTreeMap<PhysicalValueId, StorageRef>,
    pub barriers: Vec<(usize, usize)>,
}
pub fn allocate(mut spans: Vec<Span>, budget: u64, host: u64) -> Result<Arena> {
    spans.sort_by_key(|s| s.begin);
    let mut slots: Vec<(usize, u64, StorageRef)> = vec![];
    let mut out = Arena::default();
    for s in spans {
        // The aligned arena base is never strictly inside another view.
        if s.bytes == 0 {
            out.slots.insert(s.id, StorageRef::Device(0));
            continue;
        }
        if let Some((last, _, loc)) = slots
            .iter_mut()
            .filter(|(end, capacity, loc)| {
                *end <= s.begin
                    && *capacity >= s.bytes
                    && match loc {
                        StorageRef::Device(x) | StorageRef::Pinned(x) => x % s.align == 0,
                    }
            })
            .min_by_key(|x| x.1)
        {
            out.barriers.push((*last, s.begin));
            *last = s.end;
            out.slots.insert(s.id, *loc);
            continue;
        }
        let reserve = |used: &mut u64, limit: u64| {
            let off = used.checked_add(s.align - 1)? & !(s.align - 1);
            let end = off.checked_add(s.bytes)?;
            if end > limit {
                return None;
            }
            *used = end;
            Some(off)
        };
        let loc = reserve(&mut out.device, budget)
            .map(StorageRef::Device)
            .or_else(|| reserve(&mut out.pinned, host).map(StorageRef::Pinned))
            .ok_or("memory budget exceeded")?;
        slots.push((s.end, s.bytes, loc));
        out.slots.insert(s.id, loc);
    }
    if out.device == 0
        && out
            .slots
            .values()
            .any(|s| matches!(s, StorageRef::Device(_)))
    {
        if budget == 0 {
            return Err("memory budget exceeded".into());
        }
        out.device = 1;
    }
    Ok(out)
}
#[test]
fn reuse_and_spill() {
    let s = |id, begin, end| Span {
        id: PhysicalValueId(id),
        begin,
        end,
        bytes: 64,
        align: 8,
    };
    let spans = vec![s(0, 0, 2), s(1, 1, 3), s(2, 2, 4)];
    assert!(allocate(spans.clone(), 64, 63).is_err());
    let a = allocate(spans, 64, 64).unwrap();
    assert_eq!((a.device, a.pinned, a.barriers.len()), (64, 64, 1))
}

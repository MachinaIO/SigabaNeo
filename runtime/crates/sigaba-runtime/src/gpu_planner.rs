use crate::{Result, tile_schedule::*};
use sigaba_exec_graph::{ExecNode, ExecNode::*};
use std::collections::BTreeMap;
pub type Tiles = BTreeMap<u32, Vec<(u64, u64)>>;
pub fn search<T>(
    mut w: u64,
    mut c: u64,
    mut probe: impl FnMut(u64, u64) -> Result<(f64, T)>,
) -> Result<T> {
    let mut first = None;
    let mut prev = None;
    let mut err = None;
    loop {
        match probe(w, c) {
            Ok((secs, value)) => {
                first.get_or_insert(value);
                if prev.is_some_and(|p: f64| {
                    if p == 0. {
                        secs == 0.
                    } else {
                        (secs - p).abs() < 0.25 * p
                    }
                }) {
                    break;
                }
                prev = Some(secs)
            }
            Err(e) => err = Some(e),
        }
        if w > 1 {
            w = w.div_ceil(2)
        } else if c > 1 {
            c = c.div_ceil(2)
        } else {
            break;
        }
    }
    first.ok_or_else(|| err.unwrap_or_else(|| "no feasible candidate".into()))
}
pub fn visit(n: &ExecNode, f: &mut impl FnMut(&ExecNode) -> Result<()>) -> Result<()> {
    f(n)?;
    match n {
        Seq { nodes } => {
            for v in nodes {
                visit(v, f)?
            }
        }
        Loop { body, .. }
        | Until { body, .. }
        | Parallel { body, .. }
        | TileParallel { body, .. } => visit(body, f)?,
        _ => {}
    }
    Ok(())
}
pub fn bounds(n: &ExecNode) -> Result<(u64, u64)> {
    let (mut w, mut c) = (1, 1);
    visit(n, &mut |n| {
        match n {
            Parallel { count, .. } => w = w.max(*count),
            TileParallel {
                max_tile, total, ..
            } => c = c.max((*max_tile).min(*total)),
            _ => {}
        }
        Ok(())
    })?;
    Ok((w, c))
}
pub(crate) fn fleet_schedule(total: u64, width: u64, devices: usize) -> Result<TileSchedule> {
    let bound = |i: usize| (total as u128 * i as u128 / devices as u128) as usize;
    let intervals = (0..devices)
        .map(|device| TileInterval {
            device,
            start: bound(device),
            end: bound(device + 1),
        })
        .filter(|i| i.start < i.end)
        .collect();
    Ok(TileSchedule::new(
        total as usize,
        vec![width as usize; devices],
        intervals,
    )?)
}
pub fn tiles(n: &ExecNode, c: u64, devices: usize) -> Result<Tiles> {
    let mut out = Tiles::new();
    if devices == 0 || c == 0 {
        return Err("invalid fleet or width".into());
    }
    visit(n, &mut |n| {
        if let TileParallel {
            total,
            axis_var,
            max_tile,
            min_tile,
            ..
        } = n
        {
            let schedule = fleet_schedule(*total, c.min(*max_tile), devices)?;
            let mut jobs = vec![];
            for run in schedule.runs() {
                if (run.width as u64) < *min_tile {
                    return Err("short tile tail".into());
                }
                for j in 0..run.count {
                    let job = run.job(j).unwrap();
                    jobs.push((job.start as u64, run.width as u64))
                }
            }
            jobs.sort_unstable();
            if out
                .insert(*axis_var, jobs.clone())
                .is_some_and(|old| old != jobs)
            {
                return Err("ambiguous tile axis".into());
            }
        }
        Ok(())
    })?;
    Ok(out)
}
pub fn interpolate(base: f64, roots: &[(u64, f64)]) -> f64 {
    (base
        + roots
            .iter()
            .map(|(count, two)| count.saturating_sub(1) as f64 * (two - base))
            .sum::<f64>())
    .max(base)
}
#[test]
fn selection() {
    let mut path = vec![];
    let best = search(5, 3, |w, c| {
        path.push((w, c));
        if w > 1 {
            return Err("capacity".into());
        }
        Ok((
            match c {
                3 => 4.,
                2 => 3.,
                _ => 2.9,
            },
            c,
        ))
    })
    .unwrap();
    assert_eq!(best, 3);
    assert_eq!(path, [(5, 3), (3, 3), (2, 3), (1, 3), (1, 2), (1, 1)]);
    assert_eq!(interpolate(10., &[(4, 12.), (3, 9.)]), 14.);
    assert_eq!(interpolate(10., &[(4, 9.)]), 10.);
    let mut calls = 0;
    search(8, 1, |_, _| {
        calls += 1;
        Ok((1., ()))
    })
    .unwrap();
    assert_eq!(calls, 2);
}
#[test]
fn independent_tails() {
    let make = |min_tile| TileParallel {
        total: 13,
        axis_var: 7,
        min_tile,
        max_tile: 4,
        body: Box::new(Seq { nodes: vec![] }),
    };
    assert_eq!(
        tiles(&make(1), 4, 2).unwrap()[&7],
        [(0, 4), (4, 2), (6, 4), (10, 3)]
    );
    assert!(tiles(&make(3), 4, 2).is_err());
}

use serde_json::json;
use sigaba_exec_graph::{ExecGraph, audit::KernelManifest};
use sigaba_runtime::{
    Result, artifact_store::*, cpu_runner::Runner, gpu_executor::identity, gpu_planner::tiles,
};
use std::sync::atomic::{AtomicUsize, Ordering};
static CALLS: AtomicUsize = AtomicUsize::new(0);
fn echo(_: u32, _: &str, v: &[Vec<u8>]) -> Result<Vec<Vec<u8>>> {
    CALLS.fetch_add(1, Ordering::Relaxed);
    Ok(v.to_vec())
}
#[test]
fn probe_restores_limits_and_discards_exports() -> Result<()> {
    let view = json!({"buffer":0,"byte_offset":{"Const":0},"byte_len":{"Const":1}});
    let g: ExecGraph = serde_json::from_value(
        json!({"format_version":1,"abi_version":1,"name":"probe","inputs":[],"outputs":[{"name":"value","buffer":0}],"buffers":[{"id":0,"element_bytes":1,"align":8}],"artifacts":[{"id":0,"production_id":"source","name":"input","availability":"Cached","buffer":0},{"id":1,"name":"output","availability":"Transferred","buffer":0}],"root":{"Seq":{"nodes":[{"ImportArtifact":{"artifact_id":0,"dst":view}},{"Loop":{"loop_var":1,"count":7,"body":{"OracleCall":{"channel":2,"impl_id":"echo","inputs":[view],"outputs":[view]}}}},{"ExportArtifact":{"artifact_id":1,"src":view}}]}}}),
    )?;
    let dir = tempfile::tempdir()?;
    let m = dir.path().join("manifest");
    std::fs::write(&m, b"{}")?;
    let manifest = KernelManifest::load(&m)?;
    let (id, _) = identity(
        g.canonical_digest()?,
        manifest.manifest_digest.clone(),
        None,
        false,
        true,
    )?;
    let mut r = unsafe { Runner::new(&g, &manifest, None, id, 1, 1, 4096, 0)? };
    r.store.input = dir.path().into();
    r.store.output = dir.path().into();
    let input = Key("source".into(), "input".into(), None);
    r.store.stage(input.clone(), vec![42]);
    r.store.publish()?;
    let output = Key("".into(), "output".into(), None);
    assert!(r.estimate().is_err());
    r.oracle = Some(echo);
    assert!(r.estimate()?.0 >= 0.);
    assert!(estimate_io(&g, &tiles(&g.root, 1, 1)?)? > 0.);
    assert!(r.store.read(&output).is_err());
    CALLS.store(0, Ordering::Relaxed);
    assert_eq!(r.run(None)?, 0);
    assert_eq!(CALLS.load(Ordering::Relaxed), 7);
    assert!(r.store.size(&output).is_err());
    r.store.publish()?;
    assert_eq!(r.store.read(&output)?, [42]);
    Ok(())
}

#[test]
fn dynamic_gather_and_select_oob_faults() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let m = dir.path().join("manifest");
    std::fs::write(&m, b"{}")?;
    let manifest = KernelManifest::load(&m)?;
    // Gather from family buffer 0 (2 x 8B) using dynamic index in buffer 1 (8B) into buffer 2 (8B).
    let gather_graph: ExecGraph = serde_json::from_value(json!({
        "format_version": 1,
        "abi_version": 1,
        "name": "dynamic_gather",
        "buffers": [
            {"id": 0, "element_bytes": 8, "align": 8, "family_count": 2},
            {"id": 1, "element_bytes": 8, "align": 8},
            {"id": 2, "element_bytes": 8, "align": 8}
        ],
        "inputs": [{"name": "fam", "buffer": 0}, {"name": "idx", "buffer": 1}],
        "outputs": [{"name": "out", "buffer": 2}],
        "root": {
            "Copy": {
                "src": {
                    "buffer": 0,
                    "byte_offset": {"Const": 0},
                    "byte_len": {"Const": 8},
                    "family_index": {"Dynamic": {"index_buffer": 1}}
                },
                "dst": {
                    "buffer": 2,
                    "byte_offset": {"Const": 0},
                    "byte_len": {"Const": 8}
                }
            }
        }
    }))?;
    let (id, _) = identity(
        gather_graph.canonical_digest()?,
        manifest.manifest_digest.clone(),
        None,
        false,
        true,
    )?;
    let mut r = unsafe { Runner::new(&gather_graph, &manifest, None, id, 1, 1, 4096, 0)? };
    let mut fam = [0u8; 16];
    fam[..8].copy_from_slice(&11u64.to_le_bytes());
    fam[8..].copy_from_slice(&22u64.to_le_bytes());
    r.input(0, &fam)?;
    r.input(1, &1u64.to_le_bytes())?;
    assert_eq!(r.run(None)?, 0);
    assert_eq!(r.output(2), 22u64.to_le_bytes());
    // Out-of-bounds dynamic index writes fault status 2.
    r.input(1, &2u64.to_le_bytes())?;
    assert_eq!(r.run(None)?, 2);

    // Select between two buffers using selector_buf 2 (8B) into buffer 3 (8B).
    let select_graph: ExecGraph = serde_json::from_value(json!({
        "format_version": 1,
        "abi_version": 1,
        "name": "select_test",
        "buffers": [
            {"id": 0, "element_bytes": 8, "align": 8},
            {"id": 1, "element_bytes": 8, "align": 8},
            {"id": 2, "element_bytes": 8, "align": 8},
            {"id": 3, "element_bytes": 8, "align": 8}
        ],
        "inputs": [{"name": "a", "buffer": 0}, {"name": "b", "buffer": 1}, {"name": "sel", "buffer": 2}],
        "outputs": [{"name": "out", "buffer": 3}],
        "root": {
            "Select": {
                "selector_buf": 2,
                "candidates": [
                    {"buffer": 0, "byte_offset": {"Const": 0}, "byte_len": {"Const": 8}},
                    {"buffer": 1, "byte_offset": {"Const": 0}, "byte_len": {"Const": 8}}
                ],
                "dst": {"buffer": 3, "byte_offset": {"Const": 0}, "byte_len": {"Const": 8}}
            }
        }
    }))?;
    let (sid, _) = identity(
        select_graph.canonical_digest()?,
        manifest.manifest_digest.clone(),
        None,
        false,
        true,
    )?;
    let mut sr = unsafe { Runner::new(&select_graph, &manifest, None, sid, 1, 1, 4096, 0)? };
    sr.input(0, &100u64.to_le_bytes())?;
    sr.input(1, &200u64.to_le_bytes())?;
    sr.input(2, &1u64.to_le_bytes())?;
    assert_eq!(sr.run(None)?, 0);
    assert_eq!(sr.output(3), 200u64.to_le_bytes());
    sr.input(2, &5u64.to_le_bytes())?;
    assert_eq!(sr.run(None)?, 2);
    Ok(())
}

#[test]
fn zero_count_loop_and_parallel_estimate_without_panic() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let m = dir.path().join("manifest");
    std::fs::write(&m, b"{}")?;
    let manifest = KernelManifest::load(&m)?;
    let slice = json!({"buffer": 0, "byte_offset": {"Const": 0}, "byte_len": {"Const": 8}});
    for root in [
        json!({"Loop": {"count": 0, "loop_var": 0, "carried": [0], "body": {"Copy": {"src": slice, "dst": slice}}}}),
        json!({"Parallel": {"count": 0, "loop_var": 0, "body": {"Copy": {"src": slice, "dst": slice}}}}),
    ] {
        let g: ExecGraph = serde_json::from_value(json!({
            "format_version": 1,
            "abi_version": 1,
            "name": "zero_count",
            "buffers": [{"id": 0, "element_bytes": 8, "align": 8}],
            "inputs": [{"name": "x", "buffer": 0}],
            "outputs": [{"name": "y", "buffer": 0}],
            "root": root
        }))?;
        let (id, _) = identity(
            g.canonical_digest()?,
            manifest.manifest_digest.clone(),
            None,
            false,
            true,
        )?;
        let (w, c) = sigaba_runtime::gpu_planner::bounds(&g.root)?;
        let (secs, _) = sigaba_runtime::gpu_planner::search(w, c, |w, c| {
            let mut r = unsafe { Runner::new(&g, &manifest, None, id.clone(), w, c, 4096, 0)? };
            let (secs, retries) = r.estimate()?;
            Ok((secs, (secs, retries)))
        })?;
        assert!(secs >= 0.0);
        let mut r = unsafe { Runner::new(&g, &manifest, None, id, w, c, 4096, 0)? };
        r.input(0, &7u64.to_le_bytes())?;
        assert_eq!(r.run(None)?, 0);
        assert_eq!(r.output(0), 7u64.to_le_bytes());
    }
    Ok(())
}

#[test]
fn estimate_samples_tile_widths_and_parallel_waves() -> Result<()> {
    static VISITS: AtomicUsize = AtomicUsize::new(0);
    fn count(_: u32, _: &str, _: &[Vec<u8>]) -> Result<Vec<Vec<u8>>> {
        VISITS.fetch_add(1, Ordering::Relaxed);
        Ok(vec![])
    }
    let body = json!({"OracleCall":{"channel":0,"impl_id":"count","inputs":[],"outputs":[]}});
    for root in [
        json!({"TileParallel":{"axis_var":0,"min_tile":1,"max_tile":4,"total":4001,"body":body}}),
        json!({"Parallel":{"loop_var":0,"count":1000,"body":body}}),
    ] {
        VISITS.store(0, Ordering::Relaxed);
        let g: ExecGraph = serde_json::from_value(json!({
            "format_version":1,"abi_version":1,"name":"probe_classes","buffers":[],"inputs":[],"outputs":[],"root":root
        }))?;
        let dir = tempfile::tempdir()?;
        let m = dir.path().join("manifest");
        std::fs::write(&m, b"{}")?;
        let manifest = KernelManifest::load(&m)?;
        let (id, _) = identity(
            g.canonical_digest()?,
            manifest.manifest_digest.clone(),
            None,
            false,
            true,
        )?;
        let mut r = unsafe { Runner::new(&g, &manifest, None, id, 2, 4, 4096, 0)? };
        r.oracle = Some(count);
        assert!(r.estimate()?.0 > 0.);
        assert_eq!(VISITS.load(Ordering::Relaxed), 8);
    }
    Ok(())
}

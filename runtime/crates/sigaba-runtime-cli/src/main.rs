use serde_json::json;
use sha2::{Digest, Sha256};
use sigaba_exec_graph::{ExecGraph, audit::*, hex_lower};
use sigaba_runtime::{
    Result, artifact_store::*, cpu_runner::Runner, execution_plan::*, gpu_executor::identity,
    gpu_planner::*, profiler_html,
};
use std::{collections::BTreeMap, fs, path::PathBuf, time::Instant};
fn main() {
    let code = match command() {
        Ok(x) => x,
        Err(e) => {
            println!("{}", json!({"ok":false,"error":e.to_string()}));
            2
        }
    };
    std::process::exit(code)
}
fn command() -> Result<i32> {
    let mut args = std::env::args().skip(1);
    let cmd = args.next().ok_or("missing command")?;
    if !matches!(cmd.as_str(), "plan" | "bench" | "run") {
        return Err("unknown command".into());
    }
    let mut flags = BTreeMap::new();
    while let Some(k) = args.next() {
        let v = match k.as_str() {
            "--json" | "--allow-unaudited" | "--profile-nodes" => String::new(),
            "--graph" | "--kernels" | "--audit-record" | "--out" | "--inputs" | "--outputs"
            | "--plan" | "--coins-file" | "--backend" => args.next().ok_or("missing value")?,
            _ => return Err(format!("unknown argument {k}").into()),
        };
        if flags.insert(k, v).is_some() {
            return Err("duplicate argument".into());
        }
    }
    let get = |k: &str| flags.get(k).ok_or_else(|| format!("missing {k}"));
    let g: ExecGraph = serde_json::from_slice(&fs::read(get("--graph")?)?)?;
    let manifest = KernelManifest::load(get("--kernels")?.as_ref())?;
    let audit = flags
        .get("--audit-record")
        .map(|p| AuditRecord::load_and_verify(p.as_ref()))
        .transpose()?;
    let audited = audit.is_some();
    if audited == flags.contains_key("--allow-unaudited") {
        return Err("choose --audit-record or --allow-unaudited".into());
    }
    let gpu = match flags.get("--backend").map(String::as_str) {
        Some("cpu") => false,
        Some("gpu") => true,
        None => cmd != "run" || flags.contains_key("--plan"),
        _ => return Err("unknown backend".into()),
    };
    let (id, available) = identity(
        g.canonical_digest()?,
        manifest.manifest_digest.clone(),
        audit.as_ref().map(|a| a.audit_digest.clone()),
        gpu,
        std::env::var("SIGABA_GPU_CONTROL").as_deref() == Ok("host"),
    )?;
    let env = |k, default| -> Result<u64> {
        Ok(std::env::var(k)
            .ok()
            .map(|v| v.parse())
            .transpose()?
            .unwrap_or(default))
    };
    let budget = env("SIGABA_GPU_MEMORY_BYTES", available)?.min(available);
    let host = env("SIGABA_GPU_HOST_BACKING", 0)?;
    let make = |w, c| unsafe {
        Runner::new(
            &g,
            &manifest,
            audit.as_ref(),
            id.clone(),
            w,
            c,
            budget,
            host,
        )
    };
    let (w, c) = bounds(&g.root)?;
    if cmd == "run" {
        let inputs = PathBuf::from(get("--inputs")?);
        let outputs = PathBuf::from(get("--outputs")?);
        let mut runner = if let Some(path) = flags.get("--plan") {
            let p = FrozenGpuPlan::load(path, &id)?;
            if p.selected_w > w || p.selected_c > c {
                return Err("invalid widths".into());
            }
            let r = make(p.selected_w, p.selected_c)?;
            let mut expected = r.plan().clone();
            expected.predicted_seconds = p.predicted_seconds;
            if p != expected {
                return Err("plan layout mismatch".into());
            }
            r
        } else {
            make(w, c)?
        };
        runner.store.input = inputs.clone();
        runner.store.output = outputs.clone();
        for port in &g.inputs {
            runner.input(port.buffer, &fs::read(inputs.join(component(&port.name)?))?)?
        }
        let coins = flags.get("--coins-file").map(fs::read).transpose()?;
        let start = Instant::now();
        let status = runner.run(coins.as_deref())?;
        let elapsed = start.elapsed().as_secs_f64();
        let mut digests = BTreeMap::new();
        if status == 0 {
            fs::create_dir_all(&outputs)?;
            for p in &g.outputs {
                let data = runner.output(p.buffer);
                digests.insert(&p.name, hex_lower(&Sha256::digest(&data)));
                let temp = tempfile::NamedTempFile::new_in(&outputs)?;
                fs::write(temp.path(), data)?;
                temp.persist(outputs.join(component(&p.name)?))?;
            }
            runner.store.publish()?;
        }
        println!(
            "{}",
            json!({"ok":status==0,"status":status,"audited":audited,"elapsedSeconds":elapsed,"outputDigests":digests})
        );
        return Ok(status as i32);
    }
    let (plan, profile, nodes, retries) = search(w, c, |w, c| {
        let mut r = make(w, c)?;
        let (secs, retries) = r.estimate()?;
        let mut plan = r.plan().clone();
        plan.predicted_seconds = secs;
        Ok((secs, (plan, r.profile, r.nodes, retries)))
    })?;
    let io = estimate_io(&g, &plan.tiles)?;
    if let Some(path) = flags.get("--out") {
        plan.save(path)?
    }
    let path = if flags.contains_key("--profile-nodes") || cmd == "bench" {
        let p = match flags.get("--out") {
            Some(out) => format!("{out}.html"),
            None => std::env::temp_dir()
                .join(format!("sigaba-profile-{}.html", std::process::id()))
                .to_string_lossy()
                .into_owned(),
        };
        fs::write(&p, profiler_html::render(&nodes))?;
        Some(p)
    } else {
        None
    };
    println!(
        "{}",
        json!({"ok":true,"audited":audited,"selectedW":plan.selected_w,"selectedC":plan.selected_c,"peakDeviceBytes":plan.peak_device_bytes,"predictedSeconds":plan.predicted_seconds,"ioPredictedSeconds":io,"perOpBreakdown":profile,"profileHtmlPath":path,"retryExpectations":retries})
    );
    Ok(0)
}

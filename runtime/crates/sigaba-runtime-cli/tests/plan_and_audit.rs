use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{fs, process::Command};

fn hash(b: &[u8]) -> String {
    format!("{:x}", Sha256::digest(b))
}

fn add1_x86_image() -> Vec<u8> {
    // SysV AMD64 ABI v1: rdi=params, rsi=in_views, rdx=out_views, r9=status.
    // Adds 1 to params[0] bytes from in_views[0].ptr into out_views[0].ptr (safe in-place or disjoint).
    let code: [u8; 42] = [
        0x4c, 0x8b, 0x16, // mov r10, [rsi]
        0x4c, 0x8b, 0x1a, // mov r11, [rdx]
        0x48, 0x8b, 0x0f, // mov rcx, [rdi]
        0x31, 0xc0, // xor eax, eax
        0x48, 0x39, 0xc8, // cmp rax, rcx
        0x73, 0x10, // jae .done
        0x41, 0x0f, 0xb6, 0x14, 0x02, // movzx edx, byte ptr [r10+rax]
        0xff, 0xc2, // inc edx
        0x41, 0x88, 0x14, 0x03, // mov byte ptr [r11+rax], dl
        0x48, 0xff, 0xc0, // inc rax
        0xeb, 0xeb, // jmp .loop
        0x41, 0xc7, 0x01, 0x00, 0x00, 0x00, 0x00, // mov dword ptr [r9], 0
        0x31, 0xc0, // xor eax, eax
        0xc3, // ret
    ];
    let mut b = vec![0u8; 8192];
    b[..8].copy_from_slice(b"SGBX8601");
    for (i, v) in [1u32, 0, 4096, code.len() as u32, 8192, 0]
        .into_iter()
        .enumerate()
    {
        b[8 + i * 4..12 + i * 4].copy_from_slice(&v.to_le_bytes());
    }
    b[4096..4096 + code.len()].copy_from_slice(&code);
    b
}

const ADD1_PTX: &str = r#".version 7.0
.target sm_80
.address_size 64
.visible .entry add1(
    .param .u64 p,
    .param .u64 i,
    .param .u64 o,
    .param .u64 s,
    .param .u64 c,
    .param .u64 t
) {
    .reg .u64 %rd<10>;
    .reg .u32 %r<4>;
    .reg .pred %p0;
    ld.param.u64 %rd0, [p];
    ld.param.u64 %rd1, [i];
    ld.param.u64 %rd2, [o];
    ld.param.u64 %rd3, [t];
    ld.global.u64 %rd4, [%rd0];
    ld.global.u64 %rd5, [%rd1];
    ld.global.u64 %rd6, [%rd2];
    mov.u32 %r0, %tid.x;
    cvt.u64.u32 %rd7, %r0;
    setp.ge.u64 %p0, %rd7, %rd4;
    @%p0 bra DONE;
    add.u64 %rd8, %rd5, %rd7;
    add.u64 %rd9, %rd6, %rd7;
    ld.global.u8 %r1, [%rd8];
    add.u32 %r1, %r1, 1;
    st.global.u8 [%rd9], %r1;
DONE:
    st.global.u32 [%rd3], 0;
    ret;
}
"#;

fn sign_audit(mut record: Value) -> Value {
    record.as_object_mut().unwrap().remove("auditDigest");
    let digest = hash(&serde_json::to_vec(&record).unwrap());
    record["auditDigest"] = json!(digest);
    record
}

fn run_tile_and_alias_suite(gpu: bool) {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let backend = if gpu { "ptx" } else { "x86_64" };
    let payload = if gpu {
        ADD1_PTX.as_bytes().to_vec()
    } else {
        add1_x86_image()
    };
    let sha = hash(&payload);
    fs::write(root.join("add1.bin"), &payload).unwrap();
    let write =
        |p: &str, v: &Value| fs::write(root.join(p), serde_json::to_vec(v).unwrap()).unwrap();
    write(
        "kernels.json",
        &json!({"add1": {(backend): {"path": "add1.bin", "symbol": "add1", "sha256": sha}}}),
    );

    let invoke = |cmd: &str, extra: &[&str], env: &[(&str, &str)], expected_code: i32| {
        let mut c = Command::new(env!("CARGO_BIN_EXE_sigaba-runtime"));
        c.current_dir(root)
            .args([
                cmd,
                "--graph",
                "graph.json",
                "--kernels",
                "kernels.json",
                "--audit-record",
                "audit.json",
                "--backend",
                if gpu { "gpu" } else { "cpu" },
                "--json",
            ])
            .args(extra);
        for &(k, v) in env {
            c.env(k, v);
        }
        let out = c.output().unwrap();
        assert_eq!(
            out.status.code(),
            Some(expected_code),
            "stdout={} stderr={}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        serde_json::from_slice::<Value>(&out.stdout).unwrap()
    };

    // 1. TileParallel + tile_range profile (total=10, min_tile=1, max_tile=4 -> tiles [0,4), [4,8), [8,10))
    //    using in_place alias [(0, 0)] on one 10-byte buffer.
    let tile_launch_profile = if gpu {
        json!({
            "grid": [{"base": 1}, {"base": 1}, {"base": 1}],
            "block": [{"base": 0, "lenCoeff": 1}, {"base": 1}, {"base": 1}],
            "sharedBytes": {"base": 0},
            "cooperative": false
        })
    } else {
        Value::Null
    };
    let tile_launch_graph = if gpu {
        json!({
            "grid": [{"Const": 1}, {"Const": 1}, {"Const": 1}],
            "block": [{"Affine": {"axis_var": 0, "base": 0, "start_coeff": 0, "len_coeff": 1}}, {"Const": 1}, {"Const": 1}],
            "shared_bytes": {"Const": 0},
            "cooperative": false
        })
    } else {
        Value::Null
    };

    let tile_profile = json!({
        "kind": "tile_range",
        "tileStartRange": [0, 9],
        "tileLenRange": [1, 4],
        "numInputs": 1,
        "numOutputs": 1,
        "allowedAliases": [[0, 0]],
        "scalarParams": [{"base": 0, "lenCoeff": 1}],
        "inSizes": [{"base": 0, "lenCoeff": 1}],
        "outSizes": [{"base": 0, "lenCoeff": 1}],
        "inAligns": [1],
        "outAligns": [1],
        "scratchBytes": {"base": 0},
        "coinBytes": {"base": 0},
        "ptxLaunch": tile_launch_profile
    });
    // Wait: align must be power of two >= 1; tile offsets are multiples of 4 (tail starts at 8, aligned to 4).
    let mut tile_profile_aligned = tile_profile.clone();
    tile_profile_aligned["inAligns"] = json!([4]);
    tile_profile_aligned["outAligns"] = json!([4]);

    let graph = json!({
        "format_version": 1,
        "abi_version": 1,
        "name": "tiled_inplace_add1",
        "buffers": [{"id": 0, "element_bytes": 10, "align": 16}],
        "inputs": [{"name": "buf", "buffer": 0}],
        "outputs": [{"name": "buf", "buffer": 0}],
        "root": {
            "TileParallel": {
                "total": 10,
                "axis_var": 0,
                "min_tile": 1,
                "max_tile": 4,
                "body": {
                    "Call": {
                        "op_id": "add1",
                        "artifacts": {
                            (backend): {
                                "sha256": sha,
                                "symbol": "add1",
                                "ptx_launch": tile_launch_graph
                            }
                        },
                        "scalar_params": [{"Affine": {"axis_var": 0, "base": 0, "start_coeff": 0, "len_coeff": 1}}],
                        "inputs": [{
                            "buffer": 0,
                            "byte_offset": {"Affine": {"axis_var": 0, "base": 0, "start_coeff": 1, "len_coeff": 0}},
                            "byte_len": {"Affine": {"axis_var": 0, "base": 0, "start_coeff": 0, "len_coeff": 1}}
                        }],
                        "outputs": [{
                            "buffer": 0,
                            "byte_offset": {"Affine": {"axis_var": 0, "base": 0, "start_coeff": 1, "len_coeff": 0}},
                            "byte_len": {"Affine": {"axis_var": 0, "base": 0, "start_coeff": 0, "len_coeff": 1}}
                        }],
                        "in_place": [[0, 0]]
                    }
                }
            }
        }
    });
    write("graph.json", &graph);
    fs::create_dir_all(root.join("in")).unwrap();
    let input_bytes: Vec<u8> = (0u8..10).collect();
    fs::write(root.join("in/buf"), &input_bytes).unwrap();

    // 2. Reject opcodes_symbolic audit record
    let sym_audit = sign_audit(json!({
        "format": "sigaba-opcode-audit-v1",
        "scope": "opcodes_symbolic",
        "leanToolchain": "test",
        "coreDigest": "",
        "hardwareVerifyDigest": "",
        "verifierDigest": "",
        "opcodes": [{
            "opId": "add1",
            "backend": backend,
            "symbol": "add1",
            "payloadSha256": sha,
            "abiVersion": 1,
            "authorizedProfiles": [tile_profile_aligned]
        }]
    }));
    write("audit.json", &sym_audit);
    let err_sym = invoke("run", &["--inputs", "in", "--outputs", "out"], &[], 2);
    assert!(
        err_sym["error"]
            .as_str()
            .unwrap()
            .contains("opcodes_symbolic")
    );

    // 3. Reject unaudited in_place alias (allowedAliases = [])
    let mut no_alias_profile = tile_profile_aligned.clone();
    no_alias_profile["allowedAliases"] = json!([]);
    let no_alias_audit = sign_audit(json!({
        "format": "sigaba-opcode-audit-v1",
        "scope": "opcodes_profile",
        "leanToolchain": "test",
        "coreDigest": "",
        "hardwareVerifyDigest": "",
        "verifierDigest": "",
        "opcodes": [{
            "opId": "add1",
            "backend": backend,
            "symbol": "add1",
            "payloadSha256": sha,
            "abiVersion": 1,
            "authorizedProfiles": [no_alias_profile]
        }]
    }));
    write("audit.json", &no_alias_audit);
    invoke("run", &["--inputs", "in", "--outputs", "out"], &[], 2);

    // 4. Authorized tile_range + in_place succeeds in plan + run (--plan)
    let good_audit = sign_audit(json!({
        "format": "sigaba-opcode-audit-v1",
        "scope": "opcodes_profile",
        "leanToolchain": "test",
        "coreDigest": "",
        "hardwareVerifyDigest": "",
        "verifierDigest": "",
        "opcodes": [{
            "opId": "add1",
            "backend": backend,
            "symbol": "add1",
            "payloadSha256": sha,
            "abiVersion": 1,
            "authorizedProfiles": [tile_profile_aligned]
        }]
    }));
    write("audit.json", &good_audit);

    let planned = invoke("plan", &["--out", "plan.json", "--profile-nodes"], &[], 0);
    assert_eq!(planned["ok"], true);
    assert_eq!(planned["audited"], true);
    assert_eq!(planned["selectedC"], 4);

    let ran = invoke(
        "run",
        &["--inputs", "in", "--outputs", "out", "--plan", "plan.json"],
        &[],
        0,
    );
    assert_eq!(ran["ok"], true);
    assert_eq!(ran["audited"], true);
    let expected: Vec<u8> = (1u8..11).collect();
    assert_eq!(fs::read(root.join("out/buf")).unwrap(), expected);

    // 5. Memory-budget rejection when SIGABA_GPU_MEMORY_BYTES is too small
    let oom = invoke(
        "plan",
        &["--out", "oom.json"],
        &[("SIGABA_GPU_MEMORY_BYTES", "1")],
        2,
    );
    assert_eq!(oom["ok"], false);
}

#[test]
fn cpu_tile_alias_and_budget() {
    run_tile_and_alias_suite(false);
}

#[cfg(feature = "gpu")]
#[test]
fn gpu_tile_alias_and_budget() {
    run_tile_and_alias_suite(true);
}

#[cfg(feature = "gpu")]
#[test]
fn gpu_chain_keeps_intermediate_resident() -> sigaba_runtime::Result<()> {
    run_chain(1, 20, ADD1_PTX)
}

#[cfg(feature = "gpu")]
#[test]
fn gpu_empty_views_are_nonzero_and_aligned() -> sigaba_runtime::Result<()> {
    let check = ADD1_PTX.replace(
        "    mov.u32 %r0, %tid.x;",
        r#"
    setp.eq.u64 %p0, %rd5, 0;
    @%p0 bra BAD;
    setp.eq.u64 %p0, %rd6, 0;
    @%p0 bra BAD;
    or.b64 %rd7, %rd5, %rd6;
    and.b64 %rd7, %rd7, 7;
    setp.eq.u64 %p0, %rd7, 0;
    @%p0 bra DONE;
BAD:
    st.global.u32 [%rd3], 2;
    ret;
    mov.u32 %r0, %tid.x;"#,
    );
    run_chain(0, 1, &check)
}

#[cfg(feature = "gpu")]
fn run_chain(bytes: usize, count: u32, ptx: &str) -> sigaba_runtime::Result<()> {
    use sigaba_exec_graph::{ExecGraph, audit::KernelManifest};
    use sigaba_runtime::{cpu_runner::Runner, gpu_executor::identity};
    let dir = tempfile::tempdir()?;
    let sha = hash(ptx.as_bytes());
    fs::write(dir.path().join("add1.bin"), ptx)?;
    let path = dir.path().join("manifest");
    fs::write(
        &path,
        json!({"add1":{"ptx":{"path":"add1.bin","symbol":"add1","sha256":sha}}}).to_string(),
    )?;
    let manifest = KernelManifest::load(&path)?;
    let one = json!({"Const":1});
    let view = |id: u32| json!({"buffer":id,"byte_len":{"Const":bytes},"byte_offset":{"Const":0}});
    let call = |i, o| {
        json!({"Call":{"op_id":"add1","scalar_params":[one],"inputs":[view(i)],"outputs":[view(o)],
        "artifacts":{"ptx":{"symbol":"add1","sha256":sha,"ptx_launch":{"grid":[one,one,one],"block":[one,one,one],"shared_bytes":{"Const":0},"cooperative":false}}}}})
    };
    let g: ExecGraph = serde_json::from_value(json!({
        "format_version":1,"abi_version":1,"name":"chain","inputs":[{"buffer":0,"name":"in"}],"outputs":[{"buffer":count,"name":"out"}],
        "buffers":(0..=count).map(|id|json!({"id":id,"element_bytes":bytes,"align":8})).collect::<Vec<_>>(),
        "root":{"Seq":{"nodes":(0..count).map(|i|call(i,i+1)).collect::<Vec<_>>()}}
    }))?;
    let (id, _) = identity(
        g.canonical_digest()?,
        manifest.manifest_digest.clone(),
        None,
        true,
        true,
    )?;
    let mut r = unsafe { Runner::new(&g, &manifest, None, id, 1, 1, 4096, 0)? };
    r.input(0, &vec![40; bytes])?;
    assert_eq!(r.run(None)?, 0);
    assert_eq!(r.output(count), vec![40 + count as u8; bytes]);
    assert_eq!(r.gpu_counts(), (1, 1, 1));
    Ok(())
}

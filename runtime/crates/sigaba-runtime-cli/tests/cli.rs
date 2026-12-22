use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{fs, process::Command};
fn hash(b: &[u8]) -> String {
    format!("{:x}", Sha256::digest(b))
}
fn image() -> Vec<u8> {
    let code = [
        0x48, 0x8b, 0x02, 0xc6, 0, 1, 0x41, 0x0f, 0xb6, 0, 0x41, 0x89, 1, 0x31, 0xc0, 0xc3,
    ];
    let mut b = vec![0; 8192];
    b[..8].copy_from_slice(b"SGBX8601");
    for (i, v) in [1u32, 0, 4096, code.len() as u32, 8192, 0]
        .into_iter()
        .enumerate()
    {
        b[8 + i * 4..12 + i * 4].copy_from_slice(&v.to_le_bytes())
    }
    b[4096..4096 + code.len()].copy_from_slice(&code);
    b
}
fn fixture(gpu: bool, host: bool) {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let backend = if gpu { "ptx" } else { "x86_64" };
    let payload = if gpu {
        include_bytes!("../../sigaba-kernel-abi/src/status.ptx").to_vec()
    } else {
        image()
    };
    let digest = hash(&payload);
    fs::write(root.join("kernel"), &payload).unwrap();
    let write =
        |p: &str, v: &Value| fs::write(root.join(p), serde_json::to_vec(v).unwrap()).unwrap();
    let launch = if gpu {
        json!({"grid":[1,1,1],"block":[1,1,1],"sharedBytes":0})
    } else {
        Value::Null
    };
    let one = json!({"Const":1});
    let expr = if gpu {
        json!({"grid":[one,one,one],"block":[one,one,one],"shared_bytes":{"Const":0}})
    } else {
        Value::Null
    };
    write(
        "manifest",
        &json!({"test":{(backend):{"path":"kernel","symbol":"test","sha256":digest}}}),
    );
    let mut record = json!({"format":"sigaba-opcode-audit-v1","scope":"opcodes_profile","leanToolchain":"test","coreDigest":"","hardwareVerifyDigest":"","verifierDigest":"","opcodes":[{"opId":"test","backend":backend,"symbol":"test","payloadSha256":digest,"abiVersion":1,"authorizedProfiles":[{"kind":"exact","numInputs":0,"numOutputs":1,"outSizes":[1],"outAligns":[8],"coinBytes":1,"ptxLaunch":launch}]}]});
    record["auditDigest"] = json!(hash(&serde_json::to_vec(&record).unwrap()));
    write("audit", &record);
    let mut graph = json!({"format_version":1,"abi_version":1,"name":"test","inputs":[],"outputs":[{"buffer":0,"name":"flag"}],"buffers":[{"id":0,"element_bytes":1,"align":8}],"root":{"Until":{"loop_var":0,"max_count":2,"flag_buffer":0,"body":{"Call":{"op_id":"test","artifacts":{(backend):{"sha256":digest,"symbol":"test","ptx_launch":expr}},"coin_bytes":one,"outputs":[{"buffer":0,"byte_offset":{"Const":0},"byte_len":one}]}}}}});
    let invoke = |cmd: &str, args: &[&str], code: i32| {
        let out = Command::new(env!("CARGO_BIN_EXE_sigaba-runtime"))
            .current_dir(root)
            .env("SIGABA_GPU_CONTROL", if host { "host" } else { "native" })
            .args([
                cmd,
                "--graph",
                "graph",
                "--kernels",
                "manifest",
                "--audit-record",
                "audit",
                "--backend",
                if gpu { "gpu" } else { "cpu" },
                "--json",
            ])
            .args(args)
            .output()
            .unwrap();
        assert_eq!(
            out.status.code(),
            Some(code),
            "{} {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        serde_json::from_slice::<Value>(&out.stdout).unwrap()
    };
    let run = ["--inputs", ".", "--outputs", "out", "--coins-file", "coins"];
    for (tape, status) in [
        (&[1u8, 0][..], 0),
        (&[1, 1], 1),
        (&[1], 1),
        (&[2, 0], 2),
        (&[1, 2], 2),
    ] {
        graph["root"]["Until"]["max_count"] = json!(tape.len());
        write("graph", &graph);
        fs::write(root.join("coins"), tape).unwrap();
        let v = invoke("run", &run, status);
        assert_eq!(v["audited"], true);
        assert_eq!(v["status"], status);
        if status == 0 {
            assert_eq!(fs::read(root.join("out/flag")).unwrap(), [1])
        }
    }
    let mut bad = payload.clone();
    bad[0] ^= 1;
    fs::write(root.join("kernel"), bad).unwrap();
    assert!(
        invoke("run", &run, 2)["error"]
            .as_str()
            .unwrap()
            .contains("digest")
    );
    fs::write(root.join("kernel"), payload).unwrap();
    graph["root"]["Until"]["body"]["Call"]["scalar_params"] = json!([one]);
    write("graph", &graph);
    invoke("run", &run, 2);
    let mut body = graph["root"]["Until"]["body"].take();
    body["Call"]["scalar_params"] = json!([]);
    body["Call"]["outputs"][0]["family_index"] =
        json!({"LoopVar":{"loop_var":0,"scale":1,"offset":0}});
    graph["buffers"][0]["family_count"] = json!(3);
    graph["root"] = json!({"Parallel":{"loop_var":0,"count":3,"body":body}});
    write("graph", &graph);
    fs::write(root.join("coins"), [1, 2, 0]).unwrap();
    assert_eq!(invoke("run", &run, 2)["status"], 2);
    fs::write(root.join("coins"), [0, 0, 0]).unwrap();
    invoke("run", &run, 0);
    assert_eq!(fs::read(root.join("out/flag")).unwrap(), [1, 1, 1]);
    // A deterministic status makes timing trials independent of the benchmark tape.
    let stable = if gpu {
        String::from_utf8(include_bytes!("../../sigaba-kernel-abi/src/status.ptx").to_vec())
            .unwrap()
            .replace("ld.global.u8 %r1,[%rd3];", "mov.u32 %r1,0;")
            .into_bytes()
    } else {
        let mut b = image();
        b[4102..4106].copy_from_slice(&[49, 192, 144, 144]);
        b
    };
    let sha = hash(&stable);
    fs::write(root.join("kernel"), stable).unwrap();
    write(
        "manifest",
        &json!({"test":{(backend):{"path":"kernel","symbol":"test","sha256":sha}}}),
    );
    record.as_object_mut().unwrap().remove("auditDigest");
    record["opcodes"][0]["payloadSha256"] = json!(sha);
    record["auditDigest"] = json!(hash(&serde_json::to_vec(&record).unwrap()));
    write("audit", &record);
    graph["root"]["Parallel"]["body"]["Call"]["artifacts"][backend]["sha256"] = json!(sha);
    write("graph", &graph);
    let planned = invoke("plan", &["--out", "frozen", "--profile-nodes"], 0);
    assert_eq!(planned["selectedW"], 3);
    assert!(
        fs::read_to_string(root.join("frozen.html"))
            .unwrap()
            .contains("test")
    );
    assert!(invoke("bench", &[], 0)["ioPredictedSeconds"].is_number());
    invoke("run", &[&run[..], &["--plan", "frozen"]].concat(), 0);
    assert_eq!(fs::read(root.join("out/flag")).unwrap(), [1, 1, 1]);
    let deterministic = fs::read(root.join("out/flag")).unwrap();
    let parallel = graph["root"]["Parallel"].take();
    graph["root"] = json!({"Loop":parallel});
    write("graph", &graph);
    invoke("run", &run, 0);
    assert_eq!(fs::read(root.join("out/flag")).unwrap(), deterministic);
    let replay = if gpu {
        String::from_utf8(include_bytes!("../../sigaba-kernel-abi/src/status.ptx").to_vec())
            .unwrap()
            .replace("mov.u32 %r2,1;", "xor.b32 %r2,%r1,90;")
            .replace("st.global.u32 [%rd4],%r1;", "st.global.u32 [%rd4],0;")
            .into_bytes()
    } else {
        let mut b = image();
        let code = [
            0x48, 0x8b, 0x02, 0x41, 0x8a, 0x08, 0x80, 0xf1, 0x5a, 0x88, 0x08, 0x31, 0xc0, 0xc3,
        ];
        b[20] = code.len() as u8;
        b[4096..4096 + code.len()].copy_from_slice(&code);
        b
    };
    let sha = hash(&replay);
    fs::write(root.join("kernel"), replay).unwrap();
    write(
        "manifest",
        &json!({"test":{(backend):{"path":"kernel","symbol":"test","sha256":sha}}}),
    );
    record.as_object_mut().unwrap().remove("auditDigest");
    record["opcodes"][0]["payloadSha256"] = json!(sha);
    record["auditDigest"] = json!(hash(&serde_json::to_vec(&record).unwrap()));
    write("audit", &record);
    graph["root"]["Loop"]["body"]["Call"]["artifacts"][backend]["sha256"] = json!(sha);
    write("graph", &graph);
    fs::write(root.join("coins"), [0, 1, 255]).unwrap();
    invoke("run", &run, 0);
    let replayed = fs::read(root.join("out/flag")).unwrap();
    assert_eq!(replayed, [90, 91, 165]);
    if std::env::var_os("SIGABA_TEST_LEAN").is_some() {
        let output = Command::new("lean")
            .args(["--run", "tests/Reference.lean"])
            .output()
            .unwrap();
        assert!(output.status.success(), "{:?}", output);
        assert_eq!(
            String::from_utf8(output.stdout).unwrap(),
            format!("{deterministic:?}\n{replayed:?}\n")
        );
    }
    graph["name"] = json!("different");
    write("graph", &graph);
    invoke("run", &[&run[..], &["--plan", "frozen"]].concat(), 2);
}
#[test]
fn cpu_retry() {
    fixture(false, true)
}
#[cfg(feature = "gpu")]
#[test]
fn native_retry() {
    fixture(true, false)
}
#[cfg(feature = "gpu")]
#[test]
fn host_retry() {
    fixture(true, true)
}

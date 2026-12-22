use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use sigaba_exec_graph::audit::*;
fn record(scope: &str, profile: Value) -> Result<AuditRecord, AuditError> {
    let mut r = json!({"format":AUDIT_RECORD_FORMAT,"scope":scope,"leanToolchain":"test","coreDigest":"","hardwareVerifyDigest":"","verifierDigest":"","opcodes":[{"opId":"copy","backend":"x86_64","symbol":"copy","payloadSha256":"a".repeat(64),"abiVersion":1,"authorizedProfiles":[profile]}]});
    r["auditDigest"] = json!(format!(
        "{:x}",
        Sha256::digest(serde_json::to_vec(&r).unwrap())
    ));
    AuditRecord::parse_and_verify(&r.to_string(), "audit".as_ref())
}
#[test]
fn exact_and_range() {
    let exact = json!({"kind":"exact","numInputs":1,"numOutputs":1,"inSizes":[8],"outSizes":[8],"scalarParams":[3],"inAligns":[8],"outAligns":[8]});
    assert!(matches!(
        record("opcodes_symbolic", exact.clone()),
        Err(AuditError::NonExecutableScope(_))
    ));
    let mut a = record("opcodes_profile", exact).unwrap();
    let sha = "a".repeat(64);
    let mut q = CallAuditQuery {
        op_id: "copy",
        backend: "x86_64",
        symbol: "copy",
        payload_sha256: &sha,
        scalar_params: &[3],
        in_sizes: &[8],
        out_sizes: &[8],
        in_aligns: &[8],
        out_aligns: &[8],
        scratch_bytes: 0,
        coin_bytes: 0,
        in_place: &[],
        ptx_launch: None,
        tile_coords: None,
    };
    a.match_call(&q).unwrap();
    q.in_place = &[(0, 0)];
    assert!(a.match_call(&q).is_err());
    q.in_place = &[];
    q.in_aligns = &[4];
    assert!(a.match_call(&q).is_err());
    q.in_aligns = &[8];
    q.scalar_params = &[4];
    assert!(a.match_call(&q).is_err());
    q.scalar_params = &[3];
    q.payload_sha256 = "wrong";
    assert!(a.match_call(&q).is_err());
    q.payload_sha256 = &sha;
    a.opcodes[0].abi_version = 2;
    assert!(a.match_call(&q).is_err());
    let f = json!({"base":0,"lenCoeff":2});
    let range = json!({"kind":"tile_range","numInputs":1,"numOutputs":1,"inSizes":[f],"outSizes":[f],"scalarParams":[{"base":1,"startCoeff":1}],"tileStartRange":[0,2],"tileLenRange":[1,4],"inAligns":[8],"outAligns":[8],"coinBytes":{"base":0},"scratchBytes":{"base":0}});
    let a = record("opcodes_profile", range).unwrap();
    q.tile_coords = Some((2, 4));
    a.match_call(&q).unwrap();
    q.tile_coords = Some((3, 4));
    assert!(a.match_call(&q).is_err());
}
#[test]
fn conflict_and_partial_family() {
    use sigaba_exec_graph::{validate::*, *};
    let mut g:ExecGraph=serde_json::from_value(json!({"name":"ranges","format_version":1,"abi_version":1,"buffers":[{"id":0,"element_bytes":8,"align":8},{"id":1,"element_bytes":8,"align":8,"family_count":2}],"inputs":[{"buffer":0,"name":"input"}],"outputs":[{"buffer":1,"name":"out"}],"root":{"Parallel":{"loop_var":0,"count":2,"body":{"Copy":{"src":{"buffer":0,"byte_offset":{"Const":0},"byte_len":{"Const":8}},"dst":{"buffer":1,"family_index":{"Static":0},"byte_offset":{"Const":0},"byte_len":{"Const":8}}}}}}})).unwrap();
    let opts = ValidationOptions {
        backend: "x86_64",
        allow_unaudited: true,
        audit_record: None,
        planned_tiles: Default::default(),
    };
    assert!(matches!(
        validate_graph(&g, &opts),
        Err(ValidationError::ParallelConflict { .. })
    ));
    if let ExecNode::Parallel { count, .. } = &mut g.root {
        *count = 1
    }
    assert!(matches!(
        validate_graph(&g, &opts),
        Err(ValidationError::InvalidPort { .. })
    ))
}

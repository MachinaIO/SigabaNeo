//! Audit-record (`sigaba-opcode-audit-v1`) and kernel-manifest loaders and plan-time matchers.

use crate::{EvaluatedPtxLaunch, hex_lower};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use thiserror::Error;

pub const AUDIT_RECORD_FORMAT: &str = "sigaba-opcode-audit-v1";

#[derive(Debug, Error)]
pub enum AuditError {
    #[error("I/O error reading {path}: {source}")]
    Io {
        path: PathBuf,
        #[source]
        source: std::io::Error,
    },
    #[error("invalid JSON in {path}: {message}")]
    Json { path: PathBuf, message: String },
    #[error("unsupported audit-record format: {0}")]
    UnsupportedFormat(String),
    #[error("auditDigest mismatch: expected {expected}, computed {actual}")]
    DigestMismatch { expected: String, actual: String },
    #[error(
        "audit scope '{0}' is not executable for certified runs (use opcodes_profile or bound scope)"
    )]
    NonExecutableScope(String),
    #[error("no audited entry for opcode '{op_id}' on backend '{backend}'")]
    MissingOpcode { op_id: String, backend: String },
    #[error("audit mismatch for opcode '{op_id}' on backend '{backend}': {detail}")]
    Mismatch {
        op_id: String,
        backend: String,
        detail: String,
    },
    #[error("kernel manifest error: {0}")]
    Manifest(String),
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct AuditSubmission {
    pub module: String,
    pub theorem: String,
    pub problem: String,
    pub problem_module: String,
    #[serde(default)]
    pub approval_digest: Option<String>,
    #[serde(default)]
    pub source_digest: Option<String>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct AffineFormulaSpec {
    pub base: u64,
    #[serde(default)]
    pub start_coeff: u64,
    #[serde(default)]
    pub len_coeff: u64,
}

impl AffineFormulaSpec {
    pub fn eval_checked(&self, start: u64, len: u64) -> Option<u64> {
        let t1 = self.start_coeff.checked_mul(start)?;
        let t2 = self.len_coeff.checked_mul(len)?;
        self.base.checked_add(t1)?.checked_add(t2)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct PtxLaunchExactSpec {
    pub grid: [u32; 3],
    pub block: [u32; 3],
    pub shared_bytes: u32,
    #[serde(default)]
    pub cooperative: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct PtxLaunchAffineSpec {
    pub grid: [AffineFormulaSpec; 3],
    pub block: [AffineFormulaSpec; 3],
    pub shared_bytes: AffineFormulaSpec,
    #[serde(default)]
    pub cooperative: bool,
}

impl PtxLaunchAffineSpec {
    pub fn eval_checked(&self, start: u64, len: u64) -> Option<EvaluatedPtxLaunch> {
        Some(EvaluatedPtxLaunch {
            grid: [
                u32::try_from(self.grid[0].eval_checked(start, len)?).ok()?,
                u32::try_from(self.grid[1].eval_checked(start, len)?).ok()?,
                u32::try_from(self.grid[2].eval_checked(start, len)?).ok()?,
            ],
            block: [
                u32::try_from(self.block[0].eval_checked(start, len)?).ok()?,
                u32::try_from(self.block[1].eval_checked(start, len)?).ok()?,
                u32::try_from(self.block[2].eval_checked(start, len)?).ok()?,
            ],
            shared_bytes: u32::try_from(self.shared_bytes.eval_checked(start, len)?).ok()?,
            cooperative: self.cooperative,
        })
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind")]
pub enum AuthorizedProfileRecord {
    #[serde(rename = "exact", rename_all = "camelCase")]
    Exact {
        num_inputs: usize,
        num_outputs: usize,
        #[serde(default)]
        allowed_aliases: Vec<(usize, usize)>,
        #[serde(default)]
        scalar_params: Vec<u64>,
        #[serde(default)]
        in_sizes: Vec<u64>,
        #[serde(default)]
        out_sizes: Vec<u64>,
        #[serde(default)]
        in_aligns: Vec<u64>,
        #[serde(default)]
        out_aligns: Vec<u64>,
        #[serde(default)]
        scratch_bytes: u64,
        #[serde(default)]
        coin_bytes: u64,
        #[serde(default)]
        ptx_launch: Option<PtxLaunchExactSpec>,
    },
    #[serde(rename = "tile_range", rename_all = "camelCase")]
    TileRange {
        tile_start_range: [u64; 2],
        tile_len_range: [u64; 2],
        num_inputs: usize,
        num_outputs: usize,
        #[serde(default)]
        allowed_aliases: Vec<(usize, usize)>,
        #[serde(default)]
        scalar_params: Vec<AffineFormulaSpec>,
        #[serde(default)]
        in_sizes: Vec<AffineFormulaSpec>,
        #[serde(default)]
        out_sizes: Vec<AffineFormulaSpec>,
        #[serde(default)]
        in_aligns: Vec<u64>,
        #[serde(default)]
        out_aligns: Vec<u64>,
        scratch_bytes: AffineFormulaSpec,
        coin_bytes: AffineFormulaSpec,
        #[serde(default)]
        ptx_launch: Option<PtxLaunchAffineSpec>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct AuditOpcode {
    pub op_id: String,
    pub backend: String,
    pub symbol: String,
    pub payload_sha256: String,
    pub abi_version: u32,
    #[serde(default)]
    pub authorized_profiles: Vec<AuthorizedProfileRecord>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct AuditRecord {
    pub format: String,
    pub audit_digest: String,
    pub scope: String,
    pub lean_toolchain: String,
    pub core_digest: String,
    pub hardware_verify_digest: String,
    pub verifier_digest: String,
    #[serde(default)]
    pub submission: Option<AuditSubmission>,
    pub opcodes: Vec<AuditOpcode>,
}

/// Concrete call invocation parameters checked once at plan/load time against `AuditRecord`.
#[derive(Clone, Debug)]
pub struct CallAuditQuery<'a> {
    pub op_id: &'a str,
    pub backend: &'a str,
    pub symbol: &'a str,
    pub payload_sha256: &'a str,
    pub scalar_params: &'a [u64],
    pub in_sizes: &'a [u64],
    pub out_sizes: &'a [u64],
    pub in_aligns: &'a [u64],
    pub out_aligns: &'a [u64],
    pub scratch_bytes: u64,
    pub coin_bytes: u64,
    pub in_place: &'a [(usize, usize)],
    pub ptx_launch: Option<EvaluatedPtxLaunch>,
    /// Active `(tile_start, tile_len)` if inside a `TileParallel`.
    pub tile_coords: Option<(u64, u64)>,
}

/// Canonical Python-compatible JSON serialization (sorted keys, `,` and `:` separators) for
/// verifying `auditDigest` produced by `sigaba_runtime.fingerprint`.
fn canonical_json_bytes(value: &serde_json::Value) -> Vec<u8> {
    let mut out = Vec::new();
    write_canonical_json(value, &mut out);
    out
}

fn write_canonical_json(value: &serde_json::Value, out: &mut Vec<u8>) {
    match value {
        serde_json::Value::Null => out.extend_from_slice(b"null"),
        serde_json::Value::Bool(b) => out.extend_from_slice(if *b { b"true" } else { b"false" }),
        serde_json::Value::Number(n) => out.extend_from_slice(n.to_string().as_bytes()),
        serde_json::Value::String(s) => {
            let escaped = serde_json::to_string(s).expect("string JSON serialization");
            out.extend_from_slice(escaped.as_bytes());
        }
        serde_json::Value::Array(arr) => {
            out.push(b'[');
            for (i, item) in arr.iter().enumerate() {
                if i > 0 {
                    out.push(b',');
                }
                write_canonical_json(item, out);
            }
            out.push(b']');
        }
        serde_json::Value::Object(map) => {
            let sorted: BTreeMap<&str, &serde_json::Value> =
                map.iter().map(|(k, v)| (k.as_str(), v)).collect();
            out.push(b'{');
            for (i, (k, v)) in sorted.iter().enumerate() {
                if i > 0 {
                    out.push(b',');
                }
                let k_escaped = serde_json::to_string(k).expect("key JSON serialization");
                out.extend_from_slice(k_escaped.as_bytes());
                out.push(b':');
                write_canonical_json(v, out);
            }
            out.push(b'}');
        }
    }
}

impl AuditRecord {
    pub fn load_and_verify(path: &Path) -> Result<Self, AuditError> {
        let text = std::fs::read_to_string(path).map_err(|source| AuditError::Io {
            path: path.to_path_buf(),
            source,
        })?;
        Self::parse_and_verify(&text, path)
    }

    pub fn parse_and_verify(text: &str, path: &Path) -> Result<Self, AuditError> {
        let mut raw_val: serde_json::Value =
            serde_json::from_str(text).map_err(|e| AuditError::Json {
                path: path.to_path_buf(),
                message: e.to_string(),
            })?;
        let record: AuditRecord =
            serde_json::from_value(raw_val.clone()).map_err(|e| AuditError::Json {
                path: path.to_path_buf(),
                message: e.to_string(),
            })?;
        if record.format != AUDIT_RECORD_FORMAT {
            return Err(AuditError::UnsupportedFormat(record.format));
        }
        if let Some(obj) = raw_val.as_object_mut() {
            obj.remove("auditDigest");
        }
        let canon = canonical_json_bytes(&raw_val);
        let mut hasher = Sha256::new();
        hasher.update(&canon);
        let actual = hex_lower(&hasher.finalize());
        if actual != record.audit_digest {
            return Err(AuditError::DigestMismatch {
                expected: record.audit_digest,
                actual,
            });
        }
        if record.scope == "opcodes_symbolic" {
            return Err(AuditError::NonExecutableScope(record.scope));
        }
        if !matches!(
            record.scope.as_str(),
            "opcodes_profile" | "submission_bound" | "approved_submission_bound"
        ) {
            return Err(AuditError::NonExecutableScope(record.scope));
        }
        Ok(record)
    }

    /// Match a materialized `Call` against an authorized profile in this audit record.
    pub fn match_call(&self, query: &CallAuditQuery<'_>) -> Result<(), AuditError> {
        let canonical_backend = if query.backend.starts_with("ptx") {
            "ptx"
        } else {
            query.backend
        };
        let entry = self
            .opcodes
            .iter()
            .find(|op| op.op_id == query.op_id && op.backend == canonical_backend)
            .ok_or_else(|| AuditError::MissingOpcode {
                op_id: query.op_id.to_owned(),
                backend: canonical_backend.to_owned(),
            })?;

        if entry.abi_version != crate::EXEC_GRAPH_ABI_VERSION {
            return Err(AuditError::Mismatch {
                op_id: query.op_id.to_owned(),
                backend: canonical_backend.to_owned(),
                detail: format!("unsupported ABI version {}", entry.abi_version),
            });
        }
        if entry.symbol != query.symbol {
            return Err(AuditError::Mismatch {
                op_id: query.op_id.to_owned(),
                backend: canonical_backend.to_owned(),
                detail: format!(
                    "symbol mismatch: expected '{}', got '{}'",
                    entry.symbol, query.symbol
                ),
            });
        }
        if entry.payload_sha256 != query.payload_sha256 {
            return Err(AuditError::Mismatch {
                op_id: query.op_id.to_owned(),
                backend: canonical_backend.to_owned(),
                detail: format!(
                    "payload SHA-256 mismatch: expected '{}', got '{}'",
                    entry.payload_sha256, query.payload_sha256
                ),
            });
        }

        if entry.authorized_profiles.is_empty() {
            return Err(AuditError::Mismatch {
                op_id: query.op_id.to_owned(),
                backend: canonical_backend.to_owned(),
                detail: "no authorized profiles in audit record".to_owned(),
            });
        }

        for profile in &entry.authorized_profiles {
            if profile_matches(profile, query) {
                return Ok(());
            }
        }

        Err(AuditError::Mismatch {
            op_id: query.op_id.to_owned(),
            backend: canonical_backend.to_owned(),
            detail: format!(
                "call parameters/sizes/alignments/aliases/launch did not match any authorized profile (tile={:?})",
                query.tile_coords
            ),
        })
    }
}

fn aliases_authorized(requested: &[(usize, usize)], allowed: &[(usize, usize)]) -> bool {
    requested.iter().all(|pair| allowed.contains(pair))
}

fn aligns_satisfied(actual: &[u64], required: &[u64]) -> bool {
    actual.len() == required.len()
        && actual
            .iter()
            .zip(required.iter())
            .all(|(&a, &r)| r.is_power_of_two() && a >= r && a % r == 0)
}

fn profile_matches(profile: &AuthorizedProfileRecord, q: &CallAuditQuery<'_>) -> bool {
    match profile {
        AuthorizedProfileRecord::Exact {
            num_inputs,
            num_outputs,
            allowed_aliases,
            scalar_params,
            in_sizes,
            out_sizes,
            in_aligns,
            out_aligns,
            scratch_bytes,
            coin_bytes,
            ptx_launch,
        } => {
            if *num_inputs != q.in_sizes.len() || *num_outputs != q.out_sizes.len() {
                return false;
            }
            if !aliases_authorized(q.in_place, allowed_aliases) {
                return false;
            }
            if scalar_params.as_slice() != q.scalar_params {
                return false;
            }
            if in_sizes.as_slice() != q.in_sizes || out_sizes.as_slice() != q.out_sizes {
                return false;
            }
            if !aligns_satisfied(q.in_aligns, in_aligns)
                || !aligns_satisfied(q.out_aligns, out_aligns)
            {
                return false;
            }
            if *scratch_bytes != q.scratch_bytes || *coin_bytes != q.coin_bytes {
                return false;
            }
            let expected_ptx = ptx_launch.map(|p| EvaluatedPtxLaunch {
                grid: p.grid,
                block: p.block,
                shared_bytes: p.shared_bytes,
                cooperative: p.cooperative,
            });
            expected_ptx == q.ptx_launch
        }
        AuthorizedProfileRecord::TileRange {
            tile_start_range,
            tile_len_range,
            num_inputs,
            num_outputs,
            allowed_aliases,
            scalar_params,
            in_sizes,
            out_sizes,
            in_aligns,
            out_aligns,
            scratch_bytes,
            coin_bytes,
            ptx_launch,
        } => {
            let Some((start, len)) = q.tile_coords else {
                return false;
            };
            if tile_start_range[0] > tile_start_range[1]
                || tile_len_range[0] == 0
                || tile_len_range[0] > tile_len_range[1]
            {
                return false;
            }
            if start < tile_start_range[0]
                || start > tile_start_range[1]
                || len < tile_len_range[0]
                || len > tile_len_range[1]
            {
                return false;
            }
            if *num_inputs != q.in_sizes.len() || *num_outputs != q.out_sizes.len() {
                return false;
            }
            if !aliases_authorized(q.in_place, allowed_aliases) {
                return false;
            }
            if scalar_params.len() != q.scalar_params.len()
                || in_sizes.len() != q.in_sizes.len()
                || out_sizes.len() != q.out_sizes.len()
            {
                return false;
            }
            for (f, &actual) in scalar_params.iter().zip(q.scalar_params.iter()) {
                if f.eval_checked(start, len) != Some(actual) {
                    return false;
                }
            }
            for (f, &actual) in in_sizes.iter().zip(q.in_sizes.iter()) {
                if f.eval_checked(start, len) != Some(actual) {
                    return false;
                }
            }
            for (f, &actual) in out_sizes.iter().zip(q.out_sizes.iter()) {
                if f.eval_checked(start, len) != Some(actual) {
                    return false;
                }
            }
            if !aligns_satisfied(q.in_aligns, in_aligns)
                || !aligns_satisfied(q.out_aligns, out_aligns)
            {
                return false;
            }
            if scratch_bytes.eval_checked(start, len) != Some(q.scratch_bytes)
                || coin_bytes.eval_checked(start, len) != Some(q.coin_bytes)
            {
                return false;
            }
            let expected_ptx = match ptx_launch {
                Some(spec) => match spec.eval_checked(start, len) {
                    Some(v) => Some(v),
                    None => return false,
                },
                None => None,
            };
            expected_ptx == q.ptx_launch
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct KernelManifestEntry {
    pub path: String,
    pub symbol: String,
    pub sha256: String,
}

#[derive(Clone, Debug)]
pub struct KernelManifest {
    pub base_dir: PathBuf,
    pub entries: BTreeMap<(String, String), KernelManifestEntry>,
    pub manifest_digest: String,
}

impl KernelManifest {
    pub fn load(path: &Path) -> Result<Self, AuditError> {
        let bytes = std::fs::read(path).map_err(|source| AuditError::Io {
            path: path.to_path_buf(),
            source,
        })?;
        let mut hasher = Sha256::new();
        hasher.update(&bytes);
        let manifest_digest = hex_lower(&hasher.finalize());
        let val: serde_json::Value =
            serde_json::from_slice(&bytes).map_err(|e| AuditError::Json {
                path: path.to_path_buf(),
                message: e.to_string(),
            })?;
        let base_dir = path
            .parent()
            .map(Path::to_path_buf)
            .unwrap_or_else(|| PathBuf::from("."));
        let mut entries = BTreeMap::new();
        let root = val.get("opcodes").unwrap_or(&val);
        if let Some(arr) = root.as_array() {
            for item in arr {
                let op_id = item
                    .get("opId")
                    .or_else(|| item.get("op_id"))
                    .and_then(|v| v.as_str())
                    .ok_or_else(|| AuditError::Manifest("list entry missing opId".to_owned()))?;
                let backend = item
                    .get("backend")
                    .and_then(|v| v.as_str())
                    .ok_or_else(|| AuditError::Manifest("list entry missing backend".to_owned()))?;
                let entry: KernelManifestEntry = serde_json::from_value(item.clone())
                    .map_err(|e| AuditError::Manifest(e.to_string()))?;
                entries.insert((op_id.to_owned(), backend.to_owned()), entry);
            }
        } else if let Some(map) = root.as_object() {
            for (op_id, backends_val) in map {
                let Some(backends) = backends_val.as_object() else {
                    continue;
                };
                for (backend, entry_val) in backends {
                    let entry: KernelManifestEntry = serde_json::from_value(entry_val.clone())
                        .map_err(|e| AuditError::Manifest(e.to_string()))?;
                    entries.insert((op_id.clone(), backend.clone()), entry);
                }
            }
        } else {
            return Err(AuditError::Manifest(
                "expected object or list in kernel manifest".to_owned(),
            ));
        }
        Ok(Self {
            base_dir,
            entries,
            manifest_digest,
        })
    }

    pub fn get(&self, op_id: &str, backend: &str) -> Option<&KernelManifestEntry> {
        self.entries
            .get(&(op_id.to_owned(), backend.to_owned()))
            .or_else(|| {
                if backend.starts_with("ptx") {
                    self.entries.get(&(op_id.to_owned(), "ptx".to_owned()))
                } else {
                    None
                }
            })
    }

    pub fn resolve_path(&self, entry: &KernelManifestEntry) -> PathBuf {
        let p = Path::new(&entry.path);
        if p.is_absolute() {
            p.to_path_buf()
        } else {
            self.base_dir.join(p)
        }
    }
}

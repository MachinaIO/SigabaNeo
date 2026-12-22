//! Canonical domain-agnostic `ExecGraph` schema, plan-time validation, and `audit-record.json`
//! enforcement.

pub mod audit;
pub mod validate;

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;

pub const EXEC_GRAPH_FORMAT_VERSION: u32 = 1;
pub const EXEC_GRAPH_ABI_VERSION: u32 = 1;

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct ExecGraph {
    pub format_version: u32,
    pub abi_version: u32,
    pub name: String,
    pub buffers: Vec<BufferDesc>,
    pub inputs: Vec<PortBinding>,
    pub outputs: Vec<PortBinding>,
    #[serde(default)]
    pub artifacts: Vec<ArtifactDesc>,
    pub root: ExecNode,
}

impl ExecGraph {
    /// Compute a canonical SHA-256 hex digest of this graph.
    pub fn canonical_digest(&self) -> Result<String, serde_json::Error> {
        let bytes = serde_json::to_vec(self)?;
        let mut hasher = Sha256::new();
        hasher.update(&bytes);
        Ok(hex_lower(&hasher.finalize()))
    }

    pub fn to_bincode(&self) -> Result<Vec<u8>, bincode::error::EncodeError> {
        bincode::serde::encode_to_vec(self, bincode::config::standard())
    }

    pub fn from_bincode(bytes: &[u8]) -> Result<Self, bincode::error::DecodeError> {
        let (graph, _) = bincode::serde::decode_from_slice(bytes, bincode::config::standard())?;
        Ok(graph)
    }

    pub fn buffer(&self, id: u32) -> Option<&BufferDesc> {
        self.buffers.iter().find(|b| b.id == id)
    }

    pub fn artifact(&self, id: u32) -> Option<&ArtifactDesc> {
        self.artifacts.iter().find(|a| a.id == id)
    }
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct BufferDesc {
    pub id: u32,
    pub element_bytes: u64,
    /// Power of two, >= 8.
    pub align: u64,
    /// `None` = single buffer, `Some(n)` = family of `n` members.
    #[serde(default)]
    pub family_count: Option<u64>,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct PortBinding {
    pub name: String,
    pub buffer: u32,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash, Serialize, Deserialize)]
pub enum ArtifactAvailability {
    Transferred,
    Cached,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct ArtifactDesc {
    pub id: u32,
    /// Empty for outputs produced by this graph.
    #[serde(default)]
    pub production_id: String,
    pub name: String,
    pub availability: ArtifactAvailability,
    /// Single buffer or family (member_index preserved).
    pub buffer: u32,
}

/// Affine expression evaluated once at plan time (zero replay overhead).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash, Serialize, Deserialize)]
pub enum TileExpr {
    Const(u64),
    Affine {
        axis_var: u32,
        base: u64,
        start_coeff: u64,
        len_coeff: u64,
    },
}

impl TileExpr {
    /// Checked `u64` evaluation under an assignment `axis_var -> (start, len)`.
    pub fn eval(&self, axes: &BTreeMap<u32, (u64, u64)>) -> Result<u64, String> {
        match *self {
            TileExpr::Const(v) => Ok(v),
            TileExpr::Affine {
                axis_var,
                base,
                start_coeff,
                len_coeff,
            } => {
                let &(start, len) = axes
                    .get(&axis_var)
                    .ok_or_else(|| format!("unbound tile axis_var {axis_var}"))?;
                let t1 = start_coeff
                    .checked_mul(start)
                    .ok_or_else(|| format!("TileExpr start overflow for axis {axis_var}"))?;
                let t2 = len_coeff
                    .checked_mul(len)
                    .ok_or_else(|| format!("TileExpr len overflow for axis {axis_var}"))?;
                base.checked_add(t1)
                    .and_then(|v| v.checked_add(t2))
                    .ok_or_else(|| format!("TileExpr sum overflow for axis {axis_var}"))
            }
        }
    }

    pub fn axis_var(&self) -> Option<u32> {
        match *self {
            TileExpr::Const(_) => None,
            TileExpr::Affine { axis_var, .. } => Some(axis_var),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash, Serialize, Deserialize)]
pub enum IndexExpr {
    Static(u64),
    LoopVar {
        loop_var: u32,
        scale: u64,
        offset: u64,
    },
    /// Read-only Gather/Select index; OOB writes 2 to op status slot.
    Dynamic {
        index_buffer: u32,
    },
}

/// Contiguous byte slice (certified ABI v1 uses contiguous views only; zero stride ambiguity).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash, Serialize, Deserialize)]
pub struct BufferSlice {
    pub buffer: u32,
    pub byte_offset: TileExpr,
    pub byte_len: TileExpr,
    #[serde(default)]
    pub family_index: Option<IndexExpr>,
}

#[derive(Clone, Debug, Eq, PartialEq, Hash, Serialize, Deserialize)]
pub struct PtxLaunchExpr {
    pub grid: [TileExpr; 3],
    pub block: [TileExpr; 3],
    pub shared_bytes: TileExpr,
    #[serde(default)]
    pub cooperative: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Serialize, Deserialize)]
pub struct EvaluatedPtxLaunch {
    pub grid: [u32; 3],
    pub block: [u32; 3],
    pub shared_bytes: u32,
    pub cooperative: bool,
}

impl PtxLaunchExpr {
    pub fn eval(&self, axes: &BTreeMap<u32, (u64, u64)>) -> Result<EvaluatedPtxLaunch, String> {
        let eval_u32 = |expr: &TileExpr, label: &str| -> Result<u32, String> {
            let v = expr.eval(axes)?;
            u32::try_from(v).map_err(|_| format!("PTX {label} exceeds u32: {v}"))
        };
        Ok(EvaluatedPtxLaunch {
            grid: [
                eval_u32(&self.grid[0], "grid.x")?,
                eval_u32(&self.grid[1], "grid.y")?,
                eval_u32(&self.grid[2], "grid.z")?,
            ],
            block: [
                eval_u32(&self.block[0], "block.x")?,
                eval_u32(&self.block[1], "block.y")?,
                eval_u32(&self.block[2], "block.z")?,
            ],
            shared_bytes: eval_u32(&self.shared_bytes, "shared_bytes")?,
            cooperative: self.cooperative,
        })
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Hash, Serialize, Deserialize)]
pub struct BackendArtifactRef {
    pub sha256: String,
    pub symbol: String,
    #[serde(default)]
    pub ptx_launch: Option<PtxLaunchExpr>,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum ExecNode {
    /// Opaque verified opcode call (ABI v1; L1-L5 compliant).
    Call {
        op_id: String,
        /// Per-backend artifact map (e.g., "x86_64", "ptx", "ptx_sm89") so one graph runs on CPU or GPU.
        artifacts: BTreeMap<String, BackendArtifactRef>,
        #[serde(default)]
        shape_key: Vec<TileExpr>,
        #[serde(default)]
        scalar_params: Vec<TileExpr>,
        #[serde(default)]
        inputs: Vec<BufferSlice>,
        #[serde(default)]
        outputs: Vec<BufferSlice>,
        #[serde(default = "default_tile_zero")]
        scratch_bytes: TileExpr,
        #[serde(default = "default_tile_zero")]
        coin_bytes: TileExpr,
        /// Rejected at plan time unless permitted by audit record.
        #[serde(default)]
        in_place: Vec<(usize, usize)>,
    },
    Seq {
        nodes: Vec<ExecNode>,
    },
    /// Independent per-item loop -> planner tunes wave width `W`.
    Parallel {
        count: u64,
        loop_var: u32,
        body: Box<ExecNode>,
    },
    /// Contiguous sliceable axis -> planner tunes tile width `C`.
    TileParallel {
        total: u64,
        axis_var: u32,
        /// Must be 1 if arbitrary multi-GPU tails are allowed.
        min_tile: u64,
        /// Cap within proved `Fits`.
        max_tile: u64,
        body: Box<ExecNode>,
    },
    /// Counted sequential loop -> 1- vs 2-iter sibling delta probes.
    Loop {
        count: u64,
        loop_var: u32,
        #[serde(default)]
        carried: Vec<u32>,
        body: Box<ExecNode>,
    },
    /// Bounded retry loop -> 1-attempt probe; CUDA native conditional or HIP host-scheduled region.
    Until {
        max_count: u64,
        loop_var: u32,
        #[serde(default)]
        carried: Vec<u32>,
        /// 1-byte or 8-byte Bool stop flag; exhaustion sets status=1.
        flag_buffer: u32,
        #[serde(default)]
        expected_iters: Option<f64>,
        body: Box<ExecNode>,
    },
    /// Pure byte movement (`View` is zero-copy alias when liveness allows; `Gather` uses dynamic family_index).
    Copy {
        src: BufferSlice,
        dst: BufferSlice,
    },
    Select {
        selector_buf: u32,
        candidates: Vec<BufferSlice>,
        dst: BufferSlice,
    },
    ImportArtifact {
        artifact_id: u32,
        #[serde(default)]
        member: Option<IndexExpr>,
        dst: BufferSlice,
    },
    ExportArtifact {
        artifact_id: u32,
        #[serde(default)]
        member: Option<IndexExpr>,
        src: BufferSlice,
    },
    /// Operational oracle instantiation for Stage 1 execution of oracle-aided submissions.
    OracleCall {
        channel: u32,
        impl_id: String,
        #[serde(default)]
        inputs: Vec<BufferSlice>,
        #[serde(default)]
        outputs: Vec<BufferSlice>,
    },
}

fn default_tile_zero() -> TileExpr {
    TileExpr::Const(0)
}

pub fn hex_lower(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

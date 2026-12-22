use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum GpuControlExecution {
    NativeConditional,
    HostScheduledRegions,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct PhysicalValueId(pub u32);
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum StorageRef {
    Device(u64),
    Pinned(u64),
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Identity {
    pub graph: String,
    pub manifest: String,
    pub audit: Option<String>,
    pub uuid: String,
    pub driver: i32,
    pub mapping: Vec<i32>,
    pub backend: String,
    pub control: GpuControlExecution,
}
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct FrozenGpuPlan {
    pub identity: Identity,
    pub selected_w: u64,
    pub selected_c: u64,
    pub peak_device_bytes: u64,
    pub pinned_bytes: u64,
    pub predicted_seconds: f64,
    pub tiles: BTreeMap<u32, Vec<(u64, u64)>>,
}
impl FrozenGpuPlan {
    pub fn save(&self, path: &str) -> crate::Result<()> {
        std::fs::write(path, serde_json::to_vec_pretty(self)?)?;
        Ok(())
    }
    pub fn load(path: &str, id: &Identity) -> crate::Result<Self> {
        let plan: Self = serde_json::from_slice(&std::fs::read(path)?)?;
        if &plan.identity != id || plan.selected_w == 0 || plan.selected_c == 0 {
            return Err("incompatible plan".into());
        }
        Ok(plan)
    }
}

use crate::Result;
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
    time::Instant,
};
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Key(pub String, pub String, pub Option<u64>);
pub fn component(name: &str) -> Result<&str> {
    if Path::new(name).file_name().and_then(|x| x.to_str()) != Some(name) {
        return Err("invalid path component".into());
    }
    Ok(name)
}
impl Key {
    fn path(&self, root: &Path) -> Result<PathBuf> {
        let mut p = root.to_owned();
        if self.0.is_empty() {
            p.push("_local");
        } else {
            p.push("prod");
            p.push(component(&self.0)?)
        }
        p.push(component(&self.1)?);
        if let Some(i) = self.2 {
            p.push("member");
            p.push(i.to_string())
        } else {
            p.push("single");
        }
        Ok(p)
    }
}
#[derive(Default)]
pub struct Store {
    pub input: PathBuf,
    pub output: PathBuf,
    staged: BTreeMap<Key, Vec<u8>>,
}
impl Store {
    pub fn size(&self, k: &Key) -> Result<u64> {
        Ok(fs::metadata(k.path(&self.input)?)?.len())
    }
    pub fn read(&self, k: &Key) -> Result<Vec<u8>> {
        if let Some(v) = self.staged.get(k) {
            return Ok(v.clone());
        }
        Ok(fs::read(k.path(&self.input)?)?)
    }
    pub fn stage(&mut self, k: Key, v: Vec<u8>) {
        self.staged.insert(k, v);
    }
    pub fn discard(&mut self) {
        self.staged.clear()
    }
    pub fn publish(&mut self) -> Result<()> {
        for (k, v) in &self.staged {
            let p = k.path(&self.output)?;
            let dir = p.parent().ok_or("no directory")?;
            fs::create_dir_all(dir)?;
            let temp = tempfile::NamedTempFile::new_in(dir)?;
            fs::write(temp.path(), v)?;
            temp.persist(p)?;
        }
        self.discard();
        Ok(())
    }
}
pub fn trials(bytes: usize) -> Result<[f64; 2]> {
    if bytes == 0 {
        return Ok([0.; 2]);
    }
    let dir = tempfile::tempdir()?;
    let mut store = Store {
        input: dir.path().into(),
        output: dir.path().into(),
        ..Default::default()
    };
    let k = Key("trial".into(), "sample".into(), Some(1));
    let data = vec![1; bytes];
    let mut times = [0.; 2];
    for t in &mut times {
        let start = Instant::now();
        store.stage(k.clone(), data.clone());
        store.publish()?;
        let v = store.read(&k)?;
        *t = start.elapsed().as_secs_f64();
        if v != data {
            return Err("trial mismatch".into());
        }
    }
    Ok(times)
}
#[test]
fn trial() {
    assert!(trials(4096).unwrap().iter().all(|x| *x > 0.))
}
#[test]
fn member_identity_and_discard() {
    let dir = tempfile::tempdir().unwrap();
    let mut store = Store {
        input: dir.path().into(),
        output: dir.path().into(),
        ..Default::default()
    };
    let key = |p: &str, i| Key(p.into(), "value".into(), Some(i));
    store.stage(key("a", 0), vec![1]);
    store.stage(key("b", 0), vec![2]);
    store.stage(key("b", 1), vec![3, 4]);
    assert!(store.size(&key("a", 0)).is_err());
    store.publish().unwrap();
    assert_eq!(store.size(&key("b", 1)).unwrap(), 2);
    store.stage(key("a", 0), vec![9]);
    store.discard();
    assert_eq!(store.read(&key("a", 0)).unwrap(), [1]);
    assert_eq!(store.read(&key("b", 0)).unwrap(), [2]);
    assert_eq!(store.read(&key("b", 1)).unwrap(), [3, 4]);
}

/// Count scheduled transfers by member size. Static loops contribute their full
/// multiplicity; retry expectations are reported separately by the estimator.
pub fn estimate_io(
    g: &sigaba_exec_graph::ExecGraph,
    tiles: &crate::gpu_planner::Tiles,
) -> Result<f64> {
    use sigaba_exec_graph::ExecNode::*;
    fn collect(
        g: &sigaba_exec_graph::ExecGraph,
        n: &sigaba_exec_graph::ExecNode,
        tiles: &crate::gpu_planner::Tiles,
        mult: u64,
        jobs: &mut BTreeMap<(u64, bool), u64>,
    ) -> Result<()> {
        match n {
            Seq { nodes } => {
                for c in nodes {
                    collect(g, c, tiles, mult, jobs)?
                }
            }
            Loop { body, count, .. } | Parallel { body, count, .. } => collect(
                g,
                body,
                tiles,
                mult.checked_mul(*count).ok_or("transfer count overflow")?,
                jobs,
            )?,
            TileParallel { axis_var, body, .. } => collect(
                g,
                body,
                tiles,
                mult.checked_mul(tiles[axis_var].len() as u64)
                    .ok_or("transfer count overflow")?,
                jobs,
            )?,
            Until { body, .. } => collect(g, body, tiles, mult, jobs)?,
            ImportArtifact { artifact_id, .. } | ExportArtifact { artifact_id, .. } => {
                let a = g.artifact(*artifact_id).ok_or("unknown artifact")?;
                let bytes = g.buffer(a.buffer).ok_or("unknown buffer")?.element_bytes;
                let count = jobs
                    .entry((bytes, matches!(n, ExportArtifact { .. })))
                    .or_default();
                *count = count.checked_add(mult).ok_or("transfer count overflow")?;
            }
            _ => {}
        }
        Ok(())
    }
    let mut jobs = BTreeMap::new();
    collect(g, &g.root, tiles, 1, &mut jobs)?;
    let mut seconds = 0.;
    for ((bytes, write), count) in jobs {
        if count == 0 {
            continue;
        }
        let dir = tempfile::tempdir()?;
        let mut store = Store {
            input: dir.path().into(),
            output: dir.path().into(),
            ..Default::default()
        };
        let key = Key("sample".into(), "member".into(), Some(0));
        let sample = bytes.min(8 << 20);
        let data = vec![0; sample as usize];
        if !write {
            store.stage(key.clone(), data.clone());
            store.publish()?
        }
        let mut times = [0.; 2];
        for elapsed in &mut times {
            let start = Instant::now();
            if write {
                store.stage(key.clone(), data.clone());
                store.publish()?
            } else {
                std::hint::black_box(store.read(&key)?);
            }
            *elapsed = start.elapsed().as_secs_f64();
        }
        seconds +=
            times[0] + times[1] * (count as f64 * bytes.div_ceil(8 << 20).max(1) as f64 - 1.);
    }
    Ok(seconds)
}

#[test]
fn local_member_and_production_single_are_distinct() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let mut store = Store {
        input: dir.path().into(),
        output: dir.path().into(),
        ..Default::default()
    };
    let local = Key(String::new(), "a".into(), Some(0));
    let prod = Key("a".into(), "0".into(), None);
    store.stage(local.clone(), vec![1]);
    store.stage(prod.clone(), vec![2]);
    store.publish()?;
    assert_eq!(store.read(&local)?, [1]);
    assert_eq!(store.read(&prod)?, [2]);
    Ok(())
}

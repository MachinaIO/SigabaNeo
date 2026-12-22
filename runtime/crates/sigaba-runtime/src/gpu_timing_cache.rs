use std::{
    collections::HashMap,
    sync::{LazyLock, Mutex},
};
#[derive(Debug, Hash, PartialEq, Eq, Clone)]
pub struct ProbeKey {
    pub mapping: Vec<i32>,
    pub uuid: String,
    pub driver: i32,
    pub context: usize,
    pub native_build: String,
    pub region_dag: String,
    pub limits: Vec<u64>,
    pub kernels: Vec<String>,
}
static CACHE: LazyLock<Mutex<HashMap<ProbeKey, f64>>> = LazyLock::new(Default::default);
pub fn measure(key: ProbeKey, probe: impl FnOnce() -> crate::Result<f64>) -> crate::Result<f64> {
    if let Some(t) = CACHE.lock().unwrap().get(&key) {
        return Ok(*t);
    }
    let t = probe()?;
    CACHE.lock().unwrap().insert(key, t);
    Ok(t)
}
#[test]
fn isolation() {
    let mut k = ProbeKey {
        mapping: vec![0],
        uuid: "a".into(),
        driver: 1,
        context: 2,
        native_build: "x".into(),
        region_dag: "g".into(),
        limits: vec![1],
        kernels: vec![],
    };
    measure(k.clone(), || Ok(1.)).unwrap();
    assert_eq!(measure(k.clone(), || panic!()).unwrap(), 1.);
    k.context += 1;
    assert_eq!(measure(k, || Ok(2.)).unwrap(), 2.);
}

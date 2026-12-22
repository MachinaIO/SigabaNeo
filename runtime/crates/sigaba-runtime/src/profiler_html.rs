use std::collections::BTreeMap;
pub fn render(rows: &BTreeMap<String, f64>) -> String {
    let mut html = String::from(
        "<!doctype html><meta charset=utf-8><title>Node profile</title><style>body{font:16px system-ui;margin:3em}meter{width:45vw}td{padding:.4em}</style><h1>Node timings</h1><table><tr><th>Node</th><th>Seconds</th><th>Share</th></tr>",
    );
    let total = rows.values().sum::<f64>().max(f64::EPSILON);
    for (k, t) in rows {
        let name = k
            .replace('&', "&amp;")
            .replace('<', "&lt;")
            .replace('>', "&gt;");
        html += &format!(
            "<tr><td>{name}</td><td>{t:.9}</td><td><meter value='{}'></meter></td></tr>",
            t / total
        )
    }
    html + "</table>"
}

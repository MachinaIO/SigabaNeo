//! Standalone fixed-point sampler checks. Run from driver/ via ../run.sh.
use std::{env, error::Error, process::Command};

type Result<T> = std::result::Result<T, Box<dyn Error>>;

// These are the shared small / smallNoisy and calendar layouts from Practical/Params.lean.
// D is the total number of q digits. B is the LUT radix.
fn layout(profile: &str) -> Result<&'static str> {
    match profile {
        "small" | "smallNoisy" => Ok("fixed n=16 q=7 p=7 D=21 m_B=147 B=2 W=4"),
        "calendar" => Ok("fixed n=32768 q=15 p=15 D=30 m_B=295 B=16 W=256"),
        _ => Err("choose small, smallNoisy or calendar".into()),
    }
}

fn verify(output: &str, expected: &str) -> Result<()> {
    let mut records = output.lines().filter(|line| line.starts_with("fixed n="));
    if records.next() != Some(expected) || records.next().is_some() {
        return Err(format!("expected exactly one layout record matching {expected:?}").into());
    }
    Ok(())
}

fn main() -> Result<()> {
    let mut args = env::args().skip(1);
    let backend = args.next().ok_or("missing backend")?;
    let profile = args.next().ok_or("missing profile")?;
    let expected = layout(&profile)?;
    let profile = if profile == "smallNoisy" {
        "small"
    } else {
        &profile
    };
    let action = args.next().unwrap_or_else(|| "check".into());
    if !matches!(action.as_str(), "check" | "run") || args.next().is_some() {
        return Err("choose check or run".into());
    }

    let mut make = Command::new("make");
    make.current_dir("..");
    let binary = match backend.as_str() {
        "fixed" => {
            make.arg("build/preimage-check");
            "build/preimage-check".to_owned()
        }
        "fixed-cuda" => {
            let arch = env::var("ARCH").unwrap_or_else(|_| "sm_80".into());
            let suffix = arch.strip_prefix("sm_").ok_or("expected ARCH=sm_XX")?;
            if suffix.is_empty() || !suffix.bytes().all(|b| b.is_ascii_alphanumeric()) {
                return Err("expected ARCH=sm_XX".into());
            }
            make.arg(format!("ARCH={arch}")).arg("preimage-cuda");
            format!("build/preimage-{arch}")
        }
        _ => return Err("choose fixed or fixed-cuda".into()),
    };
    if !make.status()?.success() {
        return Err("sampler build failed".into());
    }
    let output = Command::new(format!("../{binary}"))
        .args([profile, &action])
        .stderr(std::process::Stdio::inherit())
        .output()?;
    let stdout = std::str::from_utf8(&output.stdout)?;
    print!("{stdout}");
    if !output.status.success() {
        return Err(format!("sampler failed with {}", output.status).into());
    }
    verify(stdout, expected)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn require_unique_matching_layout() {
        let small = layout("small").unwrap();
        assert_eq!(layout("smallNoisy").unwrap(), small);
        let calendar = layout("calendar").unwrap();
        assert!(verify(&format!("tables checked\n{small}\n"), small).is_ok());
        assert!(verify(calendar, calendar).is_ok());
        assert!(verify("", small).is_err());
        assert!(verify(small, calendar).is_err());
        assert!(verify(&format!("{small}\n{small}"), small).is_err());
        assert!(verify(&calendar.replace("p=15", "p=14"), calendar).is_err());
    }
}

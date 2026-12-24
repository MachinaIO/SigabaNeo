#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use sha2::{Digest, Sha256};
use sigaba_kernel_abi::SigabaX86Image;
use std::{fs, path::Path, process::Command};

#[test]
fn linked_entry_and_rip_relative_data() {
    let hw = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../hardware-verify");
    let tmp = tempfile::tempdir().unwrap();
    let assembled = Command::new("as")
        .current_dir(tmp.path())
        .args(["--64", "-o", "status.o"])
        .arg(hw.join("tests/Status.s"))
        .status()
        .unwrap();
    assert!(assembled.success());
    let linked = Command::new("ld")
        .current_dir(tmp.path())
        .args([
            "-shared",
            "-Bsymbolic",
            "-z",
            "defs",
            "-z",
            "max-page-size=4096",
            "--build-id=none",
            "-T",
        ])
        .arg(hw.join("x86-kernel.ld"))
        .args(["-o", "status.elf", "status.o"])
        .status()
        .unwrap();
    assert!(linked.success());
    let file = fs::read(tmp.path().join("status.elf")).unwrap();
    let hash = format!("{:x}", Sha256::digest(&file));
    let image = SigabaX86Image::load(&file, &hash).unwrap();
    // The trusted fixture reads a constant, stores it through R9, and returns zero.
    assert_eq!(unsafe { image.call(&[], &[], &[], &mut [], &[]) }, 1);
}

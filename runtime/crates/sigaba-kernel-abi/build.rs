fn main() {
    println!("cargo:rerun-if-env-changed=SIGABA_GPU_BACKEND");
    println!("cargo:rustc-check-cfg=cfg(hip)");
    if std::env::var_os("CARGO_FEATURE_GPU").is_none() {
        return;
    }
    println!("cargo:rerun-if-changed=../../gpu");
    let mut b = cc::Build::new();
    match std::env::var("SIGABA_GPU_BACKEND")
        .as_deref()
        .unwrap_or("cuda")
    {
        "cuda" => {
            b.cuda(true).cudart("shared").flag("-arch=sm_89");
            println!("cargo:rustc-link-search=/usr/local/cuda/lib64");
            println!("cargo:rustc-link-lib=cuda");
        }
        "hip" => {
            b.cpp(true)
                .compiler("hipcc")
                .define("SIGABA_GPU_BACKEND_HIP", None)
                .flag("-x")
                .flag("hip");
            println!("cargo:rustc-cfg=hip");
            println!("cargo:rustc-link-search=/opt/rocm/lib");
            println!("cargo:rustc-link-lib=amdhip64");
        }
        _ => panic!("unknown backend"),
    }
    for f in ["Runtime", "Control", "HipGraphSchedule"] {
        b.file(format!("../../gpu/src/{f}.cu"));
    }
    b.include("../../gpu/include")
        .std("c++17")
        .compile("sigaba_gpu");
}

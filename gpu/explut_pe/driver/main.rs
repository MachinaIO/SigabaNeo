use mxx_backends::poly::PolyParams;
use mxx_exponent_lut::api::StageStorage;
use mxx_pe::{
    BranchingProgram, PeClass, PeParameterRequest, PeParameters, decrypt, encrypt, keygen, setup,
};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let date = match args.first().map(String::as_str) {
        // The mxx backend always uses nonzero error. Retain the legacy alias.
        Some("smallNoisy" | "small") => false,
        Some("date") => true,
        _ => return Err("choose smallNoisy or date".into()),
    };
    let execute = match (args.get(1).map(String::as_str), args.len()) {
        (Some("run"), 2) => true,
        (None, 1) | (Some("check"), 2) => false,
        _ => return Err("choose check or run".into()),
    };
    let (program, x, rejected) = if date {
        (
            BranchingProgram::date_range((1, 15), (3, 15))?,
            [2, 29],
            [2, 30],
        )
    } else {
        // Equality to 01. The rejection state is absorbing.
        (
            BranchingProgram::new(
                PeClass::new(2, 2, 2, 2)?,
                vec![0, 1],
                vec![vec![0, 1, 1, 1], vec![1, 1, 0, 1]],
            )?,
            [0, 1],
            [1, 1],
        )
    };
    assert_eq!(program.evaluate(&x)?, 0);
    assert_eq!(program.evaluate(&rejected)?, 1);
    let request = PeParameterRequest {
        class: *program.class(),
        ring_dimension: if date { 32768 } else { 16 },
        crt_bits: if date { 24 } else { 30 },
        base_bits: if date { 12 } else { 10 },
        crt_depths: if date { 15..=15 } else { 4..=16 },
        trapdoor_sigma: 4.578,
        error_sigma: "3.19".parse()?,
        lut_radix: Some(if date { 16 } else { 2 }),
        compact_encodings: true,
        failure_exponent: Some(128),
        lattice_security_bits: None,
    };
    let (p, report) = PeParameters::select(&request)?;
    assert!(report.decrypts());
    let rings = p.rings()?;
    let q = p.level().moduli();
    let ext = p.compact_extension().ok_or("missing extension")?;
    assert_eq!(rings.len(), 2);
    assert_eq!(q.len(), ext.len());
    assert_eq!(p.compressed_anchor_width(), p.digits());
    let layout = (
        q.len(),
        p.digits(),
        p.anchor_columns(),
        p.class().lookup_width(),
        p.helper_automorphism_count()?,
        p.key_length(),
    );
    let expected = if date {
        (15, 30, 295, 256, 45, 774716)
    } else {
        (7, 21, 147, 4, 3, 1222)
    };
    assert_eq!(layout, expected);
    println!(
        "n={} q={q:?} p={ext:?} D={} m_B={} sigma={} helpers={} key_length={}",
        p.level().ring_dimension(),
        p.digits(),
        p.anchor_columns(),
        p.key_width(),
        p.helper_automorphism_count()?,
        p.key_length()
    );
    if !execute {
        return Ok(());
    }
    if std::env::var_os("MXX_EXPONENT_LUT_ESTIMATE_ONLY").is_some() {
        return Err("unset MXX_EXPONENT_LUT_ESTIMATE_ONLY for execution".into());
    }
    #[cfg(feature = "gpu")]
    let mut backend = {
        use mxx_backends::{
            GpuRuntime, backend::poly_gpu::gpu_backend, poly::dcrt::gpu::GpuDCRTPolyParams,
        };
        let levels = rings
            .into_iter()
            .map(|r| {
                GpuDCRTPolyParams::new(r.ring_dimension(), r.moduli().to_vec(), r.base_bits(), None)
            })
            .collect::<Vec<_>>();
        GpuRuntime::new(gpu_backend(levels)).expect("initialize CUDA runtime")
    };
    #[cfg(not(feature = "gpu"))]
    let mut backend =
        mxx_backends::authority::CpuExecution::new(mxx_backends::backend::poly::cpu_backend(rings));

    let dir = tempfile::tempdir()?;
    let mut store = if date {
        StageStorage::File(dir.path().to_owned())
    } else {
        StageStorage::Host
    }
    .open()?;
    eprintln!("Setup");
    let (pk, msk) = setup(&p, &mut backend, &mut store)?;
    eprintln!("KeyGen / EvalPK");
    let key = keygen(&pk, &msk, &program, &mut backend, &mut store)?;
    for &bit in if date {
        &[true][..]
    } else {
        &[false, true][..]
    } {
        eprintln!("Enc");
        let ct = encrypt(&pk, &x, bit, &mut backend, &mut store)?;
        eprintln!("Dec / EvalCT");
        assert_eq!(decrypt(&pk, &key, &ct, &mut backend, &mut store)?, bit);
        println!("Authorized round trip passed for {x:?}, message {bit}");
    }
    Ok(())
}

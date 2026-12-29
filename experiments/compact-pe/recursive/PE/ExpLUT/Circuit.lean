import PE.ExpLUT.Impl
import PE.ExpLUT.ImplRead
import PE.ExpLUT.Impl.LogHalf
import SigabaNeoDSL.Syntax.Circuit

/-!
# The ExpLUT implementation circuit

Predicate encryption from lookup tables over exponents (ePrint 2026/2539 §5.1, the scheme of
`PE.ExpLUT.Scheme`) for the problem `GrowingBranchingPE`, as an implementation circuit over the Components
of `PE.ExpLUT.Component`. The algorithms are `setup`, `enc`, `keyGen`, `dec` (the algorithms of
`PredicateEncryption`) and `Sim`, the attribute-hiding simulator, which outputs a uniform
ciphertext (`ctU`) whatever its input.

**Sizes.** Exactly the dimensions of `PE.ExpLUT.Dims` at the width `S` and the index `κ`
(`Arch.envD_*` in `PE.ExpLUT.Spec`): `b = ⌈log₂ 256 S⌉`, `W = 2^b`, `u = (b + 16)(κ + 1)`,
`E = b + 16 + 4⌈log₂ (κ + 1)⌉`, `N = 2^e` with `e = b + 1 + 2ℓ + ⌈log₂ (ℓ + 1)⌉`, `ℓ = ⌈log₂ (κ + 1)⌉`, `NW = N / W`, `K = 8 u E` (`q = 2^K − 1`), `m̄ = 3 N K + 408 u`,
the flooding width `2^fl`, `fl = 16 u`, and the key boxes `shB = 3 u E`, `bxB = 4 u E`.
The block transform of the CD products in `enc` uses `fb = 2^ℓ` blocks of `fm = fb fd` coefficients,
`fd = 2^(b + 1 + ⌈log₂ (ℓ + 1)⌉)`, the auxiliary degree `fa = 2 fm`, the period `fp = 2 fa`, the length
`ft = 2 fb`, the twiddle shift `fs = 2 fd` and `flg = ℓ + 1` halvings (`EncRun.Blocks.altPlan`).
The pointwise products use an inner transform of degree `gN = fa` with `gfb` blocks.
Only its temporary stripe uses stride `gfb`, so its physical twiddle shift is `gfa`. The named
size `S` is the problem's width: `explutCircuit S` replaces the placeholder `S := 1` of the syntax
by the constant `S`, and every other size refers to it by name. The circuit has no `parallel` node,
so its validity never needs the value of `S` (`explut_valid`).

**Words.** Every algorithm receives `encodeTuple (given :: args)` and returns `encodeTuple outs`
(`SigabaNeo.Impl.run`). Inputs are read with their length (an input port with a length region)
in key generation and decryption. ReadFrame checks fixed widths directly. After those
reads, a snapshot copy and a frame of W*b arbitrary bits align the table and the
optional ciphertext. Field now parses just the dummy frame and the table. Encryption reads the fixed-length
canonical frames directly, skipping the marker bits. Ring elements are `N` coefficients of `K` bits,
big-endian, in the orders of `PE.ExpLUT.Words`:

* `mpk` (`P` ring elements): `B` (`2 × (m̄ + K)`), `H_k` (`k = 2t` is `g_t`, `k = 2t + 1` is
  `g_t⁻¹`, each `2 × 2K`), `a_t` (`2K` each), `A₀` (`2 × 2K`), `A^in_t`, `A^aut_t` (each the
  tensor `(a, j, r, i, c)` of the digit matrices `A_{(r, j, i)}[a, c]`, `16 K³`), `d` (`2`);
* `msk`: `mpk`, then `T` (`m̄ × K`, row-major);
* `ct` (`Cc` ring elements): `b`, `h_k`, `c^aut_t`, the bottom rows `cinBot_t`, `c^in_t` (each
  digit encoding tensor in the order `(j, r, i, c)`, `8 K³`), `c₀`, `c_m`;
* `sk`: `mpk`, then the key `k_F` in the order of its columns: for each `i < W` the block `β_i`
  (`m̄` short coordinates, then the `K` gadget coordinates), then `η_{i,k}` for `i < W`, `k < 2b`
  (`2K` each), then the last `2K` columns.

**Key generation** reads `msk` and the predicate, evaluates `A_F = EvalPK(F, mpk)` and draws one
try of box rejection (`keyLaw` of `PE.ExpLUT.KeyGen` with the real trapdoor): a proposal `p` from
the big box, `z = G⁻¹(d₁ δ₁ − M_F (p, 0))`, `x = p − T z`; it returns `(mpk, assemble x z)` if `x`
is in the small box and `(mpk, 0)` otherwise (the zero key, `keyOfOutput none`). A predicate
word that is not the table word of a program (or an index `κ = 0`) gives the empty key: the
output `encodeTuple [[]]`.

**Decryption** evaluates `c_F` and `A_F` and returns the bit `decodeBit (c_m − d₂ − (y_F − κ_F) k_Fᵀ)`
(`decrypt`); a malformed input (a key or ciphertext of the wrong length, or a predicate word that
is not a table word) gives the bit `0`.
-/

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo.Circuit

/-- The circuit, with the placeholder `S := 1` for the width. -/
noncomputable def explutRaw : Implementation := circuit "ExpLUT"
  sizes
    S := 1
    b := ⌈log₂ (S * 256)⌉
    W := 2 ^ b
    u := (b + 16) * (κ + 1)
    e := b + 1 + 2 * ⌈log₂ (κ + 1)⌉ + ⌈log₂ (⌈log₂ (κ + 1)⌉ + 1)⌉
    N := 2 ^ e
    NW := 2 ^ (1 + 2 * ⌈log₂ (κ + 1)⌉ + ⌈log₂ (⌈log₂ (κ + 1)⌉ + 1)⌉)
    K := 8 * (u * (b + 16 + 4 * ⌈log₂ (κ + 1)⌉))
    mb := 3 * (N * K) + 408 * u
    fl := 16 * u
    shB := 3 * (u * (b + 16 + 4 * ⌈log₂ (κ + 1)⌉))
    bxB := 4 * (u * (b + 16 + 4 * ⌈log₂ (κ + 1)⌉))
    eta := 16
    C2 := 2 * K
    M4 := 4 * K
    G4 := 4 * K * K
    AD := 16 * K * K * K
    CD := 8 * K * K * K
    J2 := 2 * b
    BC := mb + K
    oH := 2 * BC
    oa := oH + J2 * M4
    oA0 := oa + κ * C2
    oAin := oA0 + M4
    oAaut := oAin + κ * AD
    od := oAaut + b * AD
    P := od + 2
    Tn := mb * K
    ch := BC
    cca := ch + J2 * C2
    ccb := cca + b * CD
    cci := ccb + κ * C2
    cc0 := cci + κ * CD
    ccm := cc0 + C2
    Cc := ccm + 1
    kE := W * BC
    kL := kE + W * J2 * C2
    KC := kL + C2
    RB := N * K
    Lmpk := P * RB
    LT := Tn * RB
    Lmsk := Lmpk + LT
    Lct := Cc * RB
    Lkey := KC * RB
    Lsk := Lmpk + Lkey
    Lg := 4 * κ + 3
    Lx := 8 * κ
    Lt := κ * W * b + W
    Ein := 2 * Lg + 2 * Lmpk + 2 * Lx + 7
    Kin := 2 * Lg + 2 * Lmsk + 2 * Lt + 4
    Din := 2 * Lg + 2 * Lsk + 2 * Lt + 2 * Lct + 5
    Wl := ⌈log₂ (Ein + Kin + Din)⌉ + 1
    fb := 2 ^ ⌈log₂ (κ + 1)⌉
    fd := 2 ^ (b + 1 + ⌈log₂ (⌈log₂ (κ + 1)⌉ + 1)⌉)
    fm := fb * fd
    fa := 2 * fm
    fp := 2 * fa
    ft := 2 * fb
    fs := 2 * fd
    flg := ⌈log₂ (κ + 1)⌉ + 1
    gK := K
    gN := fa
    gfb := 2 ^ ⌈log₂ flg⌉
    gfm := fb * 2 ^ (b + 2)
    gfa := 2 * gfm
    gfp := 2 * gfa
    gft := 2 * gfb
    gflg := ⌈log₂ flg⌉ + 1
  buffers
    sin : 1
    sout : 2 * Lmpk + 2 * Lmsk + 2 × 1
    ein : Ein × 1
    eout : 2 * Lct + 1 × 1
    kin : Kin × 1
    kout : 2 * Lsk + 1 × 1
    din : Din × 1
    dout : 3 × 1
    xlen klen dlen klo flen : Wl
    fok tok vok bok zbit mu : 1
    wM : Lmsk × 1
    wS : Lsk × 1
    wC : Lct × 1
    wT : Lt × 1
    wX : Lx × 1
    wU : 1
    xb : κ × 8
    tab : κ * W × b
    mode : κ × 1
    mpk : P * N × K
    tr : Tn * N × K
    ct : Cc * N × K
    key : KC * N × K
    one r1 acc : N × K
    e10 e01 sv sw : 2 * N × K
    g0 g1 x1 x2 x3 g2 ck ccur : C2 * N × K
    Acur Ak Mid Gc Cm aG tA : M4 * N × K
    zero : (M4 + W) * N × K
    VA VM VC VG : G4 * N × K
    big big2 : CD * N × K
    Ar : W * M4 * N × K
    cr : W * C2 * N × K
    coef yk gk tg : W * N × K
    zk : W * K * N × K
    sB : BC * N × K
    sT : Tn * N × K
  subcircuit AutPK⟨t j⟩()
    Ak ← Aut.tm⟨M4, N, K, W, 2 ^ t, 0⟩(Ar[j * M4 * N])
    loop gc < C2
      loop gr < 2
        VA[(gc * C2 + gr * K) * N] ← GDec.tm⟨1, N, K⟩(Ak[(gr * C2 + gc) * N])
    loop row < M4
      Mid[row * N] ← RSub.tm⟨1, N, K⟩(Mid[row * N], Mid[row * N])
      loop col < G4
        Ak ← VecMat.tm⟨1, 1, N, K⟩(mpk[(oAaut + t * AD + row * G4 + col) * N], VA[col * N])
        Mid[row * N] ← RAdd.tm⟨1, N, K⟩(Mid[row * N], Ak)
    loop gc < C2
      loop gr < 2
        VM[(gc * C2 + gr * K) * N] ← GDec.tm⟨1, N, K⟩(Mid[(gr * C2 + gc) * N])
    loop row < 2
      loop k < C2
        Ar[((2 ^ t + j) * M4 + row * C2 + k) * N] ← RSub.tm⟨1, N, K⟩(Ar[((2 ^ t + j) * M4 + row * C2 + k) * N], Ar[((2 ^ t + j) * M4 + row * C2 + k) * N])
        loop col < C2
          Ak ← VecMat.tm⟨1, 1, N, K⟩(mpk[(oH + 2 * t * M4 + row * C2 + col) * N], VM[(k * C2 + col) * N])
          Ar[((2 ^ t + j) * M4 + row * C2 + k) * N] ← RAdd.tm⟨1, N, K⟩(Ar[((2 ^ t + j) * M4 + row * C2 + k) * N], Ak)
  subcircuit AutPKS⟨t j⟩()
    Ak ← Aut.tm⟨M4, N, K, W, 2 ^ t, 0⟩(Ar[j * M4 * N])
    loop gc < C2
      loop gr < 2
        VA[(gc * C2 + gr * K) * N] ← GDec.tm⟨1, N, K⟩(Ak[(gr * C2 + gc) * N])
    -- VA has binary digits: one ShortMul per coefficient pair into the 2N buckets Ak[0, 2N),
    -- reduced modulo X^N + 1 into the output ring (`shortRows`).
    loop row < M4
      loop zi < 2 * N
        Ak[zi] ← WordSub.tm⟨K⟩(Ak[zi], Ak[zi])
      loop col < G4
        loop ci < N
          loop cj < N
            Ak[2 * N] ← ShortMul.tm⟨K⟩(VA[col * N + ci], mpk[(oAaut + t * AD + row * G4 + col) * N + cj])
            Ak[ci + cj] ← WordAdd.tm⟨K⟩(Ak[ci + cj], Ak[2 * N])
      loop zi < N
        Mid[row * N + zi] ← WordSub.tm⟨K⟩(Ak[zi], Ak[N + zi])
    loop gc < C2
      loop gr < 2
        VM[(gc * C2 + gr * K) * N] ← GDec.tm⟨1, N, K⟩(Mid[(gr * C2 + gc) * N])
    loop row < 2
      loop k < C2
        Ar[((2 ^ t + j) * M4 + row * C2 + k) * N] ← RSub.tm⟨1, N, K⟩(Ar[((2 ^ t + j) * M4 + row * C2 + k) * N], Ar[((2 ^ t + j) * M4 + row * C2 + k) * N])
        loop col < C2
          Ak ← VecMat.tm⟨1, 1, N, K⟩(mpk[(oH + 2 * t * M4 + row * C2 + col) * N], VM[(k * C2 + col) * N])
          Ar[((2 ^ t + j) * M4 + row * C2 + k) * N] ← RAdd.tm⟨1, N, K⟩(Ar[((2 ^ t + j) * M4 + row * C2 + k) * N], Ak)
  -- The rounds of keyGen: AutPK with the digit products of Mid as short schoolbook products.
  subcircuit AutPKK⟨t j⟩()
    Ak ← Aut.tm⟨M4, N, K, W, 2 ^ t, 0⟩(Ar[j * M4 * N])
    loop gc < C2
      loop gr < 2
        VA[(gc * C2 + gr * K) * N] ← GDec.tm⟨1, N, K⟩(Ak[(gr * C2 + gc) * N])
    loop row < M4
      Mid[row * N] ← RSub.tm⟨1, N, K⟩(Mid[row * N], Mid[row * N])
      loop col < G4
        loop zi < 2 * N
          Ak[N + zi] ← WordSub.tm⟨K⟩(Ak[N + zi], Ak[N + zi])
        loop ci < N
          loop cj < N
            Ak[3 * N] ← ShortMul.tm⟨K⟩(VA[col * N + ci], mpk[(oAaut + t * AD + row * G4 + col) * N + cj])
            Ak[N + ci + cj] ← WordAdd.tm⟨K⟩(Ak[N + ci + cj], Ak[3 * N])
        loop zi < N
          Ak[zi] ← WordSub.tm⟨K⟩(Ak[N + zi], Ak[2 * N + zi])
        Mid[row * N] ← RAdd.tm⟨1, N, K⟩(Mid[row * N], Ak)
    loop gc < C2
      loop gr < 2
        VM[(gc * C2 + gr * K) * N] ← GDec.tm⟨1, N, K⟩(Mid[(gr * C2 + gc) * N])
    loop row < 2
      loop k < C2
        Ar[((2 ^ t + j) * M4 + row * C2 + k) * N] ← RSub.tm⟨1, N, K⟩(Ar[((2 ^ t + j) * M4 + row * C2 + k) * N], Ar[((2 ^ t + j) * M4 + row * C2 + k) * N])
        loop col < C2
          Ak ← VecMat.tm⟨1, 1, N, K⟩(mpk[(oH + 2 * t * M4 + row * C2 + col) * N], VM[(k * C2 + col) * N])
          Ar[((2 ^ t + j) * M4 + row * C2 + k) * N] ← RAdd.tm⟨1, N, K⟩(Ar[((2 ^ t + j) * M4 + row * C2 + k) * N], Ak)
  subcircuit AutCT⟨t j⟩()
    loop row < C2
      x1[row * N] ← RSub.tm⟨1, N, K⟩(x1[row * N], x1[row * N])
      loop col < C2
        Ak ← VecMat.tm⟨1, 1, N, K⟩(VM[(row * C2 + col) * N], ct[(ch + 2 * t * C2 + col) * N])
        x1[row * N] ← RAdd.tm⟨1, N, K⟩(x1[row * N], Ak)
    Gc ← Aut.tm⟨M4, N, K, W, 2 ^ t, 0⟩(mpk[(oH + (2 * t + 1) * M4) * N])
    g2 ← Aut.tm⟨C2, N, K, W, 2 ^ t, 0⟩(ct[(ch + (2 * t + 1) * C2) * N])
    Gc[C2 * N] ← RSub.tm⟨C2, N, K⟩(Gc[C2 * N], g2)
    ck ← Aut.tm⟨C2, N, K, W, 2 ^ t, 0⟩(cr[j * C2 * N])
    loop row < C2
      loop zi < 2 * N
        Ak[zi] ← WordSub.tm⟨K⟩(Ak[zi], Ak[zi])
      loop col < G4
        loop ci < N
          loop cj < N
            Ak[2 * N] ← ShortMul.tm⟨K⟩(VA[col * N + ci], ct[(cca + t * CD + row * G4 + col) * N + cj])
            Ak[ci + cj] ← WordAdd.tm⟨K⟩(Ak[ci + cj], Ak[2 * N])
      loop zi < N
        x2[row * N + zi] ← WordSub.tm⟨K⟩(Ak[zi], Ak[N + zi])
    loop gc < C2
      loop gr < 2
        VC[(gc * C2 + gr * K) * N] ← GDec.tm⟨1, N, K⟩(Gc[(gr * C2 + gc) * N])
    loop row < C2
      x3[row * N] ← RSub.tm⟨1, N, K⟩(x3[row * N], x3[row * N])
      loop col < C2
        Ak ← VecMat.tm⟨1, 1, N, K⟩(VC[(row * C2 + col) * N], ck[col * N])
        x3[row * N] ← RAdd.tm⟨1, N, K⟩(x3[row * N], Ak)
    x2 ← RAdd.tm⟨C2, N, K⟩(x2, x3)
    cr[(2 ^ t + j) * C2 * N] ← RAdd.tm⟨C2, N, K⟩(x1, x2)
  subcircuit LutPK⟨j⟩()
    aG ← ScaleG.tm⟨1, N, K⟩(coef[j * N], e10)
    aG[C2 * N] ← ScaleG.tm⟨1, N, K⟩(coef[j * N], e01)
    loop gc < C2
      loop gr < 2
        VG[(gc * C2 + gr * K) * N] ← GDec.tm⟨1, N, K⟩(aG[(gr * C2 + gc) * N])
    loop row < 2
      loop k < C2
        tA[(row * C2 + k) * N] ← RSub.tm⟨1, N, K⟩(tA[(row * C2 + k) * N], tA[(row * C2 + k) * N])
        loop col < C2
          Ak ← VecMat.tm⟨1, 1, N, K⟩(Ar[(j * M4 + row * C2 + col) * N], VG[(k * C2 + col) * N])
          tA[(row * C2 + k) * N] ← RAdd.tm⟨1, N, K⟩(tA[(row * C2 + k) * N], Ak)
    Acur ← RAdd.tm⟨M4, N, K⟩(Acur, tA)
  subcircuit LutCT⟨j⟩()
    loop row < C2
      x1[row * N] ← RSub.tm⟨1, N, K⟩(x1[row * N], x1[row * N])
      loop col < C2
        Ak ← VecMat.tm⟨1, 1, N, K⟩(VG[(row * C2 + col) * N], cr[(j * C2 + col) * N])
        x1[row * N] ← RAdd.tm⟨1, N, K⟩(x1[row * N], Ak)
    ccur ← RAdd.tm⟨C2, N, K⟩(ccur, x1)
  subcircuit StepPK⟨i⟩()
    loop gc < C2
      loop gr < 2
        VA[(gc * C2 + gr * K) * N] ← GDec.tm⟨1, N, K⟩(Acur[(gr * C2 + gc) * N])
    -- VA holds binary digits: each product with a digit ring is a short schoolbook product
    -- (ShortMul into 2N buckets Ak[N, 3N), product slot Ak[3N], folded into Ak[0, N)).
    loop row < M4
      Ar[row * N] ← RSub.tm⟨1, N, K⟩(Ar[row * N], Ar[row * N])
      loop col < G4
        loop zi < 2 * N
          Ak[N + zi] ← WordSub.tm⟨K⟩(Ak[N + zi], Ak[N + zi])
        loop ci < N
          loop cj < N
            Ak[3 * N] ← ShortMul.tm⟨K⟩(VA[col * N + ci], mpk[(oAin + i * AD + row * G4 + col) * N + cj])
            Ak[N + ci + cj] ← WordAdd.tm⟨K⟩(Ak[N + ci + cj], Ak[3 * N])
        loop zi < N
          Ak[zi] ← WordSub.tm⟨K⟩(Ak[N + zi], Ak[2 * N + zi])
        Ar[row * N] ← RAdd.tm⟨1, N, K⟩(Ar[row * N], Ak)
    coef ← LutCoefs.tm⟨N, K, b, b⟩(tab[i * W], mode[i])
    loop t < b
      loop j < 2 ^ t
        AutPKK⟨t, j⟩()
    Acur[0 +: M4 * N] ← zero[0 +: M4 * N]
    loop j < W
      LutPK⟨j⟩()
  subcircuit StepCT⟨i⟩()
    loop gc < C2
      loop gr < 2
        VA[(gc * C2 + gr * K) * N] ← GDec.tm⟨1, N, K⟩(Acur[(gr * C2 + gc) * N])
    -- VA has binary digits: the products by VA are short (`shortRows`).
    loop row < M4
      loop zi < 2 * N
        Ak[zi] ← WordSub.tm⟨K⟩(Ak[zi], Ak[zi])
      loop col < G4
        loop ci < N
          loop cj < N
            Ak[2 * N] ← ShortMul.tm⟨K⟩(VA[col * N + ci], mpk[(oAin + i * AD + row * G4 + col) * N + cj])
            Ak[ci + cj] ← WordAdd.tm⟨K⟩(Ak[ci + cj], Ak[2 * N])
      loop zi < N
        Ar[row * N + zi] ← WordSub.tm⟨K⟩(Ak[zi], Ak[N + zi])
    Cm[0 +: C2 * N] ← mpk[(oa + i * C2) * N +: C2 * N]
    Cm[C2 * N +: C2 * N] ← ct[(ccb + i * C2) * N +: C2 * N]
    loop row < C2
      loop zi < 2 * N
        Ak[zi] ← WordSub.tm⟨K⟩(Ak[zi], Ak[zi])
      loop col < G4
        loop ci < N
          loop cj < N
            Ak[2 * N] ← ShortMul.tm⟨K⟩(VA[col * N + ci], ct[(cci + i * CD + row * G4 + col) * N + cj])
            Ak[ci + cj] ← WordAdd.tm⟨K⟩(Ak[ci + cj], Ak[2 * N])
      loop zi < N
        x2[row * N + zi] ← WordSub.tm⟨K⟩(Ak[zi], Ak[N + zi])
    loop gc < C2
      loop gr < 2
        VC[(gc * C2 + gr * K) * N] ← GDec.tm⟨1, N, K⟩(Cm[(gr * C2 + gc) * N])
    loop row < C2
      x3[row * N] ← RSub.tm⟨1, N, K⟩(x3[row * N], x3[row * N])
      loop col < C2
        Ak ← VecMat.tm⟨1, 1, N, K⟩(VC[(row * C2 + col) * N], ccur[col * N])
        x3[row * N] ← RAdd.tm⟨1, N, K⟩(x3[row * N], Ak)
    cr ← RAdd.tm⟨C2, N, K⟩(x2, x3)
    coef ← LutCoefs.tm⟨N, K, b, b⟩(tab[i * W], mode[i])
    loop t < b
      loop j < 2 ^ t
        AutPKS⟨t, j⟩()
        AutCT⟨t, j⟩()
    Acur[0 +: M4 * N] ← zero[0 +: M4 * N]
    ccur[0 +: C2 * N] ← zero[0 +: C2 * N]
    loop j < W
      LutPK⟨j⟩()
      LutCT⟨j⟩()
  algorithm setup (sin) → (sout)
    -- Draw uniform blocks in coefficient order. Each trapdoor ring starts at zero,
    -- so only its constant coefficient needs a write.
    loop tile < mb * N
      mpk[tile] ← SampleU.tm⟨1, 1, K⟩()
    loop tile < Tn
      tr[tile * N] ← SampleBit.tm⟨1, 1, K⟩()
    loop tile < BC * N
      mpk[BC * N + tile] ← SampleU.tm⟨1, 1, K⟩()
    loop tile < (J2 * M4) * N
      mpk[oH * N + tile] ← SampleU.tm⟨1, 1, K⟩()
    loop tile < (κ * C2) * N
      mpk[oa * N + tile] ← SampleU.tm⟨1, 1, K⟩()
    loop tile < M4 * N
      mpk[oA0 * N + tile] ← SampleU.tm⟨1, 1, K⟩()
    loop tile < (κ * AD) * N
      mpk[oAin * N + tile] ← SampleU.tm⟨1, 1, K⟩()
    loop tile < (b * AD) * N
      mpk[oAaut * N + tile] ← SampleU.tm⟨1, 1, K⟩()
    loop tile < 2 * N
      mpk[od * N + tile] ← SampleU.tm⟨1, 1, K⟩()
    -- Only the constant coefficient of each gadget entry is nonzero.
    -- The last doubling uses the first word of the zero half, then restores it.
    g0 ← Const.tm⟨K, 1⟩()
    loop j < K
      g0[N + j * N] ← WordAdd.tm⟨K⟩(g0[j * N], g0[j * N])
    g0[K * N] ← Const.tm⟨K, 0⟩()
    -- T has bit coefficients: Ā T coefficient by coefficient, ShortMul of a bit into 2N buckets
    -- of x1 (slot x1[K * N + 2 * N]), folded into ring j, then the scratch is cleared.
    loop j < K
      loop k < mb
        loop ci < N
          loop cj < N
            x1[K * N + 2 * N] ← ShortMul.tm⟨K⟩(tr[(k * K + j) * N + ci], mpk[k * N + cj])
            x1[K * N + ci + cj] ← WordAdd.tm⟨K⟩(x1[K * N + ci + cj], x1[K * N + 2 * N])
      loop zi < N
        x1[j * N + zi] ← WordSub.tm⟨K⟩(x1[K * N + zi], x1[K * N + N + zi])
      loop zi < 2 * N + 1
        x1[K * N + zi] ← WordSub.tm⟨K⟩(x1[K * N + zi], x1[K * N + zi])
    mpk[mb * N] ← RSub.tm⟨K, N, K⟩(g0, x1)
    wM ← Unpack.tm⟨P * N, K⟩(mpk)
    wM[Lmpk] ← Unpack.tm⟨Tn * N, K⟩(tr)
    sout ← Frame.tm⟨Lmpk⟩(wM)
    sout[2 * Lmpk + 1] ← Frame.tm⟨Lmsk⟩(wM)
  algorithm enc (ein xlen) → (eout)
    loop j < Lmpk
      wM[j] ← ein[2 * Lg + 2 + 2 * j]
    mpk ← Pack.tm⟨P * N, K⟩(wM)
    loop j < Lx
      wX[j] ← ein[2 * Lg + 2 * Lmpk + 3 + 2 * j]
    xb ← Pack.tm⟨κ, 8⟩(wX)
    mu ← ein[2 * Lg + 2 * Lmpk + 2 * Lx + 4]
    one ← MonoMul.tm⟨N, K, 1, 0⟩(zbit)
    sv ← SampleCBD.tm⟨1, N, K, eta⟩()
    sv[N +: N] ← one[0 +: N]
    loop tile < BC
      loop ci < N
        ct[tile * N + ci] ← SampleCBD.tm⟨1, 1, K, eta⟩()
    loop tile < J2 * C2
      loop ci < N
        ct[(ch + tile) * N + ci] ← SampleCBD.tm⟨1, 1, K, eta⟩()
    loop tile < b * CD
      loop ci < N
        ct[(cca + tile) * N + ci] ← SampleFlood.tm⟨1, 1, K, fl⟩()
    loop tile < κ * C2
      loop ci < N
        ct[(ccb + tile) * N + ci] ← SampleFlood.tm⟨1, 1, K, fl⟩()
    loop tile < κ * CD
      loop ci < N
        ct[(cci + tile) * N + ci] ← SampleFlood.tm⟨1, 1, K, fl⟩()
    loop tile < C2
      loop ci < N
        ct[(cc0 + tile) * N + ci] ← SampleFlood.tm⟨1, 1, K, fl⟩()
    ct[ccm * N] ← SampleCBD.tm⟨1, N, K, eta⟩()
    -- The second component of sv is one. Use x1 for the two convolution halves and the scalar product.
    loop col < BC
      loop half < 2
        loop zi < N
          x1[half * N + zi] ← WordSub.tm⟨K⟩(x1[half * N + zi], x1[half * N + zi])
      loop ci < N
        loop cj < N
          x1[2 * N] ← ShortMul.tm⟨K⟩(sv[ci], mpk[col * N + cj])
          x1[ci + cj] ← WordAdd.tm⟨K⟩(x1[ci + cj], x1[2 * N])
      loop zi < N
        sB[col * N + zi] ← WordSub.tm⟨K⟩(x1[zi], x1[N + zi])
      loop zi < N
        sB[col * N + zi] ← WordAdd.tm⟨K⟩(sB[col * N + zi], mpk[(BC + col) * N + zi])
    loop col < BC
      loop zi < N
        ct[col * N + zi] ← WordAdd.tm⟨K⟩(sB[col * N + zi], ct[col * N + zi])
    loop t < b
      sw ← Aut.tm⟨1, N, K, W, 2 ^ t, 0⟩(sv)
      sw[N +: N] ← one[0 +: N]
      x1[0 +: 2 * N] ← sw[0 +: 2 * N]
      loop r < 2
        loop i < K
          g2[(r * K + i) * N +: N] ← x1[r * N +: N]
          x1[r * N] ← RAdd.tm⟨1, N, K⟩(x1[r * N], x1[r * N])
      loop col < C2
        loop half < 2
          loop zi < N
            x1[half * N + zi] ← WordSub.tm⟨K⟩(x1[half * N + zi], x1[half * N + zi])
        loop ci < N
          loop cj < N
            x1[2 * N] ← ShortMul.tm⟨K⟩(sv[ci], mpk[(oH + 2 * t * M4 + col) * N + cj])
            x1[ci + cj] ← WordAdd.tm⟨K⟩(x1[ci + cj], x1[2 * N])
        loop zi < N
          big[col * N + zi] ← WordSub.tm⟨K⟩(x1[zi], x1[N + zi])
        loop zi < N
          big[col * N + zi] ← WordAdd.tm⟨K⟩(big[col * N + zi], mpk[(oH + 2 * t * M4 + C2 + col) * N + zi])
      x1 ← RSub.tm⟨C2, N, K⟩(big, g2)
      ct[(ch + 2 * t * C2) * N] ← RAdd.tm⟨C2, N, K⟩(x1, ct[(ch + 2 * t * C2) * N])
      sw ← Aut.tm⟨1, N, K, W, 2 ^ t, 1⟩(sv)
      sw[N +: N] ← one[0 +: N]
      x1[0 +: 2 * N] ← sw[0 +: 2 * N]
      loop r < 2
        loop i < K
          g2[(r * K + i) * N +: N] ← x1[r * N +: N]
          x1[r * N] ← RAdd.tm⟨1, N, K⟩(x1[r * N], x1[r * N])
      loop col < C2
        loop half < 2
          loop zi < N
            x1[half * N + zi] ← WordSub.tm⟨K⟩(x1[half * N + zi], x1[half * N + zi])
        loop ci < N
          loop cj < N
            x1[2 * N] ← ShortMul.tm⟨K⟩(sv[ci], mpk[(oH + M4 + 2 * t * M4 + col) * N + cj])
            x1[ci + cj] ← WordAdd.tm⟨K⟩(x1[ci + cj], x1[2 * N])
        loop zi < N
          big[col * N + zi] ← WordSub.tm⟨K⟩(x1[zi], x1[N + zi])
        loop zi < N
          big[col * N + zi] ← WordAdd.tm⟨K⟩(big[col * N + zi], mpk[(oH + M4 + 2 * t * M4 + C2 + col) * N + zi])
      x1 ← RSub.tm⟨C2, N, K⟩(big, g2)
      ct[(ch + (2 * t + 1) * C2) * N] ← RAdd.tm⟨C2, N, K⟩(x1, ct[(ch + (2 * t + 1) * C2) * N])
    loop t < b
      sw ← Aut.tm⟨1, N, K, W, 2 ^ t, 0⟩(sv)
      sw[N +: N] ← one[0 +: N]
      -- σ_{g^{2^t}} per ring: copy, then 2^t rounds of σ_g, g = 1 + 2 NW. Coefficient
      -- h W + r goes to h W + r (1 + 2 NW) < 3N in big2; folding with + − + gives σ_g.
      loop col < M4
        Gc[col * N +: N] ← mpk[(oH + (2 * t + 1) * M4 + col) * N +: N]
        loop it < 2 ^ t
          loop half < 3
            loop zi < N
              big2[half * N + zi] ← WordSub.tm⟨K⟩(big2[half * N + zi], big2[half * N + zi])
          loop r < W
            loop h < NW
              big2[h * W + r * (1 + 2 * NW)] ← WordAdd.tm⟨K⟩(big2[h * W + r * (1 + 2 * NW)], Gc[col * N + h * W + r])
          loop zi < N
            Gc[col * N + zi] ← WordSub.tm⟨K⟩(big2[zi], big2[N + zi])
          loop zi < N
            Gc[col * N + zi] ← WordAdd.tm⟨K⟩(Gc[col * N + zi], big2[2 * N + zi])
      loop col < C2
        x1[col * N +: N] ← ct[(ch + (2 * t + 1) * C2 + col) * N +: N]
        loop it < 2 ^ t
          loop half < 3
            loop zi < N
              big2[half * N + zi] ← WordSub.tm⟨K⟩(big2[half * N + zi], big2[half * N + zi])
          loop r < W
            loop h < NW
              big2[h * W + r * (1 + 2 * NW)] ← WordAdd.tm⟨K⟩(big2[h * W + r * (1 + 2 * NW)], x1[col * N + h * W + r])
          loop zi < N
            x1[col * N + zi] ← WordSub.tm⟨K⟩(big2[zi], big2[N + zi])
          loop zi < N
            x1[col * N + zi] ← WordAdd.tm⟨K⟩(x1[col * N + zi], big2[2 * N + zi])
      Gc[C2 * N] ← RSub.tm⟨C2, N, K⟩(Gc[C2 * N], x1)
      loop j < C2
        loop r < 2
          loop ci < N
            x1 ← GDec.tm⟨1, 1, K⟩(Gc[(r * C2 + j) * N + ci])
            loop i < K
              VA[(j * C2 + r * K + i) * N + ci] ← x1[i]
      loop col < CD
        loop half < 2
          loop zi < N
            x1[half * N + zi] ← WordSub.tm⟨K⟩(x1[half * N + zi], x1[half * N + zi])
        loop ci < N
          loop cj < N
            x1[2 * N] ← ShortMul.tm⟨K⟩(sw[ci], mpk[(oAaut + t * AD + col) * N + cj])
            x1[ci + cj] ← WordAdd.tm⟨K⟩(x1[ci + cj], x1[2 * N])
        loop zi < N
          big[col * N + zi] ← WordSub.tm⟨K⟩(x1[zi], x1[N + zi])
        loop zi < N
          big[col * N + zi] ← WordAdd.tm⟨K⟩(big[col * N + zi], mpk[(oAaut + CD + t * AD + col) * N + zi])
      x1[0 +: 2 * N] ← sw[0 +: 2 * N]
      loop r < 2
        loop i < K
          g2[(r * K + i) * N +: N] ← x1[r * N +: N]
          x1[r * N] ← RAdd.tm⟨1, N, K⟩(x1[r * N], x1[r * N])
      loop j < G4
        loop col < C2
          loop half < 2
            loop zi < N
              x1[half * N + zi] ← WordSub.tm⟨K⟩(x1[half * N + zi], x1[half * N + zi])
          loop ci < N
            loop cj < N
              x1[2 * N] ← ShortMul.tm⟨K⟩(VA[j * N + ci], g2[col * N + cj])
              x1[ci + cj] ← WordAdd.tm⟨K⟩(x1[ci + cj], x1[2 * N])
          loop zi < N
            big2[(j * C2 + col) * N + zi] ← WordSub.tm⟨K⟩(x1[zi], x1[N + zi])
      loop col < CD
        loop zi < N
          big[col * N + zi] ← WordSub.tm⟨K⟩(big[col * N + zi], big2[col * N + zi])
      loop col < CD
        loop zi < N
          ct[(cca + t * CD + col) * N + zi] ← WordAdd.tm⟨K⟩(big[col * N + zi], ct[(cca + t * CD + col) * N + zi])
    loop t < κ
      r1 ← MonoMul.tm⟨N, K, 8, S⟩(xb[t])
      -- The seed (s r1, r1): one ordinary product folded in place, then a copy of r1.
      loop half < 2
        loop zi < N
          x1[half * N + zi] ← WordSub.tm⟨K⟩(x1[half * N + zi], x1[half * N + zi])
      loop ci < N
        loop cj < N
          x1[2 * N] ← ShortMul.tm⟨K⟩(sv[ci], r1[cj])
          x1[ci + cj] ← WordAdd.tm⟨K⟩(x1[ci + cj], x1[2 * N])
      loop zi < N
        x1[zi] ← WordSub.tm⟨K⟩(x1[zi], x1[N + zi])
      x1[N +: N] ← r1[0 +: N]
      loop r < 2
        loop i < K
          g2[(r * K + i) * N +: N] ← x1[r * N +: N]
          x1[r * N] ← RAdd.tm⟨1, N, K⟩(x1[r * N], x1[r * N])
      loop col < C2
        loop half < 2
          loop zi < N
            x1[half * N + zi] ← WordSub.tm⟨K⟩(x1[half * N + zi], x1[half * N + zi])
        loop ci < N
          loop cj < N
            x1[2 * N] ← ShortMul.tm⟨K⟩(sv[ci], mpk[(oa + t * C2 + col) * N + cj])
            x1[ci + cj] ← WordAdd.tm⟨K⟩(x1[ci + cj], x1[2 * N])
        loop zi < N
          big[col * N + zi] ← WordSub.tm⟨K⟩(x1[zi], x1[N + zi])
      loop col < C2
        loop zi < N
          g2[col * N + zi] ← WordSub.tm⟨K⟩(g2[col * N + zi], big[col * N + zi])
      loop col < C2
        loop zi < N
          ct[(ccb + t * C2 + col) * N + zi] ← WordAdd.tm⟨K⟩(g2[col * N + zi], ct[(ccb + t * C2 + col) * N + zi])
      Cm[0 +: C2 * N] ← mpk[(oa + t * C2) * N +: C2 * N]
      Cm[C2 * N +: C2 * N] ← ct[(ccb + t * C2) * N +: C2 * N]
      loop j < C2
        loop r < 2
          -- Unpack most significant bit first. Starting at 1 + i puts bit i at K.
          loop i < K
            loop ci < N
              x1[1 + i] ← Unpack.tm⟨1, K⟩(Cm[(r * C2 + j) * N + ci])
              VA[(j * C2 + r * K + i) * N + ci] ← x1[K]
      -- The CD products s · A^in, one block convolution per column: s and the public ring are
      -- staged at x1[56 N] and x1[57 N], cut into fb blocks, transformed (length ft, twiddles by
      -- cyclic shifts), multiplied pointwise with LogMul, transformed back, folded and normalized.
      loop col < CD
        x1[56 * N +: N] ← sv[0 +: N]
        x1[57 * N +: N] ← mpk[(oAin + t * AD + col) * N +: N]
        x1[60 * N] ← WordSub.tm⟨K⟩(x1[60 * N], x1[60 * N])
        loop fi < 8 * N
          x1[0 * N * 1 + fi] ← WordSub.tm⟨K⟩(x1[0 * N * 1 + fi], x1[0 * N * 1 + fi])
        loop fj < fb
          loop fi < fm
            x1[0 * N * 1 + fj * fp + fi] ← WordAdd.tm⟨K⟩(x1[56 * N + fj * fm + fi], x1[60 * N])
        loop fk < ft
          loop fi < fp
            x1[8 * N + fk * fp + fi] ← WordSub.tm⟨K⟩(x1[8 * N + fk * fp + fi], x1[8 * N + fk * fp + fi])
          loop fj < ft
            loop fi < fp
              x1[36 * N + fk * fs + fi] ← WordAdd.tm⟨K⟩(x1[8 * N + fk * fp + fi], x1[0 * N * 1 + fj * fp + fi])
              x1[36 * N + fp + fk * fs + fi] ← WordAdd.tm⟨K⟩(x1[8 * N + fk * fp + fi], x1[0 * N * 1 + fj * fp + fi])
            loop fi < fp
              x1[8 * N + fk * fp + fi] ← WordAdd.tm⟨K⟩(x1[36 * N + fp + fi], x1[60 * N])
        loop fi < 8 * N
          x1[0 * N * 1 + fi] ← WordSub.tm⟨K⟩(x1[0 * N * 1 + fi], x1[0 * N * 1 + fi])
        loop fj < fb
          loop fi < fm
            x1[0 * N * 1 + fj * fp + fi] ← WordAdd.tm⟨K⟩(x1[57 * N + fj * fm + fi], x1[60 * N])
        loop fk < ft
          loop fi < fp
            x1[16 * N + fk * fp + fi] ← WordSub.tm⟨K⟩(x1[16 * N + fk * fp + fi], x1[16 * N + fk * fp + fi])
          loop fj < ft
            loop fi < fp
              x1[36 * N + fk * fs + fi] ← WordAdd.tm⟨K⟩(x1[16 * N + fk * fp + fi], x1[0 * N * 1 + fj * fp + fi])
              x1[36 * N + fp + fk * fs + fi] ← WordAdd.tm⟨K⟩(x1[16 * N + fk * fp + fi], x1[0 * N * 1 + fj * fp + fi])
            loop fi < fp
              x1[16 * N + fk * fp + fi] ← WordAdd.tm⟨K⟩(x1[36 * N + fp + fi], x1[60 * N])
        -- Fold each pair of slots and multiply with the inner block transform.
        loop fk < ft
          loop fi < fa
            x1[64 * N + 56 * gN + fi] ← WordSub.tm⟨K⟩(x1[8 * N + fk * fp + fi], x1[8 * N + fa + fk * fp + fi])
          loop fi < fa
            x1[64 * N + 57 * gN + fi] ← WordSub.tm⟨K⟩(x1[16 * N + fk * fp + fi], x1[16 * N + fa + fk * fp + fi])
          x1[64 * N + 60 * gN] ← WordSub.tm⟨K⟩(x1[64 * N + 60 * gN], x1[64 * N + 60 * gN])
          loop gfi < 8 * gN
            x1[64 * N + 0 * gN * 1 + gfi] ← WordSub.tm⟨K⟩(x1[64 * N + 0 * gN * 1 + gfi], x1[64 * N + 0 * gN * 1 + gfi])
          loop gfj < gfb
            loop gfi < gfm
              x1[64 * N + 0 * gN * 1 + gfj * gfp + gfi] ← WordAdd.tm⟨K⟩(x1[64 * N + 56 * gN + gfj * gfm + gfi], x1[64 * N + 60 * gN])
          loop gfk < gft
            loop gfi < gfp
              x1[64 * N + 8 * gN + gfk * gfp + gfi] ← WordSub.tm⟨K⟩(x1[64 * N + 8 * gN + gfk * gfp + gfi], x1[64 * N + 8 * gN + gfk * gfp + gfi])
            loop gfj < gft
              loop gfi < gfp
                x1[64 * N + 61 * gN + gfk * gfa + gfi * gfb] ← WordAdd.tm⟨K⟩(x1[64 * N + 8 * gN + gfk * gfp + gfi], x1[64 * N + 0 * gN * 1 + gfj * gfp + gfi])
                x1[64 * N + 61 * gN + gfb * gfp + gfk * gfa + gfi * gfb] ← WordAdd.tm⟨K⟩(x1[64 * N + 8 * gN + gfk * gfp + gfi], x1[64 * N + 0 * gN * 1 + gfj * gfp + gfi])
              loop gfi < gfp
                x1[64 * N + 8 * gN + gfk * gfp + gfi] ← WordAdd.tm⟨K⟩(x1[64 * N + 61 * gN + gfb * gfp + gfi * gfb], x1[64 * N + 60 * gN])
          loop gfi < 8 * gN
            x1[64 * N + 0 * gN * 1 + gfi] ← WordSub.tm⟨K⟩(x1[64 * N + 0 * gN * 1 + gfi], x1[64 * N + 0 * gN * 1 + gfi])
          loop gfj < gfb
            loop gfi < gfm
              x1[64 * N + 0 * gN * 1 + gfj * gfp + gfi] ← WordAdd.tm⟨K⟩(x1[64 * N + 57 * gN + gfj * gfm + gfi], x1[64 * N + 60 * gN])
          loop gfk < gft
            loop gfi < gfp
              x1[64 * N + 16 * gN + gfk * gfp + gfi] ← WordSub.tm⟨K⟩(x1[64 * N + 16 * gN + gfk * gfp + gfi], x1[64 * N + 16 * gN + gfk * gfp + gfi])
            loop gfj < gft
              loop gfi < gfp
                x1[64 * N + 61 * gN + gfk * gfa + gfi * gfb] ← WordAdd.tm⟨K⟩(x1[64 * N + 16 * gN + gfk * gfp + gfi], x1[64 * N + 0 * gN * 1 + gfj * gfp + gfi])
                x1[64 * N + 61 * gN + gfb * gfp + gfk * gfa + gfi * gfb] ← WordAdd.tm⟨K⟩(x1[64 * N + 16 * gN + gfk * gfp + gfi], x1[64 * N + 0 * gN * 1 + gfj * gfp + gfi])
              loop gfi < gfp
                x1[64 * N + 16 * gN + gfk * gfp + gfi] ← WordAdd.tm⟨K⟩(x1[64 * N + 61 * gN + gfb * gfp + gfi * gfb], x1[64 * N + 60 * gN])
          loop gfk < gft
            loop gfi < 2 * gfp
              x1[64 * N + 61 * gN + gfi * gfb] ← WordSub.tm⟨K⟩(x1[64 * N + 61 * gN + gfi * gfb], x1[64 * N + 61 * gN + gfi * gfb])
            loop gfi < gfp
              loop gfj < gfp
                x1[64 * N + 32 * gN] ← LogMul.tm⟨K⟩(x1[64 * N + 8 * gN + gfk * gfp + gfi], x1[64 * N + 16 * gN + gfk * gfp + gfj])
                x1[64 * N + 61 * gN + gfi * gfb + gfj * gfb] ← WordAdd.tm⟨K⟩(x1[64 * N + 61 * gN + gfi * gfb + gfj * gfb], x1[64 * N + 32 * gN])
            loop gfi < gfp
              x1[64 * N + 24 * gN + gfk * gfp + gfi] ← WordAdd.tm⟨K⟩(x1[64 * N + 61 * gN + gfi * gfb], x1[64 * N + 61 * gN + gfb * gfp + gfi * gfb])
          loop gfk < gft
            loop gfi < gfp
              x1[64 * N + 8 * gN + gfk * gfp + gfi] ← WordSub.tm⟨K⟩(x1[64 * N + 8 * gN + gfk * gfp + gfi], x1[64 * N + 8 * gN + gfk * gfp + gfi])
            loop gfj < gft
              loop gfi < gfp
                x1[64 * N + 61 * gN + gfi * gfb] ← WordAdd.tm⟨K⟩(x1[64 * N + 8 * gN + gfk * gfp + gfi], x1[64 * N + 24 * gN + gfj * gfp + gfi])
                x1[64 * N + 61 * gN + gfb * gfp + gfi * gfb] ← WordAdd.tm⟨K⟩(x1[64 * N + 8 * gN + gfk * gfp + gfi], x1[64 * N + 24 * gN + gfj * gfp + gfi])
              loop gfi < gfp
                x1[64 * N + 8 * gN + gfk * gfp + gfi] ← WordAdd.tm⟨K⟩(x1[64 * N + 61 * gN + gfk * gfa + gfi * gfb], x1[64 * N + 60 * gN])
          loop gfi < 3 * gN
            x1[64 * N + 52 * gN + gfi] ← WordSub.tm⟨K⟩(x1[64 * N + 52 * gN + gfi], x1[64 * N + 52 * gN + gfi])
          loop gfk < gft
            loop gfi < gfa
              x1[64 * N + 32 * gN] ← WordSub.tm⟨K⟩(x1[64 * N + 8 * gN + gfk * gfp + gfi], x1[64 * N + (8 * gN + gfa) + gfk * gfp + gfi])
              x1[64 * N + 52 * gN + gfk * gfm + gfi] ← WordAdd.tm⟨K⟩(x1[64 * N + 52 * gN + gfk * gfm + gfi], x1[64 * N + 32 * gN])
          loop gfi < gN
            x1[64 * N + 32 * gN] ← WordSub.tm⟨K⟩(x1[64 * N + 52 * gN + gfi], x1[64 * N + 53 * gN + gfi])
            x1[64 * N + 52 * gN + gfi] ← WordAdd.tm⟨K⟩(x1[64 * N + 32 * gN], x1[64 * N + 54 * gN + gfi])
          loop gfj < gflg
            loop gfi < gN
              x1[64 * N + 52 * gN + gfi] ← WordHalf.tm⟨K⟩(x1[64 * N + 52 * gN + gfi], x1[64 * N + 52 * gN + gfi])
          loop fi < fa
            x1[24 * N + fk * fp + fi] ← WordAdd.tm⟨K⟩(x1[64 * N + 52 * gN + fi], x1[60 * N])
          loop fi < fa
            x1[24 * N + fa + fk * fp + fi] ← WordSub.tm⟨K⟩(x1[24 * N + fa + fk * fp + fi], x1[24 * N + fa + fk * fp + fi])
        loop fk < ft
          loop fi < fp
            x1[8 * N + fk * fp + fi] ← WordSub.tm⟨K⟩(x1[8 * N + fk * fp + fi], x1[8 * N + fk * fp + fi])
          loop fj < ft
            loop fi < fp
              x1[36 * N + fi] ← WordAdd.tm⟨K⟩(x1[8 * N + fk * fp + fi], x1[24 * N + fj * fp + fi])
              x1[36 * N + fp + fi] ← WordAdd.tm⟨K⟩(x1[8 * N + fk * fp + fi], x1[24 * N + fj * fp + fi])
            loop fi < fp
              x1[8 * N + fk * fp + fi] ← WordAdd.tm⟨K⟩(x1[36 * N + fk * fs + fi], x1[60 * N])
        loop fi < 3 * N
          x1[52 * N + fi] ← WordSub.tm⟨K⟩(x1[52 * N + fi], x1[52 * N + fi])
        loop fk < ft
          loop fi < fa
            x1[32 * N] ← WordSub.tm⟨K⟩(x1[8 * N + fk * fp + fi], x1[8 * N + fa + fk * fp + fi])
            x1[52 * N + fk * fm + fi] ← WordAdd.tm⟨K⟩(x1[52 * N + fk * fm + fi], x1[32 * N])
        loop fi < N
          x1[32 * N] ← WordSub.tm⟨K⟩(x1[52 * N + fi], x1[53 * N + fi])
          x1[52 * N + fi] ← WordAdd.tm⟨K⟩(x1[32 * N], x1[54 * N + fi])
        loop fj < flg
          loop fi < N
            x1[52 * N + fi] ← WordHalf.tm⟨K⟩(x1[52 * N + fi], x1[52 * N + fi])
        big[col * N +: N] ← x1[52 * N +: N]
        loop zi < N
          big[col * N + zi] ← WordAdd.tm⟨K⟩(big[col * N + zi], mpk[(oAin + CD + t * AD + col) * N + zi])
      -- Row j of the digit product: one ordinary product VA[j] s, then doublings of (VA[j] s, VA[j]).
      loop j < G4
        loop half < 2
          loop zi < N
            x1[half * N + zi] ← WordSub.tm⟨K⟩(x1[half * N + zi], x1[half * N + zi])
        loop ci < N
          loop cj < N
            x1[2 * N] ← ShortMul.tm⟨K⟩(VA[j * N + ci], sv[cj])
            x1[ci + cj] ← WordAdd.tm⟨K⟩(x1[ci + cj], x1[2 * N])
        loop zi < N
          x1[zi] ← WordSub.tm⟨K⟩(x1[zi], x1[N + zi])
        x1[N +: N] ← VA[j * N +: N]
        loop r < 2
          loop i < K
            big2[(j * C2 + r * K + i) * N +: N] ← x1[r * N +: N]
            loop zi < N
              x1[r * N + zi] ← WordAdd.tm⟨K⟩(x1[r * N + zi], x1[r * N + zi])
      loop col < CD
        loop zi < N
          big[col * N + zi] ← WordSub.tm⟨K⟩(big[col * N + zi], big2[col * N + zi])
      loop col < CD
        loop zi < N
          ct[(cci + t * CD + col) * N + zi] ← WordAdd.tm⟨K⟩(big[col * N + zi], ct[(cci + t * CD + col) * N + zi])
    x1[0 +: 2 * N] ← sv[0 +: 2 * N]
    loop r < 2
      loop i < K
        g2[(r * K + i) * N +: N] ← x1[r * N +: N]
        x1[r * N] ← RAdd.tm⟨1, N, K⟩(x1[r * N], x1[r * N])
    loop col < C2
      loop half < 2
        loop zi < N
          x1[half * N + zi] ← WordSub.tm⟨K⟩(x1[half * N + zi], x1[half * N + zi])
      loop ci < N
        loop cj < N
          x1[2 * N] ← ShortMul.tm⟨K⟩(sv[ci], mpk[(oA0 + col) * N + cj])
          x1[ci + cj] ← WordAdd.tm⟨K⟩(x1[ci + cj], x1[2 * N])
      loop zi < N
        big[col * N + zi] ← WordSub.tm⟨K⟩(x1[zi], x1[N + zi])
      loop zi < N
        big[col * N + zi] ← WordAdd.tm⟨K⟩(big[col * N + zi], mpk[(oA0 + C2 + col) * N + zi])
    x1 ← RSub.tm⟨C2, N, K⟩(big, g2)
    ct[cc0 * N] ← RAdd.tm⟨C2, N, K⟩(x1, ct[cc0 * N])
    r1 ← VecMat.tm⟨2, 1, N, K⟩(sv, mpk[od * N])
    r1 ← RAdd.tm⟨1, N, K⟩(r1, ct[ccm * N])
    acc ← EncBit.tm⟨N, K⟩(mu)
    ct[ccm * N] ← RAdd.tm⟨1, N, K⟩(r1, acc)
    wC ← Unpack.tm⟨Cc * N, K⟩(ct)
    loop j < Lct
      eout[2 * j] ← Frame.tm⟨1⟩(wC[j])
  algorithm keyGen (kin klen) → (kout klo)
    fok, wM ← ReadFrame.tm⟨Lmsk⟩(kin[2 * Lg + 1])
    mpk ← Pack.tm⟨P * N, K⟩(wM)
    tr ← Pack.tm⟨Tn * N, K⟩(wM[Lmpk])
    kin[2 * (W * b) + 1 +: 2 * Lt + 1] ← kin[2 * Lg + 2 * Lmsk + 2 +: 2 * Lt + 1]
    kin ← Frame.tm⟨W * b⟩(kin)
    flen ← Const.tm⟨Wl, 2 * Lt + 2⟩()
    wT, flen, tok ← Field.tm⟨2 * Lt + 2, Wl, 2, 1, Lt, 0⟩(kin, flen)
    vok, tab, mode ← TableParse.tm⟨S, b, κ, Lt, Wl⟩(wT, flen)
    vok ← if fok then vok else fok
    vok ← if tok then vok else tok
    one ← MonoMul.tm⟨N, K, 1, 0⟩(zbit)
    e10[0 +: N] ← one[0 +: N]
    e01[N +: N] ← one[0 +: N]
    g0 ← ScaleG.tm⟨1, N, K⟩(one, e10)
    Acur[0 +: M4 * N] ← mpk[oA0 * N +: M4 * N]
    loop i < κ
      StepPK⟨i⟩()
    -- One ring per call, in the original coin order.
    loop i < W
      loop k < mb
        key[(i * BC + k) * N] ← SampleBox.tm⟨1, N, K, bxB⟩()
    key[kE * N] ← SampleBox.tm⟨W * J2 * C2 + C2, N, K, bxB⟩()
    loop i < W
      loop k < mb
        sB[k * N] ← Aut.tm⟨1, N, K, W, i, 0⟩(mpk[k * N])
      yk[i * N] ← RSub.tm⟨1, N, K⟩(yk[i * N], yk[i * N])
      loop j < mb
        r1 ← VecMat.tm⟨1, 1, N, K⟩(sB[j * N], key[(i * BC + j) * N])
        yk[i * N] ← RAdd.tm⟨1, N, K⟩(yk[i * N], r1)
      loop k < J2
        ck ← Aut.tm⟨C2, N, K, W, i, 0⟩(mpk[(oH + k * M4) * N])
        r1 ← VecMat.tm⟨C2, 1, N, K⟩(ck, key[(kE + (i * J2 + k) * C2) * N])
        yk[i * N] ← RAdd.tm⟨1, N, K⟩(yk[i * N], r1)
    loop t < b
      loop i < W
        gk[i * N] ← MatMulT.tm⟨1, C2, 1, N, K⟩(g0, key[(kE + (i * J2 + 2 * t) * C2) * N])
      tg ← RotBlocks.tm⟨W, N, K, 2 ^ t, 0⟩(gk)
      yk ← RSub.tm⟨W, N, K⟩(yk, tg)
      loop i < W
        gk[i * N] ← MatMulT.tm⟨1, C2, 1, N, K⟩(g0, key[(kE + (i * J2 + 2 * t + 1) * C2) * N])
      tg ← RotBlocks.tm⟨W, N, K, 2 ^ t, 1⟩(gk)
      yk ← RSub.tm⟨W, N, K⟩(yk, tg)
    r1 ← VecMat.tm⟨C2, 1, N, K⟩(Acur, key[kL * N])
    yk ← RAdd.tm⟨1, N, K⟩(yk, r1)
    tg[0 +: W * N] ← zero[0 +: W * N]
    tg[0 +: N] ← mpk[od * N +: N]
    tg ← RSub.tm⟨W, N, K⟩(tg, yk)
    zk ← GDec.tm⟨W, N, K⟩(tg)
    loop i < W
      key[(i * BC + mb) * N +: K * N] ← zk[i * K * N +: K * N]
      loop j < mb
        sB[j * N] ← RSub.tm⟨1, N, K⟩(sB[j * N], sB[j * N])
        -- One term σ_i(T_{jK+k}) z_{iK+k} with word operations only: T to ring mb + 3,
        -- i rounds of σ_g in place (scatter to rings mb..mb+2, fold + − +), then the short
        -- schoolbook product with the digits of z (rings mb, mb + 1, slot (mb + 2) N), folded into sB[j].
        loop k < K
          sB[(mb + 3) * N +: N] ← tr[(j * K + k) * N +: N]
          loop it < i
            loop zi < 3 * N
              sB[mb * N + zi] ← WordSub.tm⟨K⟩(sB[mb * N + zi], sB[mb * N + zi])
            loop r < W
              loop h < NW
                sB[mb * N + h * W + r * (1 + 2 * NW)] ← WordAdd.tm⟨K⟩(sB[mb * N + h * W + r * (1 + 2 * NW)], sB[(mb + 3) * N + h * W + r])
            loop zi < N
              sB[mb * N + zi] ← WordSub.tm⟨K⟩(sB[mb * N + zi], sB[(mb + 1) * N + zi])
            loop zi < N
              sB[(mb + 3) * N + zi] ← WordAdd.tm⟨K⟩(sB[mb * N + zi], sB[(mb + 2) * N + zi])
          loop zi < 3 * N
            sB[mb * N + zi] ← WordSub.tm⟨K⟩(sB[mb * N + zi], sB[mb * N + zi])
          loop ci < N
            loop cj < N
              sB[(mb + 2) * N] ← ShortMul.tm⟨K⟩(zk[(i * K + k) * N + ci], sB[(mb + 3) * N + cj])
              sB[mb * N + ci + cj] ← WordAdd.tm⟨K⟩(sB[mb * N + ci + cj], sB[(mb + 2) * N])
          loop zi < N
            sB[mb * N + zi] ← WordSub.tm⟨K⟩(sB[mb * N + zi], sB[(mb + 1) * N + zi])
          loop zi < N
            sB[j * N + zi] ← WordAdd.tm⟨K⟩(sB[j * N + zi], sB[mb * N + zi])
      loop j < mb
        key[(i * BC + j) * N] ← RAdd.tm⟨1, N, K⟩(key[(i * BC + j) * N], sB[j * N])
    bok ← InBox.tm⟨W * J2 * C2 + C2, N, K, bxB, shB⟩(key[kE * N])
    loop i < W
      loop j < mb
        tok ← InBox.tm⟨1, N, K, bxB, shB⟩(key[(i * BC + j) * N])
        bok ← if tok then bok else tok
    key ← Mask.tm⟨KC * N, K⟩(bok, key)
    wS ← Unpack.tm⟨P * N, K⟩(mpk)
    wS[Lmpk] ← Unpack.tm⟨KC * N, K⟩(key)
    kout ← Frame.tm⟨Lsk⟩(wS)
    kout ← Mask.tm⟨2 * Lsk + 1, 1⟩(vok, kout)
    klo ← Const.tm⟨Wl, 2 * Lsk + 1⟩()
    flen ← Const.tm⟨Wl, 1⟩()
    klo ← if vok then klo else flen
  algorithm dec (din dlen) → (dout)
    fok, wS ← ReadFrame.tm⟨Lsk⟩(din[2 * Lg + 1])
    mpk ← Pack.tm⟨P * N, K⟩(wS)
    key ← Pack.tm⟨KC * N, K⟩(wS[Lmpk])
    din[2 * (W * b) + 1 +: 2 * Lt + 1 + (2 * Lct + 1)] ← din[2 * Lg + 2 * Lsk + 2 +: 2 * Lt + 1 + (2 * Lct + 1)]
    din ← Frame.tm⟨W * b⟩(din)
    flen ← Const.tm⟨Wl, 2 * Lt + 2⟩()
    wT, flen, tok ← Field.tm⟨2 * Lt + 2, Wl, 2, 1, Lt, 0⟩(din, flen)
    vok, tab, mode ← TableParse.tm⟨S, b, κ, Lt, Wl⟩(wT, flen)
    vok ← if fok then vok else fok
    vok ← if tok then vok else tok
    tok, wC ← ReadFrame.tm⟨Lct⟩(din[2 * Lt + 2])
    vok ← if tok then vok else tok
    ct ← Pack.tm⟨Cc * N, K⟩(wC)
    one ← MonoMul.tm⟨N, K, 1, 0⟩(zbit)
    e10[0 +: N] ← one[0 +: N]
    e01[N +: N] ← one[0 +: N]
    g1 ← ScaleG.tm⟨1, N, K⟩(one, e01)
    Acur[0 +: M4 * N] ← mpk[oA0 * N +: M4 * N]
    ccur[0 +: C2 * N] ← ct[cc0 * N +: C2 * N]
    loop i < κ
      StepCT⟨i⟩()
    loop i < W
      loop k < BC
        sB[k * N] ← RSub.tm⟨1, N, K⟩(ct[k * N], mpk[(BC + k) * N])
      loop k < BC
        sB[k * N] ← Aut.tm⟨1, N, K, W, i, 0⟩(sB[k * N])
      loop j < BC
        r1 ← VecMat.tm⟨1, 1, N, K⟩(sB[j * N], key[(i * BC + j) * N])
        acc ← RAdd.tm⟨1, N, K⟩(acc, r1)
      loop k < J2
        ck ← RSub.tm⟨C2, N, K⟩(ct[(ch + k * C2) * N], mpk[(oH + k * M4 + C2) * N])
        ck ← Aut.tm⟨C2, N, K, W, i, 0⟩(ck)
        ck ← RAdd.tm⟨C2, N, K⟩(ck, g1)
        r1 ← VecMat.tm⟨C2, 1, N, K⟩(ck, key[(kE + (i * J2 + k) * C2) * N])
        acc ← RAdd.tm⟨1, N, K⟩(acc, r1)
    ck ← RSub.tm⟨C2, N, K⟩(ccur, Acur[C2 * N])
    r1 ← VecMat.tm⟨C2, 1, N, K⟩(ck, key[kL * N])
    acc ← RAdd.tm⟨1, N, K⟩(acc, r1)
    r1 ← RSub.tm⟨1, N, K⟩(ct[ccm * N], mpk[(od + 1) * N])
    r1 ← RSub.tm⟨1, N, K⟩(r1, acc)
    mu ← Decode.tm⟨N, K⟩(r1)
    mu ← Mask.tm⟨1, 1⟩(vok, mu)
    dout ← Frame.tm⟨1⟩(mu)
  algorithm Sim (sin) → (eout)
    -- Draw each block in the original coin order, one coefficient per call.
    loop tile < BC * N
      ct[tile] ← SampleU.tm⟨1, 1, K⟩()
    loop tile < (J2 * C2) * N
      ct[ch * N + tile] ← SampleU.tm⟨1, 1, K⟩()
    loop tile < 1 * N
      ct[ccm * N + tile] ← SampleU.tm⟨1, 1, K⟩()
    loop tile < (κ * C2) * N
      ct[ccb * N + tile] ← SampleU.tm⟨1, 1, K⟩()
    loop tile < C2 * N
      ct[cc0 * N + tile] ← SampleU.tm⟨1, 1, K⟩()
    loop tile < (κ * CD) * N
      ct[cci * N + tile] ← SampleU.tm⟨1, 1, K⟩()
    loop tile < (b * CD) * N
      ct[cca * N + tile] ← SampleU.tm⟨1, 1, K⟩()
    wC ← Unpack.tm⟨Cc * N, K⟩(ct)
    loop j < Lct
      eout[2 * j] ← Frame.tm⟨1⟩(wC[j])

/-- The circuit at the width `S`: the named size `S` is the constant `S`. -/
noncomputable def explutCircuit (S : ℕ) : Implementation :=
  { explutRaw with
    sizes := explutRaw.sizes.map fun d => if d.1 = "S" then (d.1, .const S) else d }

set_option maxRecDepth 100000 in
theorem explutRaw_valid : explutRaw.Valid := by decide +kernel

/-- The circuit of the submission, at the problem's width. -/
noncomputable def explut : Implementation := explutCircuit PE.BranchingProgram.Growing.width

set_option maxRecDepth 100000 in
/-- **The circuit is valid.** The width is opaque: the check never needs its value. -/
theorem explut_valid : explut.Valid := by decide +kernel

end AdvancedCryptography.ExpLUT.Arch

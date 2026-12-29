import PE.ExpLUT.Impl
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
`N = 2^e` with `e = b + 1 + 4⌈log₂ (κ + 1)⌉`, `K = 1024 u²` (`q = 2^K − 1`), `m̄ = 3 N K + 408 u`,
the flooding width `2^fl`, `fl = 16 u`, and the key boxes `shB = 128 u²`, `bxB = 256 u²`. The named
size `S` is the problem's width: `explutCircuit S` replaces the placeholder `S := 1` of the syntax
by the constant `S`, and every other size refers to it by name. The circuit has no `parallel` node,
so its validity never needs the value of `S` (`explut_valid`).

**Words.** Every algorithm receives `encodeTuple (given :: args)` and returns `encodeTuple outs`
(`SigabaNeo.Impl.run`). Inputs are read with their length (an input port with a length region)
and split by `Field` into the words of the tuple. Ring elements are `N` coefficients of `K` bits,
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
    e := b + 1 + 4 * ⌈log₂ (κ + 1)⌉
    N := 2 ^ e
    K := 1024 * u * u
    mb := 3 * (N * K) + 408 * u
    fl := 16 * u
    shB := 128 * u * u
    bxB := 256 * u * u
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
    VA ← GInvT.tm⟨C2, N, K⟩(Ak)
    Mid ← MatMulT.tm⟨M4, G4, 1, N, K⟩(mpk[(oAaut + t * AD) * N], VA)
    VM ← GInvT.tm⟨C2, N, K⟩(Mid)
    Ar[(2 ^ t + j) * M4 * N] ← MatMulT.tm⟨2, C2, C2, N, K⟩(mpk[(oH + 2 * t * M4) * N], VM)
  subcircuit AutCT⟨t j⟩()
    x1 ← MatMulT.tm⟨C2, C2, 1, N, K⟩(VM, ct[(ch + 2 * t * C2) * N])
    Gc ← Aut.tm⟨M4, N, K, W, 2 ^ t, 0⟩(mpk[(oH + (2 * t + 1) * M4) * N])
    g2 ← Aut.tm⟨C2, N, K, W, 2 ^ t, 0⟩(ct[(ch + (2 * t + 1) * C2) * N])
    Gc[C2 * N] ← RSub.tm⟨C2, N, K⟩(Gc[C2 * N], g2)
    ck ← Aut.tm⟨C2, N, K, W, 2 ^ t, 0⟩(cr[j * C2 * N])
    x2 ← MatMulT.tm⟨C2, G4, 1, N, K⟩(ct[(cca + t * CD) * N], VA)
    VC ← GInvT.tm⟨C2, N, K⟩(Gc)
    x3 ← MatMulT.tm⟨C2, C2, 1, N, K⟩(VC, ck)
    x2 ← RAdd.tm⟨C2, N, K⟩(x2, x3)
    cr[(2 ^ t + j) * C2 * N] ← RAdd.tm⟨C2, N, K⟩(x1, x2)
  subcircuit LutPK⟨j⟩()
    aG ← ScaleG.tm⟨1, N, K⟩(coef[j * N], e10)
    aG[C2 * N] ← ScaleG.tm⟨1, N, K⟩(coef[j * N], e01)
    VG ← GInvT.tm⟨C2, N, K⟩(aG)
    tA ← MatMulT.tm⟨2, C2, C2, N, K⟩(Ar[j * M4 * N], VG)
    Acur ← RAdd.tm⟨M4, N, K⟩(Acur, tA)
  subcircuit LutCT⟨j⟩()
    x1 ← MatMulT.tm⟨C2, C2, 1, N, K⟩(VG, cr[j * C2 * N])
    ccur ← RAdd.tm⟨C2, N, K⟩(ccur, x1)
  subcircuit StepPK⟨i⟩()
    VA ← GInvT.tm⟨C2, N, K⟩(Acur)
    Ar ← MatMulT.tm⟨M4, G4, 1, N, K⟩(mpk[(oAin + i * AD) * N], VA)
    coef ← LutCoefs.tm⟨N, K, b, b⟩(tab[i * W], mode[i])
    loop t < b
      loop j < 2 ^ t
        AutPK⟨t, j⟩()
    Acur[0 +: M4 * N] ← zero[0 +: M4 * N]
    loop j < W
      LutPK⟨j⟩()
  subcircuit StepCT⟨i⟩()
    VA ← GInvT.tm⟨C2, N, K⟩(Acur)
    Ar ← MatMulT.tm⟨M4, G4, 1, N, K⟩(mpk[(oAin + i * AD) * N], VA)
    Cm[0 +: C2 * N] ← mpk[(oa + i * C2) * N +: C2 * N]
    Cm[C2 * N +: C2 * N] ← ct[(ccb + i * C2) * N +: C2 * N]
    x2 ← MatMulT.tm⟨C2, G4, 1, N, K⟩(ct[(cci + i * CD) * N], VA)
    VC ← GInvT.tm⟨C2, N, K⟩(Cm)
    x3 ← MatMulT.tm⟨C2, C2, 1, N, K⟩(VC, ccur)
    cr ← RAdd.tm⟨C2, N, K⟩(x2, x3)
    coef ← LutCoefs.tm⟨N, K, b, b⟩(tab[i * W], mode[i])
    loop t < b
      loop j < 2 ^ t
        AutPK⟨t, j⟩()
        AutCT⟨t, j⟩()
    Acur[0 +: M4 * N] ← zero[0 +: M4 * N]
    ccur[0 +: C2 * N] ← zero[0 +: C2 * N]
    loop j < W
      LutPK⟨j⟩()
      LutCT⟨j⟩()
  algorithm setup (sin) → (sout)
    mpk ← SampleU.tm⟨mb, N, K⟩()
    tr ← SampleBit.tm⟨Tn, N, K⟩()
    mpk[BC * N] ← SampleU.tm⟨BC, N, K⟩()
    mpk[oH * N] ← SampleU.tm⟨J2 * M4, N, K⟩()
    mpk[oa * N] ← SampleU.tm⟨κ * C2, N, K⟩()
    mpk[oA0 * N] ← SampleU.tm⟨M4, N, K⟩()
    mpk[oAin * N] ← SampleU.tm⟨κ * AD, N, K⟩()
    mpk[oAaut * N] ← SampleU.tm⟨b * AD, N, K⟩()
    mpk[od * N] ← SampleU.tm⟨2, N, K⟩()
    one ← MonoMul.tm⟨N, K, 1, 0⟩(zbit)
    e10[0 +: N] ← one[0 +: N]
    g0 ← ScaleG.tm⟨1, N, K⟩(one, e10)
    x1 ← VecMat.tm⟨mb, K, N, K⟩(mpk, tr)
    mpk[mb * N] ← RSub.tm⟨K, N, K⟩(g0, x1)
    wM ← Unpack.tm⟨P * N, K⟩(mpk)
    wM[Lmpk] ← Unpack.tm⟨Tn * N, K⟩(tr)
    sout ← Frame.tm⟨Lmpk⟩(wM)
    sout[2 * Lmpk + 1] ← Frame.tm⟨Lmsk⟩(wM)
  algorithm enc (ein xlen) → (eout)
    wM, flen, fok ← Field.tm⟨Ein, Wl, 4, 1, Lmpk, 1⟩(ein, xlen)
    mpk ← Pack.tm⟨P * N, K⟩(wM)
    wX, flen, fok ← Field.tm⟨Ein, Wl, 4, 2, Lx, 1⟩(ein, xlen)
    xb ← Pack.tm⟨κ, 8⟩(wX)
    wU, flen, fok ← Field.tm⟨Ein, Wl, 4, 3, 1, 1⟩(ein, xlen)
    mu ← wU
    one ← MonoMul.tm⟨N, K, 1, 0⟩(zbit)
    sv ← SampleCBD.tm⟨1, N, K, eta⟩()
    sv[N +: N] ← one[0 +: N]
    ct ← SampleCBD.tm⟨BC, N, K, eta⟩()
    ct[ch * N] ← SampleCBD.tm⟨J2 * C2, N, K, eta⟩()
    ct[cca * N] ← SampleFlood.tm⟨b * CD, N, K, fl⟩()
    ct[ccb * N] ← SampleFlood.tm⟨κ * C2, N, K, fl⟩()
    ct[cci * N] ← SampleFlood.tm⟨κ * CD, N, K, fl⟩()
    ct[cc0 * N] ← SampleFlood.tm⟨C2, N, K, fl⟩()
    ct[ccm * N] ← SampleCBD.tm⟨1, N, K, eta⟩()
    sB ← VecMat.tm⟨2, BC, N, K⟩(sv, mpk)
    ct ← RAdd.tm⟨BC, N, K⟩(sB, ct)
    loop t < b
      sw ← Aut.tm⟨1, N, K, W, 2 ^ t, 0⟩(sv)
      sw[N +: N] ← one[0 +: N]
      g2 ← ScaleG.tm⟨1, N, K⟩(one, sw)
      x1 ← VecMat.tm⟨2, C2, N, K⟩(sv, mpk[(oH + 2 * t * M4) * N])
      x1 ← RSub.tm⟨C2, N, K⟩(x1, g2)
      ct[(ch + 2 * t * C2) * N] ← RAdd.tm⟨C2, N, K⟩(x1, ct[(ch + 2 * t * C2) * N])
      sw ← Aut.tm⟨1, N, K, W, 2 ^ t, 1⟩(sv)
      sw[N +: N] ← one[0 +: N]
      g2 ← ScaleG.tm⟨1, N, K⟩(one, sw)
      x1 ← VecMat.tm⟨2, C2, N, K⟩(sv, mpk[(oH + (2 * t + 1) * M4) * N])
      x1 ← RSub.tm⟨C2, N, K⟩(x1, g2)
      ct[(ch + (2 * t + 1) * C2) * N] ← RAdd.tm⟨C2, N, K⟩(x1, ct[(ch + (2 * t + 1) * C2) * N])
    loop t < b
      sw ← Aut.tm⟨1, N, K, W, 2 ^ t, 0⟩(sv)
      sw[N +: N] ← one[0 +: N]
      Gc ← Aut.tm⟨M4, N, K, W, 2 ^ t, 0⟩(mpk[(oH + (2 * t + 1) * M4) * N])
      x1 ← Aut.tm⟨C2, N, K, W, 2 ^ t, 0⟩(ct[(ch + (2 * t + 1) * C2) * N])
      Gc[C2 * N] ← RSub.tm⟨C2, N, K⟩(Gc[C2 * N], x1)
      VA ← GInvT.tm⟨C2, N, K⟩(Gc)
      big ← VecMat.tm⟨2, CD, N, K⟩(sw, mpk[(oAaut + t * AD) * N])
      big2 ← ScaleG.tm⟨G4, N, K⟩(VA, sw)
      big ← RSub.tm⟨CD, N, K⟩(big, big2)
      ct[(cca + t * CD) * N] ← RAdd.tm⟨CD, N, K⟩(big, ct[(cca + t * CD) * N])
    loop t < κ
      r1 ← MonoMul.tm⟨N, K, 8, S⟩(xb[t])
      g2 ← ScaleG.tm⟨1, N, K⟩(r1, sv)
      x1 ← VecMat.tm⟨1, C2, N, K⟩(sv, mpk[(oa + t * C2) * N])
      g2 ← RSub.tm⟨C2, N, K⟩(g2, x1)
      ct[(ccb + t * C2) * N] ← RAdd.tm⟨C2, N, K⟩(g2, ct[(ccb + t * C2) * N])
      Cm[0 +: C2 * N] ← mpk[(oa + t * C2) * N +: C2 * N]
      Cm[C2 * N +: C2 * N] ← ct[(ccb + t * C2) * N +: C2 * N]
      VA ← GInvT.tm⟨C2, N, K⟩(Cm)
      big ← VecMat.tm⟨2, CD, N, K⟩(sv, mpk[(oAin + t * AD) * N])
      big2 ← ScaleG.tm⟨G4, N, K⟩(VA, sv)
      big ← RSub.tm⟨CD, N, K⟩(big, big2)
      ct[(cci + t * CD) * N] ← RAdd.tm⟨CD, N, K⟩(big, ct[(cci + t * CD) * N])
    x1 ← VecMat.tm⟨2, C2, N, K⟩(sv, mpk[oA0 * N])
    g2 ← ScaleG.tm⟨1, N, K⟩(one, sv)
    x1 ← RSub.tm⟨C2, N, K⟩(x1, g2)
    ct[cc0 * N] ← RAdd.tm⟨C2, N, K⟩(x1, ct[cc0 * N])
    r1 ← VecMat.tm⟨2, 1, N, K⟩(sv, mpk[od * N])
    r1 ← RAdd.tm⟨1, N, K⟩(r1, ct[ccm * N])
    acc ← EncBit.tm⟨N, K⟩(mu)
    ct[ccm * N] ← RAdd.tm⟨1, N, K⟩(r1, acc)
    wC ← Unpack.tm⟨Cc * N, K⟩(ct)
    eout ← Frame.tm⟨Lct⟩(wC)
  algorithm keyGen (kin klen) → (kout klo)
    wM, flen, fok ← Field.tm⟨Kin, Wl, 3, 1, Lmsk, 1⟩(kin, klen)
    mpk ← Pack.tm⟨P * N, K⟩(wM)
    tr ← Pack.tm⟨Tn * N, K⟩(wM[Lmpk])
    wT, flen, tok ← Field.tm⟨Kin, Wl, 3, 2, Lt, 0⟩(kin, klen)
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
    loop i < W
      key[i * BC * N] ← SampleBox.tm⟨mb, N, K, bxB⟩()
    key[kE * N] ← SampleBox.tm⟨W * J2 * C2 + C2, N, K, bxB⟩()
    loop i < W
      sB ← Aut.tm⟨mb, N, K, W, i, 0⟩(mpk)
      yk[i * N] ← VecMat.tm⟨mb, 1, N, K⟩(sB, key[i * BC * N])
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
      sT ← Aut.tm⟨Tn, N, K, W, i, 0⟩(tr)
      sB ← MatMulT.tm⟨mb, K, 1, N, K⟩(sT, zk[i * K * N])
      key[i * BC * N] ← RAdd.tm⟨mb, N, K⟩(key[i * BC * N], sB)
    bok ← InBox.tm⟨W * J2 * C2 + C2, N, K, bxB, shB⟩(key[kE * N])
    loop i < W
      tok ← InBox.tm⟨mb, N, K, bxB, shB⟩(key[i * BC * N])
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
    wS, flen, fok ← Field.tm⟨Din, Wl, 4, 1, Lsk, 1⟩(din, dlen)
    mpk ← Pack.tm⟨P * N, K⟩(wS)
    key ← Pack.tm⟨KC * N, K⟩(wS[Lmpk])
    wT, flen, tok ← Field.tm⟨Din, Wl, 4, 2, Lt, 0⟩(din, dlen)
    vok, tab, mode ← TableParse.tm⟨S, b, κ, Lt, Wl⟩(wT, flen)
    vok ← if fok then vok else fok
    vok ← if tok then vok else tok
    wC, flen, tok ← Field.tm⟨Din, Wl, 4, 3, Lct, 1⟩(din, dlen)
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
      sB ← RSub.tm⟨BC, N, K⟩(ct, mpk[BC * N])
      sB ← Aut.tm⟨BC, N, K, W, i, 0⟩(sB)
      r1 ← VecMat.tm⟨BC, 1, N, K⟩(sB, key[i * BC * N])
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
    ct ← SampleU.tm⟨BC, N, K⟩()
    ct[ch * N] ← SampleU.tm⟨J2 * C2, N, K⟩()
    ct[ccm * N] ← SampleU.tm⟨1, N, K⟩()
    ct[ccb * N] ← SampleU.tm⟨κ * C2, N, K⟩()
    ct[cc0 * N] ← SampleU.tm⟨C2, N, K⟩()
    ct[cci * N] ← SampleU.tm⟨κ * CD, N, K⟩()
    ct[cca * N] ← SampleU.tm⟨b * CD, N, K⟩()
    wC ← Unpack.tm⟨Cc * N, K⟩(ct)
    eout ← Frame.tm⟨Lct⟩(wC)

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

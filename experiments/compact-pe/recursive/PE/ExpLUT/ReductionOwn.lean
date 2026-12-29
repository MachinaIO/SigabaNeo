import PE.ExpLUT.Impl
import PE.ExpLUT.ReductionImpl
import SigabaNeoDSL.Syntax.Circuit

/-!
# The reduction's own code

The attribute-hiding reduction (`PE.ExpLUT.ReductionCircuit`) answers the adversary's three channels
itself. This file writes that code as an ordinary circuit over the Components of the scheme
(`PE.ExpLUT.Component`), a few reduction Components (`PE.ExpLUT.ReductionComponent`: `DecodeAttr`, `ParseInst`,
`BPRun`) and the shared logic operations (`Mux`, `And`, `Or`, `AndNot`, `EqW`,
`Const`). The reduction's circuit embeds the four algorithm bodies of `ownRaw`, with every
subcircuit expanded, every named size replaced by its value and every buffer renamed with the
prefix `r.` (`Red.ownNode`, `Red.ownBuffers'`).

**Sizes.** Those of `PE.ExpLUT.Circuit` (the dimensions `dims S κ`), plus `kk = κ`, the
programming rows `nP` and the shapes of the simulation matrices. The placeholders `S`, `L`
(bits of a query), `Wq` (width of lengths) and `Nx` (bits of an instance word) are replaced by
the reduction's constants. The bodies never mention `κ` directly (only `kk`), so they do not
depend on the index at which the reduction's circuit runs.

**Algorithms.**

* `init`: parse the instance (`ParseInst`: `aB`, `vB`, `ad`, `vd`, `aH`, `vH`), and write the
  constants `1`, `e₁₀`, `e₀₁`, `G⁽¹⁾`, `G⁽²⁾` and the answer lengths.
* `sel` (channel 0): decode the attribute; draw `B⁽²⁾`, `H⁽²⁾`, `d₂` (`SampleU`), the flooding
  errors (`SampleFlood`) and the programming bits `zr` (`SampleBit`, one ring element `0`/`1`
  per bit, rows in the order `prL`), in the order of `Red.selView`; compute the view `view2` at
  `redPub`, `redCore` (`PE.ExpLUT.Reduction`): the hashes `Ā zr_i`, `B̄⁽²⁾ zr_i`, `b̄ zr_i`
  (`MatMulT`), the programmed `a_t`, `A₀`, `A^in_t`, `A^aut_t` (`progMPK`) and the ciphertext
  `ct2` with the bottom rows `cb2`. When the attribute decodes and nothing was selected yet, keep
  the view (`mpk`, `ct`), the programming rows (`Zm`) and the attribute (`xb`), and answer the
  public key word.
* `key` (channel 1): parse the table word (`TableParse`), run the program on the attribute
  (`BPRun`); evaluate `A_F = EvalPK(F, mpk)` (`AutPK`, `LutPK`, as `keyGen`) together with the
  simulation matrix `R̂_F = simKey` (`simEval` of `PE.ExpLUT.SimEval`: `SimStep`, `SimAut`,
  `SimLut`); compute the matrices `V_j` of `vRounds` (`VPK`, `PE.ExpLUT.SimTrap`); draw one
  proposal `p` from the big box (`SampleBox`, in the order `piL`), `z = dec(d₁ δ₁ − M_F (p, 0))`,
  `T_sim z = X · gadDec(M_F (0, z) − G z)` (`simTrap`) and the key `(p − T_sim z, z)` when
  `p − T_sim z` is in the small box, the zero key otherwise (`keyTry`, `keyOfOutput`). The answer
  is the secret key word when an attribute was selected, the word is a table word and the
  program outputs `1` on the attribute; the empty word otherwise.
* `chal` (channel 2): when an attribute was selected, the challenge was not asked yet and the
  query is one bit `μ`, the word of `shiftCT half (msgR μ) ct`.

Every answer is the first `al` bits of `ans`.

**Layouts.** `mpk`, `ct`, keys: as in `PE.ExpLUT.Circuit` (`mpkList`, `ctList`, `keyList`).
`Zm`: `nP` rows of `m̄` ring elements, row `i` the bits `zr i` of the programming index `i` in
the order `prL` (`Z_t`, `R₀`, `R^in_t`, `R^aut_t`). A simulation matrix (`SimMat`) is stored
row-major, `nL × 2K`, its rows `LCol` in the order: `(i, w)` at `i m̄ + w`, then `(i, k, c)` at
`W m̄ + (i 2b + k) 2K + c`. `Rr` holds the `W` matrices of the rounds of one step, `Vr` the `W`
matrices `V_j = [V_j.1; V_j.2]` (`nL + 2K` rows, the order of `PIdx`).
-/

namespace AdvancedCryptography.ExpLUT.Red

open SigabaNeo.Circuit Arch

/-- The reduction's own code, with the placeholders `S`, `L`, `Wq`, `Nx`. -/
noncomputable def ownRaw : Implementation := circuit "ExpLUT reduction (own code)"
  sizes
    S := 1
    L := 1
    Wq := 1
    Nx := 1
    kk := κ
    b := ⌈log₂ (S * 256)⌉
    W := 2 ^ b
    u := (b + 16) * (κ + 1)
    e := b + 1 + 2 * ⌈log₂ (κ + 1)⌉ + ⌈log₂ (⌈log₂ (κ + 1)⌉ + 1)⌉
    N := 2 ^ e
    K := 8 * (u * (b + 16 + 4 * ⌈log₂ (κ + 1)⌉))
    mb := 3 * (N * K) + 408 * u
    fl := 16 * u
    shB := 3 * (u * (b + 16 + 4 * ⌈log₂ (κ + 1)⌉))
    bxB := 4 * (u * (b + 16 + 4 * ⌈log₂ (κ + 1)⌉))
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
    Lct := Cc * RB
    Lsk := Lmpk + KC * RB
    Lans := Lsk + Lct
    oR0 := κ * C2
    oIn := oR0 + C2
    oAu := oIn + κ * CD
    nP := oAu + b * CD
    nL := W * mb + W * J2 * C2
    nLp := nL + C2
    nR := nL * C2
    nV := nLp * C2
  buffers
    x : Nx × 1
    xl : Wq
    iaB ivB : BC * N × K
    iad ivd : N × K
    iaH ivH : J2 * C2 * N × K
    one : N × K
    e10 e01 : 2 * N × K
    g0 g1 : C2 * N × K
    zero : (M4 + W) * N × K
    zbit : 1
    zw : Wq
    Mn Cn Kn oneW : Wq
    sel used : 1
    xb : kk × 8
    mpk : P * N × K
    ct : Cc * N × K
    Zm : nP * mb * N × K
    q : L × 1
    ql al : Wq
    ans : Lans × 1
    ok go tt vok out bok tok mu1 : 1
    xb2 : kk × 8
    mpk2 : P * N × K
    ct2 : Cc * N × K
    Z2 : nP * mb * N × K
    hh2 : J2 * C2 * N × K
    hs0 hs1 hbz : nP * N × K
    r1 acc mu mu2 mj : N × K
    g2 g3 x1 cb ck up : C2 * N × K
    Cm Gc Gt Acur Ak Mid aG tA : M4 * N × K
    VA VC VM VG VY : G4 * N × K
    big big2 : CD * N × K
    tab : kk * W × b
    mode : kk × 1
    zst : kk + 1 × b
    ust : kk × b
    Ar : W * M4 * N × K
    coef yk yk2 tg tg2 dz gk : W * N × K
    zk uu : W * K * N × K
    sv : mb * N × K
    sB : BC * N × K
    R Rp tR : nR * N × K
    Rr : W * nR * N × K
    Vr : W * nV * N × K
    Tx tT : nLp * N × K
    key key2 : KC * N × K
  subcircuit AutPK⟨t j⟩()
    Ak ← Aut.tm⟨M4, N, K, W, 2 ^ t, 0⟩(Ar[j * M4 * N])
    VA ← GInvT.tm⟨C2, N, K⟩(Ak)
    Mid ← MatMulT.tm⟨M4, G4, 1, N, K⟩(mpk[(oAaut + t * AD) * N], VA)
    VM ← GInvT.tm⟨C2, N, K⟩(Mid)
    Ar[(2 ^ t + j) * M4 * N] ← MatMulT.tm⟨2, C2, C2, N, K⟩(mpk[(oH + 2 * t * M4) * N], VM)
  subcircuit LutPK⟨j⟩()
    aG ← ScaleG.tm⟨1, N, K⟩(coef[j * N], e10)
    aG[C2 * N] ← ScaleG.tm⟨1, N, K⟩(coef[j * N], e01)
    VG ← GInvT.tm⟨C2, N, K⟩(aG)
    tA ← MatMulT.tm⟨2, C2, C2, N, K⟩(Ar[j * M4 * N], VG)
    Acur ← RAdd.tm⟨M4, N, K⟩(Acur, tA)
  subcircuit SimAut⟨t j⟩()
    Rp ← RotBlocks.tm⟨W, mb * C2 * N, K, 2 ^ t, 0⟩(Rr[j * nR * N])
    Rp[W * mb * C2 * N] ← RotBlocks.tm⟨W, J2 * C2 * C2 * N, K, 2 ^ t, 0⟩(Rr[(j * nR + W * mb * C2) * N])
    Rp ← Aut.tm⟨nR, N, K, W, 2 ^ t, 0⟩(Rp)
    Gc ← Aut.tm⟨M4, N, K, W, 2 ^ t, 0⟩(mpk[(oH + (2 * t + 1) * M4) * N])
    g2 ← Aut.tm⟨C2, N, K, W, 2 ^ t, 0⟩(ct[(ch + (2 * t + 1) * C2) * N])
    Gc[C2 * N] ← RSub.tm⟨C2, N, K⟩(Gc[C2 * N], g2)
    VC ← GInvT.tm⟨C2, N, K⟩(Gc)
    Rr[(2 ^ t + j) * nR * N] ← MatMulT.tm⟨nL, C2, C2, N, K⟩(Rp, VC)
    loop c < C2
      sv ← VecMat.tm⟨G4, mb, N, K⟩(VA, Zm[(oAu + t * CD + c * G4) * mb * N])
      loop w < mb
        Rr[((2 ^ t + j) * nR + (2 ^ t * mb + w) * C2 + c) * N] ← RAdd.tm⟨1, N, K⟩(Rr[((2 ^ t + j) * nR + (2 ^ t * mb + w) * C2 + c) * N], sv[w * N])
    mj ← Aut.tm⟨1, N, K, W, j, 0⟩(mu2)
    mj ← Aut.tm⟨1, N, K, W, 2 ^ t, 0⟩(mj)
    loop c < C2
      Rr[((2 ^ t + j) * nR + (W * mb + (2 ^ t * J2 + 2 * t + 1) * C2 + c) * C2 + c) * N] ← RAdd.tm⟨1, N, K⟩(Rr[((2 ^ t + j) * nR + (W * mb + (2 ^ t * J2 + 2 * t + 1) * C2 + c) * C2 + c) * N], mj)
    loop c < C2
      loop d < C2
        Rr[((2 ^ t + j) * nR + (W * mb + 2 * t * C2 + c) * C2 + d) * N] ← RAdd.tm⟨1, N, K⟩(Rr[((2 ^ t + j) * nR + (W * mb + 2 * t * C2 + c) * C2 + d) * N], VM[(d * C2 + c) * N])
  subcircuit SimLut⟨j⟩()
    tR ← MatMulT.tm⟨nL, C2, C2, N, K⟩(Rr[j * nR * N], VG)
    R ← RAdd.tm⟨nR, N, K⟩(R, tR)
  subcircuit SimStep⟨i⟩()
    VA ← GInvT.tm⟨C2, N, K⟩(Acur)
    Ar ← MatMulT.tm⟨M4, G4, 1, N, K⟩(mpk[(oAin + i * AD) * N], VA)
    Cm[0 +: C2 * N] ← mpk[(oa + i * C2) * N +: C2 * N]
    Cm[C2 * N +: C2 * N] ← ct[(ccb + i * C2) * N +: C2 * N]
    VC ← GInvT.tm⟨C2, N, K⟩(Cm)
    Rr ← MatMulT.tm⟨nL, C2, C2, N, K⟩(R, VC)
    loop c < C2
      sv ← VecMat.tm⟨G4, mb, N, K⟩(VA, Zm[(oIn + i * CD + c * G4) * mb * N])
      loop w < mb
        Rr[(w * C2 + c) * N] ← RAdd.tm⟨1, N, K⟩(Rr[(w * C2 + c) * N], sv[w * N])
    mu ← MonoMul.tm⟨N, K, b, 1⟩(zst[i])
    loop c < C2
      sv ← MatMulT.tm⟨mb, 1, 1, N, K⟩(Zm[(i * C2 + c) * mb * N], mu)
      loop w < mb
        Rr[(w * C2 + c) * N] ← RAdd.tm⟨1, N, K⟩(Rr[(w * C2 + c) * N], sv[w * N])
    mu2 ← MonoMul.tm⟨N, K, b, 1⟩(ust[i])
    coef ← LutCoefs.tm⟨N, K, b, b⟩(tab[i * W], mode[i])
    loop t < b
      loop j < 2 ^ t
        AutPK⟨t, j⟩()
        SimAut⟨t, j⟩()
    Acur[0 +: M4 * N] ← zero[0 +: M4 * N]
    R ← Mask.tm⟨nR * N, K⟩(zbit, R)
    loop j < W
      LutPK⟨j⟩()
      SimLut⟨j⟩()
  subcircuit VPK⟨t j⟩()
    ck ← Aut.tm⟨C2, N, K, W, j, 0⟩(mpk[(oH + 2 * t * M4) * N])
    Gt[0 +: C2 * N] ← ck[0 +: C2 * N]
    VY ← GInvT.tm⟨C2, N, K⟩(Gt)
    Vr[(2 ^ t + j) * nV * N] ← MatMulT.tm⟨nLp, C2, C2, N, K⟩(Vr[j * nV * N], VY)
    loop c < C2
      Vr[((2 ^ t + j) * nV + (W * mb + (j * J2 + 2 * t) * C2 + c) * C2 + c) * N] ← RSub.tm⟨1, N, K⟩(Vr[((2 ^ t + j) * nV + (W * mb + (j * J2 + 2 * t) * C2 + c) * C2 + c) * N], one)
  subcircuit KMul(kb yb)
    loop i < W
      sB ← Aut.tm⟨BC, N, K, W, i, 0⟩(mpk)
      yb[i * N] ← VecMat.tm⟨BC, 1, N, K⟩(sB, kb[i * BC * N])
      loop k < J2
        ck ← Aut.tm⟨C2, N, K, W, i, 0⟩(mpk[(oH + k * M4) * N])
        r1 ← VecMat.tm⟨C2, 1, N, K⟩(ck, kb[(kE + (i * J2 + k) * C2) * N])
        yb[i * N] ← RAdd.tm⟨1, N, K⟩(yb[i * N], r1)
    loop t < b
      loop i < W
        gk[i * N] ← MatMulT.tm⟨1, C2, 1, N, K⟩(g0, kb[(kE + (i * J2 + 2 * t) * C2) * N])
      tg2 ← RotBlocks.tm⟨W, N, K, 2 ^ t, 0⟩(gk)
      yb ← RSub.tm⟨W, N, K⟩(yb, tg2)
      loop i < W
        gk[i * N] ← MatMulT.tm⟨1, C2, 1, N, K⟩(g0, kb[(kE + (i * J2 + 2 * t + 1) * C2) * N])
      tg2 ← RotBlocks.tm⟨W, N, K, 2 ^ t, 1⟩(gk)
      yb ← RSub.tm⟨W, N, K⟩(yb, tg2)
    r1 ← VecMat.tm⟨C2, 1, N, K⟩(Acur, kb[kL * N])
    yb ← RAdd.tm⟨1, N, K⟩(yb, r1)
  algorithm init (x xl) → (sel)
    iaB, ivB, iad, ivd, iaH, ivH ← ParseInst.tm⟨S, kk, Nx, Wq, BC * N, J2 * C2 * N, N, K⟩(x, xl)
    one ← MonoMul.tm⟨N, K, 1, 0⟩(zbit)
    e10[0 +: N] ← one[0 +: N]
    e01[N +: N] ← one[0 +: N]
    g0 ← ScaleG.tm⟨1, N, K⟩(one, e10)
    g1 ← ScaleG.tm⟨1, N, K⟩(one, e01)
    Mn ← tmConst⟨Wq, Lmpk⟩()
    Cn ← tmConst⟨Wq, Lct⟩()
    Kn ← tmConst⟨Wq, Lsk⟩()
    oneW ← tmConst⟨Wq, 1⟩()
  algorithm sel (q ql) → (ans al)
    ok, xb2 ← DecodeAttr.tm⟨kk, L, Wq⟩(q, ql)
    go ← tmAndNot(ok, sel)
    mpk2[BC * N] ← SampleU.tm⟨BC, N, K⟩()
    hh2 ← SampleU.tm⟨J2 * C2, N, K⟩()
    mpk2[(od + 1) * N] ← SampleU.tm⟨1, N, K⟩()
    ct2[cca * N] ← SampleFlood.tm⟨b * CD, N, K, fl⟩()
    ct2[ccb * N] ← SampleFlood.tm⟨kk * C2, N, K, fl⟩()
    ct2[cci * N] ← SampleFlood.tm⟨kk * CD, N, K, fl⟩()
    ct2[cc0 * N] ← SampleFlood.tm⟨C2, N, K, fl⟩()
    Z2 ← SampleBit.tm⟨nP * mb, N, K⟩()
    mpk2[0 +: BC * N] ← iaB[0 +: BC * N]
    loop k < J2
      mpk2[(oH + k * M4) * N +: C2 * N] ← iaH[k * C2 * N +: C2 * N]
      mpk2[(oH + k * M4 + C2) * N +: C2 * N] ← hh2[k * C2 * N +: C2 * N]
    mpk2[od * N +: N] ← iad[0 +: N]
    ct2 ← RAdd.tm⟨BC, N, K⟩(ivB, mpk2[BC * N])
    loop k < J2
      x1 ← RSub.tm⟨C2, N, K⟩(ivH[k * C2 * N], g1)
      ct2[(ch + k * C2) * N] ← RAdd.tm⟨C2, N, K⟩(x1, hh2[k * C2 * N])
    ct2[ccm * N] ← RAdd.tm⟨1, N, K⟩(ivd, mpk2[(od + 1) * N])
    hs0 ← MatMulT.tm⟨1, mb, nP, N, K⟩(mpk2, Z2)
    hs1 ← MatMulT.tm⟨1, mb, nP, N, K⟩(mpk2[BC * N], Z2)
    hbz ← MatMulT.tm⟨1, mb, nP, N, K⟩(ct2, Z2)
    mpk2[oA0 * N] ← RAdd.tm⟨C2, N, K⟩(hs0[oR0 * N], g0)
    mpk2[(oA0 + C2) * N] ← RAdd.tm⟨C2, N, K⟩(hs1[oR0 * N], g1)
    ct2[cc0 * N] ← RAdd.tm⟨C2, N, K⟩(hbz[oR0 * N], ct2[cc0 * N])
    loop t < kk
      r1 ← MonoMul.tm⟨N, K, 8, S⟩(xb2[t])
      g2 ← ScaleG.tm⟨1, N, K⟩(r1, e10)
      mpk2[(oa + t * C2) * N] ← RAdd.tm⟨C2, N, K⟩(hs0[t * C2 * N], g2)
      g3 ← ScaleG.tm⟨1, N, K⟩(r1, e01)
      cb ← RSub.tm⟨C2, N, K⟩(hs1[t * C2 * N], hbz[t * C2 * N])
      cb ← RAdd.tm⟨C2, N, K⟩(cb, ct2[(ccb + t * C2) * N])
      ct2[(ccb + t * C2) * N] ← RAdd.tm⟨C2, N, K⟩(cb, g3)
      Cm[0 +: C2 * N] ← mpk2[(oa + t * C2) * N +: C2 * N]
      Cm[C2 * N +: C2 * N] ← ct2[(ccb + t * C2) * N +: C2 * N]
      VA ← GInvT.tm⟨C2, N, K⟩(Cm)
      big2 ← ScaleG.tm⟨G4, N, K⟩(VA, e10)
      mpk2[(oAin + t * AD) * N] ← RAdd.tm⟨CD, N, K⟩(hs0[(oIn + t * CD) * N], big2)
      big2 ← ScaleG.tm⟨G4, N, K⟩(VA, e01)
      mpk2[(oAin + t * AD + CD) * N] ← RAdd.tm⟨CD, N, K⟩(hs1[(oIn + t * CD) * N], big2)
      ct2[(cci + t * CD) * N] ← RAdd.tm⟨CD, N, K⟩(hbz[(oIn + t * CD) * N], ct2[(cci + t * CD) * N])
    loop t < b
      Gc ← Aut.tm⟨M4, N, K, W, 2 ^ t, 0⟩(mpk2[(oH + (2 * t + 1) * M4) * N])
      g2 ← Aut.tm⟨C2, N, K, W, 2 ^ t, 0⟩(ct2[(ch + (2 * t + 1) * C2) * N])
      Gc[C2 * N] ← RSub.tm⟨C2, N, K⟩(Gc[C2 * N], g2)
      VA ← GInvT.tm⟨C2, N, K⟩(Gc)
      big ← Aut.tm⟨CD, N, K, W, 2 ^ t, 0⟩(hs0[(oAu + t * CD) * N])
      big2 ← ScaleG.tm⟨G4, N, K⟩(VA, e10)
      mpk2[(oAaut + t * AD) * N] ← RAdd.tm⟨CD, N, K⟩(big, big2)
      big ← Aut.tm⟨CD, N, K, W, 2 ^ t, 0⟩(hs1[(oAu + t * CD) * N])
      big2 ← ScaleG.tm⟨G4, N, K⟩(VA, e01)
      mpk2[(oAaut + t * AD + CD) * N] ← RAdd.tm⟨CD, N, K⟩(big, big2)
      big ← Aut.tm⟨CD, N, K, W, 2 ^ t, 0⟩(hbz[(oAu + t * CD) * N])
      ct2[(cca + t * CD) * N] ← RAdd.tm⟨CD, N, K⟩(big, ct2[(cca + t * CD) * N])
    ans ← Unpack.tm⟨P * N, K⟩(mpk2)
    mpk ← tmMux⟨P * N, K⟩(go, mpk2, mpk)
    ct ← tmMux⟨Cc * N, K⟩(go, ct2, ct)
    Zm ← tmMux⟨nP * mb * N, K⟩(go, Z2, Zm)
    xb ← tmMux⟨kk, 8⟩(go, xb2, xb)
    sel ← tmOr(sel, go)
    al ← if go then Mn else zw
  algorithm key (q ql) → (ans al)
    vok, tab, mode ← TableParse.tm⟨S, b, kk, L, Wq⟩(q, ql)
    zst, ust, out ← BPRun.tm⟨S, b, kk, kk⟩(tab, xb)
    vok ← if out then vok else out
    vok ← if sel then vok else sel
    Acur[0 +: M4 * N] ← mpk[oA0 * N +: M4 * N]
    loop c < C2
      loop w < mb
        R[(w * C2 + c) * N +: N] ← Zm[((oR0 + c) * mb + w) * N +: N]
    loop i < kk
      SimStep⟨i⟩()
    loop c < C2
      Vr[(nR + c * C2 + c) * N +: N] ← one[0 +: N]
    Vr ← RSub.tm⟨nL * C2, N, K⟩(Vr, R)
    loop t < b
      loop j < 2 ^ t
        VPK⟨t, j⟩()
    loop i < W
      key[i * BC * N] ← SampleBox.tm⟨mb, N, K, bxB⟩()
    key[kE * N] ← SampleBox.tm⟨W * J2 * C2 + C2, N, K, bxB⟩()
    KMul(key, yk)
    tg[0 +: N] ← mpk[od * N +: N]
    tg ← RSub.tm⟨W, N, K⟩(tg, yk)
    zk ← GDec.tm⟨W, N, K⟩(tg)
    loop i < W
      key2[(i * BC + mb) * N +: K * N] ← zk[i * K * N +: K * N]
    KMul(key2, yk2)
    dz ← RSub.tm⟨W, N, K⟩(yk2, tg)
    uu ← GDec.tm⟨W, N, K⟩(dz)
    loop i < W
      up[0 +: K * N] ← uu[i * K * N +: K * N]
      tT ← MatMulT.tm⟨nLp, C2, 1, N, K⟩(Vr[i * nV * N], up)
      Tx ← RAdd.tm⟨nLp, N, K⟩(Tx, tT)
    loop i < W
      key[i * BC * N] ← RSub.tm⟨mb, N, K⟩(key[i * BC * N], Tx[i * mb * N])
      key[(i * BC + mb) * N +: K * N] ← zk[i * K * N +: K * N]
    key[kE * N] ← RSub.tm⟨W * J2 * C2 + C2, N, K⟩(key[kE * N], Tx[W * mb * N])
    bok ← InBox.tm⟨W * J2 * C2 + C2, N, K, bxB, shB⟩(key[kE * N])
    loop i < W
      tok ← InBox.tm⟨mb, N, K, bxB, shB⟩(key[i * BC * N])
      bok ← if tok then bok else tok
    key ← Mask.tm⟨KC * N, K⟩(bok, key)
    ans ← Unpack.tm⟨P * N, K⟩(mpk)
    ans[Lmpk] ← Unpack.tm⟨KC * N, K⟩(key)
    al ← if vok then Kn else zw
  algorithm chal (q ql) → (ans al)
    ok ← tmEqW⟨Wq⟩(ql, oneW)
    mu1 ← q[0]
    acc ← EncBit.tm⟨N, K⟩(mu1)
    ct2[0 +: Cc * N] ← ct[0 +: Cc * N]
    ct2[ccm * N] ← RAdd.tm⟨1, N, K⟩(ct2[ccm * N], acc)
    ans ← Unpack.tm⟨Cc * N, K⟩(ct2)
    tt ← tmAnd(ok, sel)
    go ← tmAndNot(tt, used)
    used ← tmOr(used, go)
    al ← if go then Cn else zw

end AdvancedCryptography.ExpLUT.Red

import SigabaNeoStd.Lattices.GPU.Run.Coin

/-! Static ABI parameters and raw little-endian word results shared by the mxx RNS kernels. -/
namespace SigabaNeo.Lattices.GPU
open PtxSym SigabaNeo.Hardware

structure RnsLimbParam where
  N : ℕ
  q : ℕ
  w : ℕ
  deriving DecidableEq, Repr

structure RnsConvParam where
  N    : ℕ
  qSrc : ℕ
  wSrc : ℕ
  qDst : ℕ
  wDst : ℕ
  deriving DecidableEq, Repr

structure RnsModDownParam where
  N  : ℕ
  qk : ℕ
  M  : ℕ
  t  : ℕ
  w  : ℕ
  deriving DecidableEq, Repr

structure RnsDecode2Param where
  N     : ℕ
  q0    : ℕ
  q1    : ℕ
  t     : ℕ
  scale : ℕ
  w     : ℕ
  deriving DecidableEq, Repr

structure RnsCbdParam where
  N   : ℕ
  q   : ℕ
  eta : ℕ
  w   : ℕ
  deriving DecidableEq, Repr

structure RnsUniformParam where
  N      : ℕ
  q      : ℕ
  w      : ℕ
  trials : ℕ
  deriving DecidableEq, Repr

def rnsLimbFits (p : RnsLimbParam) : Prop :=
  1 ≤ p.N ∧ p.N ≤ 65536 ∧ 3 ≤ p.q ∧ 2 * p.q ≤ 2 ^ p.w ∧ p.w = 64

def rnsBaseLiftFits (p : RnsConvParam) : Prop :=
  1 ≤ p.N ∧ p.N ≤ 65536 ∧ 3 ≤ p.qSrc ∧ 3 ≤ p.qDst ∧
  2 * p.qSrc ≤ 2 ^ p.wSrc ∧ 2 * p.qDst ≤ 2 ^ p.wDst ∧ p.wSrc = 64 ∧ p.wDst = 64

def rnsCenteredLiftModFits (p : RnsConvParam) : Prop :=
  1 ≤ p.N ∧ p.N ≤ 65536 ∧ 3 ≤ p.qSrc ∧ 3 ≤ p.qDst ∧ p.qSrc ≤ p.qDst ∧
  2 * p.qSrc ≤ 2 ^ p.wSrc ∧ 2 * p.qDst ≤ 2 ^ p.wDst ∧ p.wSrc = 64 ∧ p.wDst = 64

def rnsModDownLimbFits (p : RnsModDownParam) : Prop :=
  1 ≤ p.N ∧ p.N ≤ 65536 ∧ 3 ≤ p.qk ∧ 3 ≤ p.M ∧ 3 ≤ p.t ∧
  p.t < p.qk ∧ p.t < p.M ∧ Nat.Coprime p.t p.M ∧ Nat.Coprime p.M p.qk ∧
  2 * p.qk ≤ 2 ^ p.w ∧ 2 * p.M ≤ 2 ^ p.w ∧ p.w = 64

def rnsDecode2LimbFits (p : RnsDecode2Param) : Prop :=
  1 ≤ p.N ∧ p.N ≤ 65536 ∧ 3 ≤ p.q0 ∧ 3 ≤ p.q1 ∧ 3 ≤ p.t ∧
  p.q0 % 2 = 1 ∧ p.q1 % 2 = 1 ∧ Nat.Coprime p.q0 p.q1 ∧
  p.t < p.q0 ∧ p.scale < p.t ∧
  2 * p.q0 ≤ 2 ^ p.w ∧ 2 * p.q1 ≤ 2 ^ p.w ∧ p.w = 64

def rnsCbdSampleFits (p : RnsCbdParam) : Prop :=
  1 ≤ p.N ∧ p.N ≤ 65536 ∧ 3 ≤ p.q ∧ 1 ≤ p.eta ∧ 2 * p.eta < p.q ∧ p.eta ≤ 256 ∧
  2 * p.q ≤ 2 ^ p.w ∧ p.w = 64

def rnsUniformSampleFits (p : RnsUniformParam) : Prop :=
  1 ≤ p.N ∧ p.N ≤ 65536 ∧ 3 ≤ p.q ∧ p.q % 2 = 1 ∧ 2 * p.q ≤ 2 ^ p.w ∧ p.w = 64 ∧
  1 ≤ p.trials ∧ p.trials ≤ 512

def cbdHalfBytes (eta : ℕ) : ℕ := (eta + 7) / 8

def cbdCoinBytes (N eta : ℕ) : ℕ := N * (2 * cbdHalfBytes eta)

def uniformLimit (w q : ℕ) : ℕ := (2 ^ w / q) * q

/-- Exact raw word computed by `bgv_rns_centered_lift_mod` on little-endian `u64` word `x`. -/
def rawCenteredLiftWord (qSrc qDst x : UInt64) : UInt64 :=
  x + (if (x + x).toNat < qSrc.toNat then 0 else qDst - qSrc)

/-- Output byte array produced by `bgv_rns_centered_lift_mod` on an arbitrary raw `8 * N`-byte input. -/
def rawCenteredLiftOut (N : ℕ) (qSrc qDst : UInt64) (aView : ByteArray) : ByteArray :=
  ofWords N fun k =>
    let xv := (readU64LE aView (8 * k)).getD 0
    rawCenteredLiftWord qSrc qDst xv

theorem rawCenteredLiftOut_size (N : ℕ) (qSrc qDst : UInt64) (aView : ByteArray) :
    (rawCenteredLiftOut N qSrc qDst aView).size = 8 * N := by
  simp [rawCenteredLiftOut, ofWords_size]

/-- Output byte array produced by `bgv_rns_base_lift` on arbitrary raw `8 * N`-byte input. -/
def rawBaseLiftOut (N : ℕ) (pow2s s d v : UInt64) (aView : ByteArray) : ByteArray :=
  ofWords N fun k =>
    let av := (readU64LE aView (8 * k)).getD 0
    remWord64 pow2s s d v av

theorem rawBaseLiftOut_size (N : ℕ) (pow2s s d v : UInt64) (aView : ByteArray) :
    (rawBaseLiftOut N pow2s s d v aView).size = 8 * N := by
  simp [rawBaseLiftOut, ofWords_size]

/-- Output byte array produced by `bgv_rns_scale` on arbitrary raw `8 * N`-byte input. -/
def rawScaleOut (N : ℕ) (c pow2s s d v : UInt64) (aView : ByteArray) : ByteArray :=
  ofWords N fun k =>
    let av := (readU64LE aView (8 * k)).getD 0
    mulRemWord64 pow2s s d v av c

theorem rawScaleOut_size (N : ℕ) (c pow2s s d v : UInt64) (aView : ByteArray) :
    (rawScaleOut N c pow2s s d v aView).size = 8 * N := by
  simp [rawScaleOut, ofWords_size]

/-- One inner-loop multiply-accumulate step of `bgv_rns_negacyclic_mul`. -/
def rawMulStepWord (q pow2s s d v av bv acc : UInt64) (wrap : Bool) : UInt64 :=
  let term := mulRemWord64 pow2s s d v bv av
  if wrap then
    (acc - term) + (if acc.toNat < term.toNat then q else 0)
  else
    let sum := term + acc
    sum - (if sum.toNat < q.toNat then 0 else q)

/-- Accumulator after `j` inner iterations for output index `k`. -/
def mulAccWords (N k : ℕ) (q pow2s s d v : UInt64) (aView bView : ℕ → UInt64) : ℕ → UInt64
  | 0 => 0
  | j + 1 =>
      let acc := mulAccWords N k q pow2s s d v aView bView j
      let av := aView j
      let bIdx := if k < j then k + N - j else k - j
      let bv := bView bIdx
      rawMulStepWord q pow2s s d v av bv acc (decide (k < j))

abbrev rawMulAcc (N k : ℕ) (q pow2s s d v : UInt64) (aView bView : ByteArray) : ℕ → UInt64 :=
  mulAccWords N k q pow2s s d v (wordAt aView) (wordAt bView)

/-- Output byte array produced by `bgv_rns_negacyclic_mul` on arbitrary raw `8 * N`-byte inputs. -/
def rawMulOut (N : ℕ) (q pow2s s d v : UInt64) (aView bView : ByteArray) : ByteArray :=
  ofWords N fun k =>
    let w := rawMulAcc N k q pow2s s d v aView bView N
    w

theorem rawMulOut_size (N : ℕ) (q pow2s s d v : UInt64) (aView bView : ByteArray) :
    (rawMulOut N q pow2s s d v aView bView).size = 8 * N := by
  simp [rawMulOut, ofWords_size]

/-- Exact 64-bit word computation of `bgv_rns_mod_down_limb`. -/
def rawModDownWord (qk t tInvM mInvQk hM pow2sM sM dM vM pow2sK sK dK vK xk xm : UInt64) : UInt64 :=
  let pLo := xm * tInvM
  let pHi := UInt64.ofNat (xm.toNat * tInvM.toNat / 2 ^ 64)
  let sLo := pLo + hM
  let c : UInt64 := if sLo.toNat < pLo.toNat then 1 else 0
  let sHi := pHi + c
  let u0M := sLo * pow2sM
  let u1M := sHi * pow2sM + UInt64.ofNat (sLo.toNat * pow2sM.toNat / 2 ^ 64)
  let u := remU128NormLimb u1M u0M sM dM vM
  let diff := if hM.toNat ≤ u.toNat then u - hM else hM - u
  let dModK := remWord64 pow2sK sK dK vK diff
  let term := mulRemWord64 pow2sK sK dK vK dModK t
  let adj :=
    if hM.toNat ≤ u.toNat then
      (xk - term) + (if xk.toNat < term.toNat then qk else 0)
    else
      let sum := term + xk
      sum - (if sum.toNat < qk.toNat then 0 else qk)
  mulRemWord64 pow2sK sK dK vK adj mInvQk

/-- Raw output byte array of `bgv_rns_mod_down_limb` on arbitrary `8 * N`-byte inputs. -/
def rawModDownOut (p : RnsModDownParam) (xkView xmView : ByteArray) : ByteArray :=
  let tInvM := UInt64.ofNat (Nat.gcdA p.t p.M % (p.M : ℤ) |>.toNat)
  let mInvQk := UInt64.ofNat (Nat.gcdA p.M p.qk % (p.qk : ℤ) |>.toNat)
  let mpM := modNormParams p.M
  let mpK := modNormParams p.qk
  ofWords p.N fun k =>
    let xk := (readU64LE xkView (8 * k)).getD 0
    let xm := (readU64LE xmView (8 * k)).getD 0
    let w := rawModDownWord (UInt64.ofNat p.qk) (UInt64.ofNat p.t) tInvM mInvQk
      (UInt64.ofNat (p.M / 2)) mpM.pow2s mpM.s mpM.d mpM.v mpK.pow2s mpK.s mpK.d mpK.v xk xm
    w

theorem rawModDownOut_size (p : RnsModDownParam) (xkView xmView : ByteArray) :
    (rawModDownOut p xkView xmView).size = 8 * p.N := by
  simp [rawModDownOut, ofWords_size]

/-- Exact 64-bit word computation of `bgv_rns_decode_2limb`. -/
def rawDecode2Word (q0 q1 t scale q0InvQ1 q0ModT q01ModT h1
    pow2s1 s1 d1 v1 pow2sT sT dT vT a0 a1 : UInt64) : UInt64 :=
  let a0ModQ1 := remWord64 pow2s1 s1 d1 v1 a0
  let diff := (a1 - a0ModQ1) + (if a1.toNat < a0ModQ1.toNat then q1 else 0)
  let k := mulRemWord64 pow2s1 s1 d1 v1 diff q0InvQ1
  let a0ModT := remWord64 pow2sT sT dT vT a0
  let kModT := remWord64 pow2sT sT dT vT k
  let q0kModT := mulRemWord64 pow2sT sT dT vT kModT q0ModT
  let wSum := q0kModT + a0ModT
  let wModT := wSum - (if wSum.toNat < t.toNat then 0 else t)
  let isNonneg := decide (k.toNat < h1.toNat) || (decide (k = h1) && decide ((a0 + a0).toNat < q0.toNat))
  let cModT :=
    if isNonneg then wModT
    else (wModT - q01ModT) + (if wModT.toNat < q01ModT.toNat then t else 0)
  mulRemWord64 pow2sT sT dT vT cModT scale

/-- Raw output byte array of `bgv_rns_decode_2limb` on arbitrary `8 * N`-byte inputs. -/
def rawDecode2Out (p : RnsDecode2Param) (a0View a1View : ByteArray) : ByteArray :=
  let q0InvQ1 := UInt64.ofNat (Nat.gcdA p.q0 p.q1 % (p.q1 : ℤ) |>.toNat)
  let q0ModT := UInt64.ofNat (p.q0 % p.t)
  let q01ModT := UInt64.ofNat ((p.q0 * p.q1) % p.t)
  let h1 := UInt64.ofNat (p.q1 / 2)
  let mp1 := modNormParams p.q1
  let mpT := modNormParams p.t
  ofWords p.N fun k =>
    let a0 := (readU64LE a0View (8 * k)).getD 0
    let a1 := (readU64LE a1View (8 * k)).getD 0
    let w := rawDecode2Word (UInt64.ofNat p.q0) (UInt64.ofNat p.q1) (UInt64.ofNat p.t)
      (UInt64.ofNat p.scale) q0InvQ1 q0ModT q01ModT h1
      mp1.pow2s mp1.s mp1.d mp1.v mpT.pow2s mpT.s mpT.d mpT.v a0 a1
    w

theorem rawDecode2Out_size (p : RnsDecode2Param) (a0View a1View : ByteArray) :
    (rawDecode2Out p a0View a1View).size = 8 * p.N := by
  simp [rawDecode2Out, ofWords_size]

/-- Sum of the first `cnt` LSB-first bits of `r` starting at byte offset `baseByte`. -/
def cbdBitSum (r : ByteArray) (baseByte cnt : ℕ) : ℕ :=
  coinSum r (8*baseByte) cnt

theorem cbdBitSum_succ (r : ByteArray) (baseByte cnt : ℕ) :
    cbdBitSum r baseByte (cnt + 1) =
      cbdBitSum r baseByte cnt +
      (((r.data.getD (baseByte + cnt / 8) 0).toNat >>> (cnt % 8)) &&& 1) := by
  unfold cbdBitSum
  rw [coinSum, Nat.add_comm, coinBit, show (8*baseByte + cnt)/8 = baseByte + cnt/8 by omega,
    show (8*baseByte + cnt)%8 = cnt%8 by omega]

theorem cbdBitSum_le (r : ByteArray) (baseByte cnt : ℕ) : cbdBitSum r baseByte cnt ≤ cnt :=
  coinSum_le r _ _

/-- Raw `u64` output word for coefficient `k` computed by `bgv_rns_cbd_sample`. -/
def rawCbdWord (q eta halfBytes : ℕ) (r : ByteArray) (k : ℕ) : UInt64 :=
  let pos := cbdBitSum r (2 * k * halfBytes) eta
  let neg := cbdBitSum r (2 * k * halfBytes + halfBytes) eta
  UInt64.ofNat (if neg ≤ pos then pos - neg else q + pos - neg)

/-- Raw `8 * p.N`-byte output buffer produced by `bgv_rns_cbd_sample`. -/
def rawCbdOut (p : RnsCbdParam) (r : ByteArray) : ByteArray :=
  ofWords p.N (fun i => rawCbdWord p.q p.eta (cbdHalfBytes p.eta) r i)

/-- Single-coefficient trial scan matching the hardware loop (`found : Bool, val : UInt64`). -/
def uniformTrialStep (q : ℕ) (lim : UInt64) (coins : ByteArray) (baseIdx : ℕ)
    (acc : Bool × UInt64) (t : ℕ) : Bool × UInt64 :=
  if acc.1 then acc
  else
    let u := (readU64LE coins (8 * (baseIdx + t))).getD 0
    if u.toNat < lim.toNat then
      let mp := modNormParams q
      (true, remWord64 mp.pow2s mp.s mp.d mp.v u)
    else acc

def uniformCoeffRaw (q : ℕ) (lim : UInt64) (coins : ByteArray) (baseIdx trials : ℕ) : Bool × UInt64 :=
  (List.range trials).foldl (uniformTrialStep q lim coins baseIdx) (false, 0)

theorem uniformCoeffRaw_zero (q : ℕ) (lim : UInt64) (coins : ByteArray) (baseIdx : ℕ) :
    uniformCoeffRaw q lim coins baseIdx 0 = (false, 0) := rfl

theorem uniformCoeffRaw_succ (q : ℕ) (lim : UInt64) (coins : ByteArray) (baseIdx t : ℕ) :
    uniformCoeffRaw q lim coins baseIdx (t + 1) =
      uniformTrialStep q lim coins baseIdx (uniformCoeffRaw q lim coins baseIdx t) t := by
  unfold uniformCoeffRaw
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Whether any coefficient `i < k` failed all `trials` rejection draws. -/
def uniformAbortedPrefix (p : RnsUniformParam) (coins : ByteArray) (k : ℕ) : Bool :=
  (List.range k).any fun i =>
    !(uniformCoeffRaw p.q (UInt64.ofNat (uniformLimit p.w p.q)) coins (i * p.trials) p.trials).1

theorem uniformAbortedPrefix_zero (p : RnsUniformParam) (coins : ByteArray) :
    uniformAbortedPrefix p coins 0 = false := rfl

theorem uniformAbortedPrefix_succ (p : RnsUniformParam) (coins : ByteArray) (k : ℕ) :
    uniformAbortedPrefix p coins (k + 1) =
      (uniformAbortedPrefix p coins k ||
        !(uniformCoeffRaw p.q (UInt64.ofNat (uniformLimit p.w p.q)) coins (k * p.trials) p.trials).1) := by
  unfold uniformAbortedPrefix
  rw [List.range_succ, List.any_append]
  simp

/-- Raw `8 * p.N`-byte output buffer produced by `bgv_rns_uniform_sample`. -/
def rawUniformOut (p : RnsUniformParam) (coins : ByteArray) : ByteArray :=
  ofWords p.N fun i =>
    (uniformCoeffRaw p.q (UInt64.ofNat (uniformLimit p.w p.q)) coins (i * p.trials) p.trials).2

/-- Hardware status code (`0` if all coefficients accepted, `1` if any aborted). -/
def rawUniformStatus (p : RnsUniformParam) (coins : ByteArray) : UInt32 :=
  if uniformAbortedPrefix p coins p.N then 1 else 0

end SigabaNeo.Lattices.GPU

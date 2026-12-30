import SigabaNeoStd.Lattices.GPU.Run.Check
import SigabaNeoStd.GPU.PTX.Launch
import SigabaNeoStd.Lattices.GPU.Decode.Mul
import SigabaNeoStd.Lattices.GPU.Run.Words

/-! Execution of the `matrixMul` kernel: one negacyclic sum per output word, or the gadget column of
the bootstrapping key. -/
namespace SigabaNeo.Lattices.GPU

def wrapIdx (j t : ℕ) : ℕ := (j + 1024 - t) % 1024

open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

private theorem kernel_ok : KernelOk matrixMul_prog.decoded matrixMul_kernel.body
    "tfhe_matrix_mul_param_0" "tfhe_matrix_mul_param_1" "tfhe_matrix_mul_param_2"
    "tfhe_matrix_mul_param_3" "tfhe_matrix_mul_param_4" "tfhe_matrix_mul_param_5" := by
  check_abi matrixMul_prog matrixMul_kernel

/-! ## Index arithmetic -/


private theorem wrap_ofNat {j t : ℕ} (hj : j < 1024) (ht : t < 1024) :
    shl64 (UInt64.ofNat j - UInt64.ofNat t) (UInt64.ofNat 1) &&& UInt64.ofNat 2046 =
      UInt64.ofNat (2 * wrapIdx j t) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, shl64, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
    show Nat.min (1 % 2 ^ 64 % 2 ^ 32) 64 = 1 by decide, UInt64.toNat_sub,
    UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_mod, Nat.shiftLeft_eq,
    show 2046 % 2 ^ 64 = 1023 <<< 1 by decide]
  generalize hy : (2 ^ 64 - t % 2 ^ 64 + j % 2 ^ 64) % 2 ^ 64 = y
  have h1 : y * 2 ^ 1 % 2 ^ 64 = (y % 2 ^ 63) <<< 1 := by rw [Nat.shiftLeft_eq]; omega
  rw [h1, ← Nat.shiftLeft_and_distrib, show 1023 = 2 ^ 10 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftLeft_eq]
  unfold wrapIdx
  omega

private theorem dec_step (x : UInt64) (t : ℕ) :
    x - UInt64.ofNat t + UInt64.ofNat 18446744073709551615 = x - UInt64.ofNat (t + 1) := by
  rw [UInt64.ofNat_add, show UInt64.ofNat 18446744073709551615 = -UInt64.ofNat 1 by decide]
  simp only [UInt64.sub_eq_add_neg, UInt64.neg_add, UInt64.add_assoc]

private theorem lt_flag {j t : ℕ} (hj : j < 1024) (ht : t < 1024) (x y : UInt64) :
    (if (if (UInt64.ofNat j).toNat < (UInt64.ofNat t).toNat then (1 : UInt64) else 0) = 0 then x else y) =
      if j < t then y else x := by
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  split_ifs <;> first | rfl | contradiction

/-! ## The negacyclic sums -/

/-- Term `t` before the bit is applied. The wrapped coefficients are subtracted from `M`. -/
def mulTerm (a : ℕ → UInt64) (M : UInt64) (x j t : ℕ) : UInt64 :=
  if j < t then M - a (x + 2 * wrapIdx j t) else a (x + 2 * wrapIdx j t)

def mulAcc (a s : ℕ → UInt64) (M : UInt64) (x y j : ℕ) : ℕ → UInt64
  | 0 => 0
  | t + 1 => mulTerm a M x j t * s (y + t) + mulAcc a s M x y j t

/-- Strides of a product: the column shift, the row stride of the matrix, and the row and coefficient
strides of the bits. -/
structure MulShape where
  e : ℕ
  A : ℕ
  R : ℕ
  J : ℕ

/-- Coefficient, first matrix entry and first bit of word `k`. -/
def MulShape.coeff (S : MulShape) (k : ℕ) : ℕ := k % 2 ^ S.e / 2
def MulShape.word (S : MulShape) (k : ℕ) : ℕ := k / 2 ^ S.e * S.A + k % 2
def MulShape.bit (S : MulShape) (k : ℕ) : ℕ := k / 2 ^ S.e * S.R + S.coeff k * S.J

/-- One output word. -/
def mulWord (S : MulShape) (K : ℕ) (m0 r0 m1 r1 : UInt64) (a s : ℕ → UInt64) (k : ℕ) : UInt64 :=
  remSmall (pick k m0 m1) (pick k r0 r1)
    (mulAcc a s (shl64 (pick k m0 m1) (UInt64.ofNat 16)) (S.word k) (S.bit k) (S.coeff k) K)

private def mlOuter (N K : ℕ) (S : MulShape) (m0 r0 m1 r1 aA sA oA : UInt64) (k : ℕ) : SymRegs :=
  [(5, UInt64.ofNat N), (13, UInt64.ofNat K), (26, 0), (8, aA), (10, sA), (12, oA),
   (27, UInt64.ofNat (2 ^ S.e - 1)), (35, UInt64.ofNat S.e), (28, UInt64.ofNat S.A), (29, UInt64.ofNat S.R),
   (30, UInt64.ofNat S.J), (31, m0), (32, r0), (33, m1), (34, r1), (36, UInt64.ofNat k)]

private def mlInner (N K : ℕ) (S : MulShape) (m0 r0 m1 r1 aA sA oA : UInt64) (k t : ℕ) (acc : UInt64) : SymRegs :=
  (38, UInt64.ofNat (S.coeff k)) :: (40, if UInt64.ofNat k &&& UInt64.ofNat 1 = UInt64.ofNat 0 then 1 else 0) ::
    (41, pick k m0 m1) :: (44, UInt64.ofNat (S.word k)) :: (47, shl64 (pick k m0 m1) (UInt64.ofNat 16)) ::
    (50, sA + UInt64.ofNat (8 * (S.bit k + t))) :: (51, UInt64.ofNat (S.coeff k) - UInt64.ofNat t) :: (52, acc) ::
    (53, UInt64.ofNat t) :: mlOuter N K S m0 r0 m1 r1 aA sA oA k

variable {T : Type} [Subsingleton T] [Inhabited T] {P : Prog T Nat Nat Loc Reg} {WL : Loc → Prop}
  {N K : ℕ} {S : MulShape} {m0 r0 m1 r1 aA sA oA : UInt64}

private theorem ml_inner_step (hK : K ≤ 1024) {a s : ℕ → UInt64} {k t : ℕ} {acc : UInt64} (ht : t < K)
    (hj : S.coeff k < 1024) (hx : S.word k < 2 ^ 59)
    (hC : (P.env default).code = matrixMul_kernel.body)
    (ha : RdG P WL (aA + UInt64.ofNat (8 * (S.word k + 2 * wrapIdx (S.coeff k) t))) (a (S.word k + 2 * wrapIdx (S.coeff k) t)))
    (hs : RdG P WL (sA + UInt64.ofNat (8 * (S.bit k + t))) (s (S.bit k + t)))
    {st : TState Reg} (h : Abs st 56 (mlInner N K S m0 r0 m1 r1 aA sA oA k t acc)) :
    ∃ st', Reach P WL st st' [] ∧
      Abs st' (if t + 1 < K then 56 else 73) (mlInner N K S m0 r0 m1 r1 aA sA oA k (t + 1)
        (mulTerm a (shl64 (pick k m0 m1) (UInt64.ofNat 16)) (S.word k) (S.coeff k) t * s (S.bit k + t) + acc)) := by
  have hw : wrapIdx (S.coeff k) t < 1024 := Nat.mod_lt _ (by decide)
  obtain ⟨s1, q1, h1⟩ := h.block hC 16 [a (S.word k + 2 * wrapIdx (S.coeff k) t), s (S.bit k + t)]
    ((65, if t + 1 < K then 1 else 0) :: mlInner N K S m0 r0 m1 r1 aA sA oA k (t + 1)
      (mulTerm a (shl64 (pick k m0 m1) (UInt64.ofNat 16)) (S.word k) (S.coeff k) t * s (S.bit k + t) + acc)) rfl
    ⟨by
      change RdG P WL (aA + shl64 (UInt64.ofNat (S.word k) + (shl64 (UInt64.ofNat (S.coeff k) - UInt64.ofNat t)
        (UInt64.ofNat 1) &&& UInt64.ofNat 2046)) (UInt64.ofNat 3)) _
      rw [wrap_ofNat hj (by omega), ← UInt64.ofNat_add, shl64_ofNat (by omega)]
      exact ha, hs, congrArg some (latch_flag ht (by omega)), rfl, rfl, rfl, rfl, rfl, by
        rw [← Nat.add_assoc]
        exact congrArg some (ptr_step sA (S.bit k + t)), congrArg some (dec_step _ t), by
        unfold mulTerm
        rw [← lt_flag hj (by omega)]
        rfl, congrArg some (idx_step t), by live⟩
  obtain ⟨s2, q2, h2⟩ := h1.latch (WL := WL) hC (t := 56) rfl rfl
  exact ⟨s2, q1.andThen q2, h2.tail rfl⟩

private theorem ml_outer_step (hN' : N < 2 ^ 32) (hK0 : 0 < K) (hK : K ≤ 1024) (he0 : 0 < S.e) (he : S.e ≤ 11) (hA : S.A < 2 ^ 26)
    (hR : S.R < 2 ^ 26) (hJ : S.J < 2 ^ 26) {Ma Ms k : ℕ} (hk : k < N)
    (hC : (P.env default).code = matrixMul_kernel.body) (a s : ℕ → UInt64)
    (ha : ∀ i < Ma, RdG P WL (aA + UInt64.ofNat (8 * i)) (a i))
    (hs : ∀ i < Ms, RdG P WL (sA + UInt64.ofNat (8 * i)) (s i))
    (hMa : ∀ t < K, S.word k + 2 * wrapIdx (S.coeff k) t < Ma) (hMs : ∀ t < K, S.bit k + t < Ms)
    (hwr : WrG P WL (oA + UInt64.ofNat (8 * k)) k)
    {st : TState Reg} (h : Abs st 39 (mlOuter N K S m0 r0 m1 r1 aA sA oA k)) :
    ∃ st', Reach P WL st st' [(k, mulWord S K m0 r0 m1 r1 a s k)] ∧
      Abs st' (if k + 1 < N then 39 else 83) (mlOuter N K S m0 r0 m1 r1 aA sA oA (k + 1)) := by
  have hj : S.coeff k < 1024 := by
    have h1 : k % 2 ^ S.e < 2 ^ S.e := Nat.mod_lt _ (by positivity)
    have h2 : 2 ^ S.e ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) he
    unfold MulShape.coeff
    omega
  have hq : k / 2 ^ S.e < 2 ^ 32 := (Nat.div_le_self _ _).trans_lt (hk.trans hN')
  have hx : S.word k < 2 ^ 59 := by
    have h1 : k / 2 ^ S.e * S.A ≤ 2 ^ 32 * 2 ^ 26 := Nat.mul_le_mul hq.le hA.le
    unfold MulShape.word
    omega
  have hy : S.bit k < 2 ^ 60 := by
    have h1 : k / 2 ^ S.e * S.R ≤ 2 ^ 32 * 2 ^ 26 := Nat.mul_le_mul hq.le hR.le
    have h2 : S.coeff k * S.J ≤ 1024 * 2 ^ 26 := Nat.mul_le_mul hj.le hJ.le
    unfold MulShape.bit
    omega
  have hk' : k < 2 ^ 64 := by omega
  have ej : shrw 64 (UInt64.ofNat k &&& UInt64.ofNat (2 ^ S.e - 1)) (UInt64.ofNat 1) = UInt64.ofNat (S.coeff k) := by
    rw [and_low k (e := S.e) (by omega), shr_ofNat ((Nat.mod_le _ _).trans_lt hk') (by decide)]
    rfl
  have er : shrw 64 (UInt64.ofNat k) (UInt64.ofNat S.e) = UInt64.ofNat (k / 2 ^ S.e) := shr_ofNat hk' (by omega)
  obtain ⟨s1, q1, h1⟩ := h.block hC 17 [] (mlInner N K S m0 r0 m1 r1 aA sA oA k 0 0) rfl
    ⟨congrArg some ej, rfl, congrArg some (even_flag k m0 m1), by
      change some (shrw 64 (UInt64.ofNat k) (UInt64.ofNat S.e) * UInt64.ofNat S.A + (UInt64.ofNat k &&& UInt64.ofNat 1)) = _
      rw [er, odd_ofNat k, ← UInt64.ofNat_mul, ← UInt64.ofNat_add]
      rfl, congrArg (fun z => some (shl64 z (UInt64.ofNat 16))) (even_flag k m0 m1), by
      change some (sA + shl64 (shrw 64 (UInt64.ofNat k) (UInt64.ofNat S.e) * UInt64.ofNat S.R +
        shrw 64 (UInt64.ofNat k &&& UInt64.ofNat (2 ^ S.e - 1)) (UInt64.ofNat 1) * UInt64.ofNat S.J) (UInt64.ofNat 3)) = _
      rw [er, ej, ← UInt64.ofNat_mul, ← UInt64.ofNat_mul, ← UInt64.ofNat_add]
      exact congrArg (fun z => some (sA + z)) (shl64_ofNat hy), by
      have e : UInt64.ofNat (S.coeff k) - UInt64.ofNat 0 = UInt64.ofNat (S.coeff k) := UInt64.sub_zero _
      rw [e]
      exact congrArg some ej, by live⟩
  obtain ⟨s2, q2, h2⟩ := Reach.loop0 (P := P) (WL := WL) (n := K)
    (fun t st => Abs st (if t < K then 56 else 73) (mlInner N K S m0 r0 m1 r1 aA sA oA k t
      (mulAcc a s (shl64 (pick k m0 m1) (UInt64.ofNat 16)) (S.word k) (S.bit k) (S.coeff k) t)))
    (fun t ht st hst => ml_inner_step hK ht hj hx hC (ha _ (hMa t ht)) (hs _ (hMs t ht))
      (by rwa [ite_eq_left ht] at hst)) (by rw [ite_eq_left hK0]; exact h1)
  rw [ite_eq_right (Nat.lt_irrefl K)] at h2
  obtain ⟨s3, q3, h3⟩ := h2.block hC 6 []
    ((71, oA + UInt64.ofNat (8 * k)) :: (69, mulWord S K m0 r0 m1 r1 a s k) :: mlOuter N K S m0 r0 m1 r1 aA sA oA k) rfl
    ⟨by rw [← shl64_ofNat (show k < 2 ^ 60 by omega)]; rfl, by
      unfold mulWord remSmall
      rw [← even_flag k r0 r1]
      rfl, by live⟩
  obtain ⟨s4, q4, h4⟩ := h3.store hC k rfl rfl rfl hwr
  obtain ⟨s5, q5, h5⟩ := h4.block hC 2 []
    ((72, if k + 1 < N then 1 else 0) :: mlOuter N K S m0 r0 m1 r1 aA sA oA (k + 1)) rfl
    ⟨congrArg some (latch_flag hk hN'), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      congrArg some (idx_step k), trivial⟩
  obtain ⟨s6, q6, h6⟩ := h5.latch (WL := WL) hC (t := 39) rfl rfl
  exact ⟨s6, q1.andThen (q2.andThen (q3.andThen ((q4.andThen' q5).andThen' q6))), h6.tail rfl⟩

theorem mul_terminates {N K : ℕ} (S : MulShape) (hN : 0 < N) (hN' : N < 2 ^ 32) (hK0 : 0 < K) (hK : K ≤ 1024)
    (he0 : 0 < S.e) (he : S.e ≤ 11) (hA : S.A < 2 ^ 26) (hR : S.R < 2 ^ 26) (hJ : S.J < 2 ^ 26) (m0 r0 m1 r1 : UInt64) {Ma Ms : ℕ}
    (hMa : ∀ k < N, ∀ t < K, S.word k + 2 * wrapIdx (S.coeff k) t < Ma) (hMs : ∀ k < N, ∀ t < K, S.bit k + t < Ms)
    (inViews : Fin 2 → ByteArray) (h0 : (inViews 0).size = 8 * Ma) (h1 : (inViews 1).size = 8 * Ms) :
    ptxSemantics.Terminates matrixMul_prog (some singleThreadPtxConfig)
      [UInt64.ofNat N, UInt64.ofNat S.e, UInt64.ofNat (2 ^ S.e - 1), UInt64.ofNat K, UInt64.ofNat S.A,
        UInt64.ofNat S.R, UInt64.ofNat S.J, m0, r0, m1, r1] 2 1 inViews
      (fun _ => 8) ByteArray.empty (fun _ => 8 * N) (fun _ => 8) 0 [] 0
      (fun _ => ofWords N (mulWord S K m0 r0 m1 r1 (wordAt (inViews 0)) (wordAt (inViews 1)))) := by
  refine terminates_of_reach_sized kernel_ok (N := N) _ ![Ma, Ms] inViews
    (fun i => by fin_cases i; exacts [h0, h1]) ByteArray.empty 0
    (mulWord S K m0 r0 m1 r1 (wordAt (inViews 0)) (wordAt (inViews 1))) _ (ofWords_size _ _) (ofWords_get _ _) ?_
  intro T _ _ P WL pA iD oD inA outA cA sA X st h
  obtain ⟨s1, q1, h1⟩ := h.block X.code 15 [pA, iD, oD, UInt64.ofNat N, inA 0, inA 1, outA, UInt64.ofNat K]
    [(14, 0), (4, pA), (5, UInt64.ofNat N), (8, inA 0), (10, inA 1), (12, outA), (13, UInt64.ofNat K)] rfl
    ⟨X.p0, X.p1, X.p2, X.prm 0 (by simp), X.inD 0, X.inD 1, X.outD, X.prm 3 (by simp),
      congrArg some (nz_flag hK0 (by omega)), by live⟩
  obtain ⟨s2, q2, h2⟩ := h1.fall X.code (t := 84) rfl rfl
  obtain ⟨s3, q3, h3⟩ := h2.block X.code 10 []
    [(24, 0), (15, pA + UInt64.ofNat 8), (16, pA + UInt64.ofNat 16), (17, pA + UInt64.ofNat 32), (18, pA + UInt64.ofNat 40),
      (19, pA + UInt64.ofNat 48), (20, pA + UInt64.ofNat 56), (21, pA + UInt64.ofNat 64), (22, pA + UInt64.ofNat 72),
      (23, pA + UInt64.ofNat 80), (5, UInt64.ofNat N), (8, inA 0), (10, inA 1), (12, outA), (13, UInt64.ofNat K)] rfl
    ⟨congrArg some (nz_flag hN hN'), by live⟩
  obtain ⟨s4, q4, h4⟩ := h3.fall X.code (t := 125) rfl rfl
  obtain ⟨s5, q5, h5⟩ := h4.block X.code 12 [UInt64.ofNat S.e, UInt64.ofNat (2 ^ S.e - 1), UInt64.ofNat S.A,
      UInt64.ofNat S.R, UInt64.ofNat S.J, m0, r0, m1, r1]
    (mlOuter N K S m0 r0 m1 r1 (inA 0) (inA 1) outA 0) rfl
    ⟨X.prm 1 (by simp), X.prm 2 (by simp), X.prm 4 (by simp), X.prm 5 (by simp), X.prm 6 (by simp), X.prm 7 (by simp),
      X.prm 8 (by simp), X.prm 9 (by simp), X.prm 10 (by simp), rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      congrArg some (low32_ofNat (by omega)), by live⟩
  obtain ⟨s6, q6, h6⟩ := Reach.loop (P := P) (WL := WL) (n := N)
    (fun k st => Abs st (if k < N then 39 else 83) (mlOuter N K S m0 r0 m1 r1 (inA 0) (inA 1) outA k)) _
    (fun k hk st hst => ml_outer_step hN' hK0 hK he0 he hA hR hJ hk X.code _ _ (X.rd 0) (X.rd 1) (hMa k hk) (hMs k hk) (X.wr k hk)
      (by rwa [ite_eq_left hk] at hst))
    (by rw [ite_eq_left hN]; exact h5)
  rw [ite_eq_right (Nat.lt_irrefl N)] at h6
  obtain ⟨s7, q7, h7⟩ := h6.jump (WL := WL) X.code (t := 125) rfl
  exact ⟨s7, 125, _, q1.andThen (q2.andThen (q3.andThen (q4.andThen (q5.andThen (q6.andThen' q7))))), h7, Or.inl ⟨rfl, rfl⟩⟩

/-! ## The gadget column -/

/-- Row `r` splits into its key bit and its place among the 12 gadget rows. -/
private theorem row_split {r : ℕ} (hr : r < 2 ^ 32) :
    hi64 (UInt64.ofNat r) (UInt64.ofNat 1537228672809129302) = UInt64.ofNat (r / 12) ∧
      UInt64.ofNat (r / 12) * UInt64.ofNat 18446744073709551604 + UInt64.ofNat r = UInt64.ofNat (r % 12) := by
  constructor
  · unfold hi64
    rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show r < 2 ^ 64 by omega),
      show 1537228672809129302 % 2 ^ 64 = 1537228672809129302 by decide,
      recip_div (m := 12) (by decide) (by decide) (by decide) (by omega)]
  · rw [← UInt64.ofNat_mul, ← UInt64.ofNat_add]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat']
    omega

/-- Bit `t` of a mask. -/
def maskBit (m : ℕ) (t : ℕ) : UInt64 := shrw 64 (UInt64.ofNat m) (low32 (UInt64.ofNat t)) &&& UInt64.ofNat 1

/-- Exponent of the gadget power of row `t`. -/
def powBits (t : ℕ) : UInt64 :=
  low32 (low32 (shrw 64 (UInt64.ofNat 439114364375544000) (low32 (UInt64.ofNat t * UInt64.ofNat 5))) &&& UInt64.ofNat 31)

/-- One output word. The side word selects the secret or the constant half of the rows. -/
def gadWord (side : UInt64) (s : ℕ → UInt64) (k : ℕ) : UInt64 :=
  shl64 (((s (k / 2 ^ 11 / 12) &&&
      (side ||| if (if UInt64.ofNat k &&& UInt64.ofNat 2046 = UInt64.ofNat 0 then (1 : UInt64) else 0) = 0 then UInt64.ofNat 0
        else UInt64.ofNat 1)) &&&
      (side + UInt64.ofNat 1 + maskBit 63 (k / 2 ^ 11 % 12))) &&&
      (UInt64.ofNat k + UInt64.ofNat 1 + maskBit 3640 (k / 2 ^ 11 % 12))) (powBits (k / 2 ^ 11 % 12))

private def gdInv (N : ℕ) (side sA oA : UInt64) (k : ℕ) : SymRegs :=
  [(5, UInt64.ofNat N), (10, sA), (73, side), (75, side + UInt64.ofNat 1), (12, oA + UInt64.ofNat (8 * k)), (76, UInt64.ofNat k)]

private theorem gd_step (hN' : N < 2 ^ 32) {side : UInt64} {k : ℕ} (hk : k < N)
    (hC : (P.env default).code = matrixMul_kernel.body) (s : ℕ → UInt64)
    (hs : RdG P WL (sA + UInt64.ofNat (8 * (k / 2 ^ 11 / 12))) (s (k / 2 ^ 11 / 12)))
    (hwr : WrG P WL (oA + UInt64.ofNat (8 * k)) k)
    {st : TState Reg} (h : Abs st 89 (gdInv N side sA oA k)) :
    ∃ st', Reach P WL st st' [(k, gadWord side s k)] ∧
      Abs st' (if k + 1 < N then 89 else 125) (gdInv N side sA oA (k + 1)) := by
  have hr : k / 2 ^ 11 < 2 ^ 32 := (Nat.div_le_self _ _).trans_lt (hk.trans hN')
  obtain ⟨eq, et⟩ := row_split hr
  have er : shrw 64 (UInt64.ofNat k) (UInt64.ofNat 11) = UInt64.ofNat (k / 2 ^ 11) := shr_ofNat (by omega) (by decide)
  have et' : hi64 (shrw 64 (UInt64.ofNat k) (UInt64.ofNat 11)) (UInt64.ofNat 1537228672809129302) *
      UInt64.ofNat 18446744073709551604 + shrw 64 (UInt64.ofNat k) (UInt64.ofNat 11) = UInt64.ofNat (k / 2 ^ 11 % 12) := by
    rw [er, eq, et]
  obtain ⟨s1, q1, h1⟩ := h.block hC 32 [s (k / 2 ^ 11 / 12)]
    [(107, gadWord side s k), (5, UInt64.ofNat N), (10, sA), (73, side), (75, side + UInt64.ofNat 1),
      (12, oA + UInt64.ofNat (8 * k)), (76, UInt64.ofNat k + UInt64.ofNat 1)] rfl
    ⟨by
      change RdG P WL (sA + shl64 (hi64 (shrw 64 (UInt64.ofNat k) (UInt64.ofNat 11)) (UInt64.ofNat 1537228672809129302))
        (UInt64.ofNat 3)) _
      rw [er, eq, shl64_ofNat (by omega)]
      exact hs, by
      unfold gadWord maskBit powBits
      rw [← et']
      rfl, by live⟩
  obtain ⟨s2, q2, h2⟩ := h1.store hC k rfl rfl rfl hwr
  obtain ⟨s3, q3, h3⟩ := h2.block hC 2 []
    ((108, if k + 1 < N then 1 else 0) :: gdInv N side sA oA (k + 1)) rfl
    ⟨congrArg some (latch_flag hk hN'), rfl, rfl, rfl, rfl, congrArg some (ptr_step oA k), congrArg some (idx_step k), trivial⟩
  obtain ⟨s4, q4, h4⟩ := h3.latch (WL := WL) hC (t := 89) rfl rfl
  exact ⟨s4, q1.andThen ((q2.andThen' q3).andThen' q4), h4.tail rfl⟩

/-- Without terms the kernel writes the gadget column. -/
theorem gad_terminates {N : ℕ} (hN : 0 < N) (hN' : N < 2 ^ 32) (p1 p2 p4 p5 p6 p7 p8 p9 p10 : UInt64) {Ma Ms : ℕ} (hMa : 0 < Ma) (hMs : ∀ k < N, k / 2 ^ 11 / 12 < Ms)
    (inViews : Fin 2 → ByteArray) (h0 : (inViews 0).size = 8 * Ma) (h1 : (inViews 1).size = 8 * Ms) :
    ptxSemantics.Terminates matrixMul_prog (some singleThreadPtxConfig)
      [UInt64.ofNat N, p1, p2, UInt64.ofNat 0, p4, p5, p6, p7, p8, p9, p10] 2 1 inViews
      (fun _ => 8) ByteArray.empty (fun _ => 8 * N) (fun _ => 8) 0 [] 0
      (fun _ => ofWords N (gadWord (wordAt (inViews 0) 0) (wordAt (inViews 1)))) := by
  refine terminates_of_reach_sized kernel_ok (N := N) _ ![Ma, Ms] inViews
    (fun i => by fin_cases i; exacts [h0, h1]) ByteArray.empty 0
    (gadWord (wordAt (inViews 0) 0) (wordAt (inViews 1))) _ (ofWords_size _ _) (ofWords_get _ _) ?_
  intro T _ _ P WL pA iD oD inA outA cA sA X st h
  obtain ⟨s1, q1, h1⟩ := h.block X.code 15 [pA, iD, oD, UInt64.ofNat N, inA 0, inA 1, outA, UInt64.ofNat 0]
    [(14, 1), (5, UInt64.ofNat N), (8, inA 0), (10, inA 1), (12, outA)] rfl
    ⟨X.p0, X.p1, X.p2, X.prm 0 (by simp), X.inD 0, X.inD 1, X.outD, X.prm 3 (by simp), by live⟩
  obtain ⟨s2, q2, h2⟩ := h1.taken (WL := WL) X.code (t := 84) rfl rfl (by decide)
  obtain ⟨s3, q3, h3⟩ := h2.block X.code 2 [wordAt (inViews 0) 0]
    [(74, 0), (5, UInt64.ofNat N), (73, wordAt (inViews 0) 0), (10, inA 1), (12, outA)] rfl
    ⟨by simpa [off] using X.rd 0 0 hMa, congrArg some (nz_flag hN hN'), by live⟩
  obtain ⟨s4, q4, h4⟩ := h3.fall X.code (t := 125) rfl rfl
  obtain ⟨s5, q5, h5⟩ := h4.block X.code 2 [] (gdInv N (wordAt (inViews 0) 0) (inA 1) outA 0) rfl
    ⟨rfl, rfl, rfl, rfl, by simp [look], rfl, trivial⟩
  obtain ⟨s6, q6, h6⟩ := Reach.loop (P := P) (WL := WL) (n := N)
    (fun k st => Abs st (if k < N then 89 else 125) (gdInv N (wordAt (inViews 0) 0) (inA 1) outA k)) _
    (fun k hk st hst => gd_step hN' hk X.code _ (X.rd 1 _ (hMs k hk)) (X.wr k hk) (by rwa [ite_eq_left hk] at hst))
    (by rw [ite_eq_left hN]; exact h5)
  rw [ite_eq_right (Nat.lt_irrefl N)] at h6
  exact ⟨s6, 125, _, q1.andThen (q2.andThen (q3.andThen (q4.andThen (q5.andThen q6)))), h6, Or.inl ⟨rfl, rfl⟩⟩

end SigabaNeo.Lattices.GPU

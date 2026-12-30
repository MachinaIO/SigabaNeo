import SigabaNeoStd.Lattices.GPU.Run.Check
import SigabaNeoStd.GPU.PTX.Launch
import SigabaNeoStd.Lattices.GPU.Decode.Dot
import SigabaNeoStd.Lattices.GPU.Run.Words

/-! Execution of the inner product kernel: one accumulated row of 630 products per output word. -/
namespace SigabaNeo.Lattices.GPU
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

private theorem kernel_ok : KernelOk innerProduct_prog.decoded innerProduct_kernel.body
    "tfhe_inner_product_param_0" "tfhe_inner_product_param_1" "tfhe_inner_product_param_2"
    "tfhe_inner_product_param_3" "tfhe_inner_product_param_4" "tfhe_inner_product_param_5" := by
  check_abi innerProduct_prog innerProduct_kernel

/-- The first `j` products of a row that starts at word `b`. -/
def dotAcc (a s : ℕ → UInt64) (b : ℕ) : ℕ → UInt64
  | 0 => 0
  | j + 1 => s j * a (b + j) + dotAcc a s b j

private def dotOuter (N : ℕ) (aA sA oA : UInt64) (k : ℕ) : SymRegs :=
  [(4, UInt64.ofNat N), (8, 0), (12, oA), (13, sA), (14, aA), (15, UInt64.ofNat k)]

private def dotInner (N : ℕ) (aA sA oA : UInt64) (k j : ℕ) (acc : UInt64) : SymRegs :=
  (16, UInt64.ofNat (630 - j)) :: (18, aA + UInt64.ofNat (8 * (k * 630 + j))) ::
    (19, sA + UInt64.ofNat (8 * j)) :: (20, acc) :: dotOuter N aA sA oA k

private theorem count_down {j : ℕ} (hj : j < 630) :
    UInt64.ofNat (630 - j) + UInt64.ofNat 18446744073709551615 = UInt64.ofNat (630 - (j + 1)) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat']
  omega

private theorem count_flag {j : ℕ} (hj : j < 630) :
    (if UInt64.ofNat (630 - (j + 1)) = UInt64.ofNat 0 then (0 : UInt64) else 1) =
      if j + 1 < 630 then 1 else 0 := by
  have h : (UInt64.ofNat (630 - (j + 1)) = UInt64.ofNat 0) ↔ ¬ j + 1 < 630 := by
    rw [← UInt64.toNat_inj, UInt64.toNat_ofNat', UInt64.toNat_ofNat']
    omega
  simp only [h]
  split_ifs <;> rfl

variable {T : Type} [Subsingleton T] [Inhabited T] {P : Prog T Nat Nat Loc Reg} {WL : Loc → Prop}
  {N : ℕ} {aA sA oA : UInt64}

private theorem dot_inner_step {a s acc : UInt64} {k j : ℕ} (hj : j < 630)
    (hC : (P.env default).code = innerProduct_kernel.body)
    (ha : RdG P WL (aA + UInt64.ofNat (8 * (k * 630 + j))) a) (hs : RdG P WL (sA + UInt64.ofNat (8 * j)) s)
    {st : TState Reg} (h : Abs st 22 (dotInner N aA sA oA k j acc)) :
    ∃ st', Reach P WL st st' [] ∧
      Abs st' (if j + 1 < 630 then 22 else 31) (dotInner N aA sA oA k (j + 1) (s * a + acc)) := by
  obtain ⟨s1, q1, h1⟩ := h.block hC 8 [s, a]
    ((24, if j + 1 < 630 then 1 else 0) :: dotInner N aA sA oA k (j + 1) (s * a + acc)) rfl
    ⟨hs, ha, by
      refine ⟨congrArg some ?_, congrArg some (count_down hj), ?_,
        congrArg some (ptr_step sA j), by live⟩
      · rw [count_down hj]
        exact count_flag hj
      · rw [← Nat.add_assoc]
        exact congrArg some (ptr_step aA (k * 630 + j))⟩
  obtain ⟨s2, q2, h2⟩ := h1.latch (WL := WL) hC (t := 22) rfl rfl
  exact ⟨s2, q1.andThen q2, h2.tail rfl⟩

/-- One output word. -/
def selWord (C : ℕ) (a s : ℕ → UInt64) (k : ℕ) : UInt64 :=
  dotAcc a s (k * C) C &&& UInt64.ofNat 4294967295

private theorem dot_outer_step (hN' : N < 2 ^ 32) {k : ℕ} (hk : k < N)
    (hC : (P.env default).code = innerProduct_kernel.body) (a s : ℕ → UInt64)
    (ha : ∀ j < N * 630, RdG P WL (aA + UInt64.ofNat (8 * j)) (a j))
    (hs : ∀ j < 630, RdG P WL (sA + UInt64.ofNat (8 * j)) (s j))
    (hwr : WrG P WL (oA + UInt64.ofNat (8 * k)) k)
    {st : TState Reg} (h : Abs st 17 (dotOuter N aA sA oA k)) :
    ∃ st', Reach P WL st st' [(k, selWord 630 a s k)] ∧
      Abs st' (if k + 1 < N then 17 else 38) (dotOuter N aA sA oA (k + 1)) := by
  obtain ⟨s1, q1, h1⟩ := h.block hC 5 [] (dotInner N aA sA oA k 0 0) rfl
    ⟨rfl, by
      have e : UInt64.ofNat (8 * (k * 630 + 0)) = UInt64.ofNat k * UInt64.ofNat 5040 := by
        rw [← UInt64.ofNat_mul]
        congr 1
        omega
      rw [e]
      rfl, by
      have e : sA + UInt64.ofNat (8 * 0) = sA := by simp
      rw [e]
      rfl, rfl, by live⟩
  obtain ⟨s2, q2, h2⟩ := Reach.loop0 (P := P) (WL := WL) (n := 630)
    (fun j st => Abs st (if j < 630 then 22 else 31)
      (dotInner N aA sA oA k j (dotAcc a s (k * 630) j)))
    (fun j hj st hst => dot_inner_step hj hC
      (ha _ (by have := Nat.mul_le_mul_right 630 (Nat.succ_le_of_lt hk); omega)) (hs j hj)
      (by rwa [ite_eq_left hj] at hst)) h1
  rw [ite_eq_right (Nat.lt_irrefl 630)] at h2
  obtain ⟨s3, q3, h3⟩ := h2.block hC 3 []
    ((27, oA + UInt64.ofNat (8 * k)) :: (25, selWord 630 a s k) :: dotOuter N aA sA oA k) rfl
    ⟨by rw [← shl64_ofNat (show k < 2 ^ 60 by omega)]; rfl, rfl, by live⟩
  obtain ⟨s4, q4, h4⟩ := h3.store hC k rfl rfl rfl hwr
  obtain ⟨s5, q5, h5⟩ := h4.block hC 2 []
    ((28, if k + 1 < N then 1 else 0) :: dotOuter N aA sA oA (k + 1)) rfl
    ⟨congrArg some (latch_flag hk hN'), rfl, rfl, rfl, rfl, rfl, congrArg some (idx_step k), trivial⟩
  obtain ⟨s6, q6, h6⟩ := h5.latch (WL := WL) hC (t := 17) rfl rfl
  exact ⟨s6, q1.andThen (q2.andThen (q3.andThen ((q4.andThen' q5).andThen' q6))), h6.tail rfl⟩

theorem dot_terminates {N : ℕ} (hN : 0 < N) (hN' : N < 2 ^ 32) (inViews : Fin 2 → ByteArray)
    (h0 : (inViews 0).size = 8 * (N * 630)) (h1 : (inViews 1).size = 8 * 630) :
    ptxSemantics.Terminates innerProduct_prog (some singleThreadPtxConfig)
      [UInt64.ofNat N] 2 1 inViews
      (fun _ => 8) ByteArray.empty (fun _ => 8 * N) (fun _ => 8) 0 [] 0
      (fun _ => ofWords N (selWord 630 (wordAt (inViews 0)) (wordAt (inViews 1)))) := by
  refine terminates_of_reach_sized kernel_ok (N := N) _ ![N * 630, 630] inViews
    (fun i => by fin_cases i; exacts [h0, h1]) ByteArray.empty 0
    (selWord 630 (wordAt (inViews 0)) (wordAt (inViews 1))) _ (ofWords_size _ _) (ofWords_get _ _) ?_
  intro T _ _ P WL pA iD oD inA outA cA sA X st h
  obtain ⟨s1, q1, h1⟩ := h.block X.code 6 [pA, iD, oD, UInt64.ofNat N]
    [(5, 0), (4, UInt64.ofNat N), (3, pA), (1, iD), (2, oD)] rfl
    ⟨X.p0, X.p1, X.p2, X.prm 0 (by simp), congrArg some (nz_flag hN hN'), by live⟩
  obtain ⟨s2, q2, h2⟩ := h1.fall X.code (t := 38) rfl rfl
  obtain ⟨s3, q3, h3⟩ := h2.block X.code 10 [inA 0, inA 1, outA]
    (dotOuter N (inA 0) (inA 1) outA 0) rfl
    ⟨X.inD 0, X.inD 1, X.outD, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
  obtain ⟨s4, q4, h4⟩ := Reach.loop (P := P) (WL := WL) (n := N)
    (fun k st => Abs st (if k < N then 17 else 38) (dotOuter N (inA 0) (inA 1) outA k)) _
    (fun k hk st hst => dot_outer_step hN' hk X.code _ _ (X.rd 0) (X.rd 1) (X.wr k hk)
      (by rwa [ite_eq_left hk] at hst))
    (by rw [ite_eq_left hN]; exact h3)
  rw [ite_eq_right (Nat.lt_irrefl N)] at h4
  exact ⟨s4, 38, _, q1.andThen (q2.andThen (q3.andThen q4)), h4, Or.inl ⟨rfl, rfl⟩⟩

end SigabaNeo.Lattices.GPU

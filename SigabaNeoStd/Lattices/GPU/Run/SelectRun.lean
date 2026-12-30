import SigabaNeoStd.Lattices.GPU.Run.Check
import SigabaNeoStd.GPU.PTX.Launch
import SigabaNeoStd.Lattices.GPU.Decode.Select
import SigabaNeoStd.Lattices.GPU.Run.DotRun

/-! Execution of the `rowSelectSum` kernel: one accumulated row of products per output word. -/
namespace SigabaNeo.Lattices.GPU
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

private theorem kernel_ok : KernelOk rowSelectSum_prog.decoded rowSelectSum_kernel.body
    "tfhe_row_select_sum_param_0" "tfhe_row_select_sum_param_1" "tfhe_row_select_sum_param_2"
    "tfhe_row_select_sum_param_3" "tfhe_row_select_sum_param_4" "tfhe_row_select_sum_param_5" := by
  check_abi rowSelectSum_prog rowSelectSum_kernel

private def slOuter (N C : ℕ) (aA sA oA : UInt64) (k : ℕ) : SymRegs :=
  [(4, UInt64.ofNat C), (5, UInt64.ofNat N), (9, 0), (13, oA), (14, sA), (15, aA), (16, UInt64.ofNat k)]

private def slInner (N C : ℕ) (aA sA oA : UInt64) (k j : ℕ) (acc : UInt64) : SymRegs :=
  (19, aA + UInt64.ofNat (8 * (k * C + j))) :: (20, sA + UInt64.ofNat (8 * j)) :: (21, acc) ::
    (22, UInt64.ofNat j) :: slOuter N C aA sA oA k

variable {T : Type} [Subsingleton T] [Inhabited T] {P : Prog T Nat Nat Loc Reg} {WL : Loc → Prop}
  {N C : ℕ} {aA sA oA : UInt64}

private theorem sl_inner_step (hC' : C < 2 ^ 32) {a s acc : UInt64} {k j : ℕ} (hj : j < C)
    (hC : (P.env default).code = rowSelectSum_kernel.body)
    (ha : RdG P WL (aA + UInt64.ofNat (8 * (k * C + j))) a) (hs : RdG P WL (sA + UInt64.ofNat (8 * j)) s)
    {st : TState Reg} (h : Abs st 24 (slInner N C aA sA oA k j acc)) :
    ∃ st', Reach P WL st st' [] ∧
      Abs st' (if j + 1 < C then 24 else 33) (slInner N C aA sA oA k (j + 1) (s * a + acc)) := by
  obtain ⟨s1, q1, h1⟩ := h.block hC 8 [s, a]
    ((26, if j + 1 < C then 1 else 0) :: slInner N C aA sA oA k (j + 1) (s * a + acc)) rfl
    ⟨hs, ha, congrArg some (latch_flag hj hC'), by
        rw [← Nat.add_assoc]
        exact congrArg some (ptr_step aA (k * C + j)), congrArg some (ptr_step sA j), rfl,
      congrArg some (idx_step j), by live⟩
  obtain ⟨s2, q2, h2⟩ := h1.latch (WL := WL) hC (t := 24) rfl rfl
  exact ⟨s2, q1.andThen q2, h2.tail rfl⟩

theorem cell_lt {k j : ℕ} (hk : k < N) (hj : j < C) : k * C + j < N * C := by
  have := Nat.mul_le_mul_right C (Nat.succ_le_of_lt hk)
  rw [Nat.succ_mul] at this
  omega

private theorem sl_outer_step (hN' : N < 2 ^ 32) (hC0 : 0 < C) (hC' : C < 2 ^ 32) (hM : N * C < 2 ^ 60) {k : ℕ} (hk : k < N)
    (hC : (P.env default).code = rowSelectSum_kernel.body) (a s : ℕ → UInt64)
    (ha : ∀ j < N * C, RdG P WL (aA + UInt64.ofNat (8 * j)) (a j))
    (hs : ∀ j < C, RdG P WL (sA + UInt64.ofNat (8 * j)) (s j))
    (hwr : WrG P WL (oA + UInt64.ofNat (8 * k)) k)
    {st : TState Reg} (h : Abs st 18 (slOuter N C aA sA oA k)) :
    ∃ st', Reach P WL st st' [(k, selWord C a s k)] ∧
      Abs st' (if k + 1 < N then 18 else 40) (slOuter N C aA sA oA (k + 1)) := by
  obtain ⟨s1, q1, h1⟩ := h.block hC 6 [] (slInner N C aA sA oA k 0 0) rfl
    ⟨by
      have hlt : k * C < 2 ^ 60 := by have := cell_lt hk hC0; omega
      have e : UInt64.ofNat (8 * (k * C + 0)) = shl64 (UInt64.ofNat k * UInt64.ofNat C) (UInt64.ofNat 3) := by
        rw [← UInt64.ofNat_mul, shl64_ofNat hlt, Nat.add_zero]
      rw [e]
      rfl, by
      have e : sA + UInt64.ofNat (8 * 0) = sA := by simp
      rw [e]
      rfl, rfl, rfl, by live⟩
  obtain ⟨s2, q2, h2⟩ := Reach.loop0 (P := P) (WL := WL) (n := C)
    (fun j st => Abs st (if j < C then 24 else 33)
      (slInner N C aA sA oA k j (dotAcc a s (k * C) j)))
    (fun j hj st hst => sl_inner_step hC' hj hC (ha _ (cell_lt hk hj)) (hs j hj)
      (by rwa [ite_eq_left hj] at hst)) (by rw [ite_eq_left hC0]; exact h1)
  rw [ite_eq_right (Nat.lt_irrefl C)] at h2
  obtain ⟨s3, q3, h3⟩ := h2.block hC 3 []
    ((29, oA + UInt64.ofNat (8 * k)) :: (27, selWord C a s k) :: slOuter N C aA sA oA k) rfl
    ⟨by rw [← shl64_ofNat (show k < 2 ^ 60 by omega)]; rfl, rfl, by live⟩
  obtain ⟨s4, q4, h4⟩ := h3.store hC k rfl rfl rfl hwr
  obtain ⟨s5, q5, h5⟩ := h4.block hC 2 []
    ((30, if k + 1 < N then 1 else 0) :: slOuter N C aA sA oA (k + 1)) rfl
    ⟨congrArg some (latch_flag hk hN'), rfl, rfl, rfl, rfl, rfl, rfl, congrArg some (idx_step k), trivial⟩
  obtain ⟨s6, q6, h6⟩ := h5.latch (WL := WL) hC (t := 18) rfl rfl
  exact ⟨s6, q1.andThen (q2.andThen (q3.andThen ((q4.andThen' q5).andThen' q6))), h6.tail rfl⟩

theorem sel_terminates {N C : ℕ} (hN : 0 < N) (hN' : N < 2 ^ 32) (hC0 : 0 < C) (hC' : C < 2 ^ 32)
    (hM : N * C < 2 ^ 60) (inViews : Fin 2 → ByteArray)
    (h0 : (inViews 0).size = 8 * (N * C)) (h1 : (inViews 1).size = 8 * C) :
    ptxSemantics.Terminates rowSelectSum_prog (some singleThreadPtxConfig)
      [UInt64.ofNat N, UInt64.ofNat C] 2 1 inViews
      (fun _ => 8) ByteArray.empty (fun _ => 8 * N) (fun _ => 8) 0 [] 0
      (fun _ => ofWords N (selWord C (wordAt (inViews 0)) (wordAt (inViews 1)))) := by
  refine terminates_of_reach_sized kernel_ok (N := N) _ ![N * C, C] inViews
    (fun i => by fin_cases i; exacts [h0, h1]) ByteArray.empty 0
    (selWord C (wordAt (inViews 0)) (wordAt (inViews 1))) _ (ofWords_size _ _) (ofWords_get _ _) ?_
  intro T _ _ P WL pA iD oD inA outA cA sA X st h
  obtain ⟨s1, q1, h1⟩ := h.block X.code 7 [pA, iD, oD, UInt64.ofNat C, UInt64.ofNat N]
    [(6, 0), (5, UInt64.ofNat N), (4, UInt64.ofNat C), (1, iD), (2, oD)] rfl
    ⟨X.p0, X.p1, X.p2, X.prm 1 (by simp), X.prm 0 (by simp), congrArg some (nz_flag hN hN'), by live⟩
  obtain ⟨s2, q2, h2⟩ := h1.fall X.code (t := 40) rfl rfl
  obtain ⟨s3, q3, h3⟩ := h2.block X.code 10 [inA 0, inA 1, outA]
    (slOuter N C (inA 0) (inA 1) outA 0) rfl
    ⟨X.inD 0, X.inD 1, X.outD, by live⟩
  obtain ⟨s4, q4, h4⟩ := Reach.loop (P := P) (WL := WL) (n := N)
    (fun k st => Abs st (if k < N then 18 else 40) (slOuter N C (inA 0) (inA 1) outA k)) _
    (fun k hk st hst => sl_outer_step hN' hC0 hC' hM hk X.code _ _ (X.rd 0) (X.rd 1) (X.wr k hk)
      (by rwa [ite_eq_left hk] at hst))
    (by rw [ite_eq_left hN]; exact h3)
  rw [ite_eq_right (Nat.lt_irrefl N)] at h4
  exact ⟨s4, 40, _, q1.andThen (q2.andThen (q3.andThen q4)), h4, Or.inl ⟨rfl, rfl⟩⟩

end SigabaNeo.Lattices.GPU

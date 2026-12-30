import SigabaNeoStd.Lattices.GPU.Run.Check
import SigabaNeoStd.GPU.PTX.Launch
import SigabaNeoStd.Lattices.GPU.Decode.Decompose
import SigabaNeoStd.Lattices.GPU.Run.Words

/-! Execution of the `gadgetDecompose` kernel. -/
namespace SigabaNeo.Lattices.GPU
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

private theorem kernel_ok : KernelOk gadgetDecompose_prog.decoded gadgetDecompose_kernel.body
    "tfhe_gadget_decompose_param_0" "tfhe_gadget_decompose_param_1" "tfhe_gadget_decompose_param_2"
    "tfhe_gadget_decompose_param_3" "tfhe_gadget_decompose_param_4" "tfhe_gadget_decompose_param_5" := by
  check_abi gadgetDecompose_prog gadgetDecompose_kernel

/-- Registers live at the head of iteration `k`. -/
private def dcInv (N : ℕ) (aA oA : UInt64) (k : ℕ) : SymRegs :=
  [(4, UInt64.ofNat N), (8, UInt64.ofNat k), (11, oA + UInt64.ofNat (8 * k)), (12, aA)]

/-- One output word: digit `k % 8` of the rounded word. -/
def dcWord (k : ℕ) (x : UInt64) : UInt64 :=
  shrw 64 (x + UInt64.ofNat 32768) (UInt64.ofNat (16 + 2 * (k % 8))) &&& UInt64.ofNat 3

private theorem group_word {k : ℕ} (hk : k < 2 ^ 32) :
    UInt64.ofNat k &&& UInt64.ofNat 18446744073709551608 = UInt64.ofNat (8 * (k / 8)) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 8 * (k / 8) < 2 ^ 64 by omega)]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show 18446744073709551608 % 2 ^ 64 = (2 ^ 61 - 1) * 2 ^ 3 by decide,
    show 8 * (k / 8) = k / 2 ^ 3 * 2 ^ 3 by omega, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow,
    Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
  by_cases h3 : 3 ≤ i
  · by_cases h : i - 3 < 61
    · simp [h3, h, Nat.sub_add_cancel h3]
    · have : k.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [Nat.sub_add_cancel h3, this]
  · simp [h3]

private theorem shift_word {k : ℕ} (hk : k < 2 ^ 31) :
    low32 (low32 (shl32 (low32 (UInt64.ofNat k)) (UInt64.ofNat 1) &&& UInt64.ofNat 14) ||| UInt64.ofNat 16) =
      UInt64.ofNat (16 + 2 * (k % 8)) := by
  have h1 : shl32 (low32 (UInt64.ofNat k)) (UInt64.ofNat 1) = UInt64.ofNat (2 * k) := by
    unfold shl32
    rw [low32_ofNat (by omega), UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega),
      show Nat.min ((UInt64.ofNat 1).toNat % 2 ^ 32) 32 = 1 by decide, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega),
      Nat.mul_comm]
  have h2 : UInt64.ofNat (2 * k) &&& UInt64.ofNat 14 = UInt64.ofNat (2 * (k % 8)) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (show 2 * k < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 2 * (k % 8) < 2 ^ 64 by omega)]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, show 14 % 2 ^ 64 = (2 ^ 3 - 1) * 2 ^ 1 by decide, show 2 * k = k * 2 ^ 1 by omega,
      show 2 * (k % 8) = k % 2 ^ 3 * 2 ^ 1 by omega, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow,
      Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
    by_cases h : 1 ≤ i <;> by_cases h' : i - 1 < 3 <;> simp [h, h']
  rw [h1, h2]
  have hj : k % 8 < 8 := Nat.mod_lt _ (by decide)
  generalize k % 8 = j at hj ⊢
  interval_cases j <;> decide

private theorem dc_step {T : Type} [Subsingleton T] [Inhabited T] {P : Prog T Nat Nat Loc Reg}
    {WL : Loc → Prop} {N : ℕ} (hN' : N < 2 ^ 31) {aA oA a : UInt64} {k : ℕ}
    (hk : k < N) (hC : (P.env default).code = gadgetDecompose_kernel.body)
    (ha : RdG P WL (aA + UInt64.ofNat (8 * (k / 8))) a)
    (hwr : WrG P WL (oA + UInt64.ofNat (8 * k)) k)
    {st : TState Reg} (h : Abs st 14 (dcInv N aA oA k)) :
    ∃ st', Reach P WL st st' [(k, dcWord k a)] ∧
      Abs st' (if k + 1 < N then 14 else 29) (dcInv N aA oA (k + 1)) := by
  obtain ⟨s1, q1, h1⟩ := h.block hC 10 [a]
    ((22, dcWord k a) :: dcInv N aA oA k) rfl
    ⟨by
      change RdG P WL (aA + (UInt64.ofNat k &&& _)) a
      rw [group_word (by omega)]
      exact ha, congrArg some (by rw [shift_word (by omega)]; rfl), by live⟩
  obtain ⟨s2, q2, h2⟩ := h1.store hC k rfl rfl rfl hwr
  obtain ⟨s3, q3, h3⟩ := h2.block hC 3 []
    ((23, if k + 1 < N then 1 else 0) :: dcInv N aA oA (k + 1)) rfl
    ⟨congrArg some (latch_flag hk (by omega)), rfl, congrArg some (idx_step k), congrArg some (ptr_step oA k), rfl, trivial⟩
  obtain ⟨s4, q4, h4⟩ := h3.latch hC (t := 14) rfl rfl
  exact ⟨s4, q1.andThen ((q2.andThen' q3).andThen' q4), h4.tail rfl⟩

theorem dc_terminates {N M : ℕ} (hN : 0 < N) (hN' : N < 2 ^ 31) (hM : ∀ k < N, k / 8 < M)
    (inViews : Fin 1 → ByteArray) (hsz : ∀ i, (inViews i).size = 8 * M) :
    ptxSemantics.Terminates gadgetDecompose_prog (some singleThreadPtxConfig)
      [UInt64.ofNat N] 1 1 inViews
      (fun _ => 8) ByteArray.empty (fun _ => 8 * N) (fun _ => 8) 0 [] 0
      (fun _ => ofWords N fun k => dcWord k (wordAt (inViews 0) (k / 8))) := by
  refine terminates_of_reach_sized kernel_ok (N := N) _ (fun _ => M) inViews hsz ByteArray.empty 0
    (fun k => dcWord k (wordAt (inViews 0) (k / 8))) _ (ofWords_size _ _) (ofWords_get _ _) ?_
  intro T _ _ P WL pA iD oD inA outA cA sA X st h
  obtain ⟨s1, q1, h1⟩ := h.block X.code 6 [pA, iD, oD, UInt64.ofNat N]
    [(5, 0), (4, UInt64.ofNat N), (1, iD), (2, oD)] rfl
    ⟨X.p0, X.p1, X.p2, X.prm 0 (by simp), congrArg some (nz_flag hN (by omega)), by live⟩
  obtain ⟨s2, q2, h2⟩ := h1.fall X.code (t := 29) rfl rfl
  obtain ⟨s3, q3, h3⟩ := h2.block X.code 7 [inA 0, outA] (dcInv N (inA 0) outA 0) rfl
    ⟨X.inD 0, X.outD, rfl, rfl, by simp [look], by live⟩
  obtain ⟨s4, q4, h4⟩ := Reach.loop (P := P) (WL := WL) (n := N)
    (fun k st => Abs st (if k < N then 14 else 29) (dcInv N (inA 0) outA k)) _
    (fun k hk st hst => dc_step hN' hk X.code (X.rd 0 _ (hM k hk)) (X.wr k hk)
      (by rwa [ite_eq_left hk] at hst))
    (by rw [ite_eq_left hN]; exact h3)
  rw [ite_eq_right (Nat.lt_irrefl N)] at h4
  exact ⟨s4, 29, _, q1.andThen (q2.andThen (q3.andThen q4)), h4, Or.inl ⟨rfl, rfl⟩⟩

end SigabaNeo.Lattices.GPU

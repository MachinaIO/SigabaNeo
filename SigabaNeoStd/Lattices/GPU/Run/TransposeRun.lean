import SigabaNeoStd.Lattices.GPU.Run.Check
import SigabaNeoStd.GPU.PTX.Launch
import SigabaNeoStd.Lattices.GPU.Decode.Transpose
import SigabaNeoStd.Lattices.GPU.Run.Words

/-! Execution of the `transpose` kernel on interleaved CRT limbs. -/
namespace SigabaNeo.Lattices.GPU
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

private theorem kernel_ok : KernelOk transpose_prog.decoded transpose_kernel.body
    "tfhe_transpose_param_0" "tfhe_transpose_param_1" "tfhe_transpose_param_2"
    "tfhe_transpose_param_3" "tfhe_transpose_param_4" "tfhe_transpose_param_5" := by
  check_abi transpose_prog transpose_kernel

/-- Registers live at the head of iteration `k`. -/
private def trInv (N : ℕ) (aA oA : UInt64) (k : ℕ) : SymRegs :=
  [(4, UInt64.ofNat N), (8, UInt64.ofNat k), (11, oA), (12, aA)]

/-- The word read by iteration `k`. -/
def trSrc (N k : ℕ) : ℕ := if k < 2 then k else N - k + 2 * (k % 2)

/-- One output word: a copy, or the negation modulo the limb of `k`. -/
def trWord (k : ℕ) (x : UInt64) : UInt64 :=
  if k < 2 then x else
    let m := if x = 0 then 0 else pick k (UInt64.ofNat 65537) (UInt64.ofNat 79873)
    (if m.toNat < x.toNat then x else m) - x

private theorem small_flag {k : ℕ} (hk : k < 2 ^ 64) {α : Type} (x y : α) :
    (if (if (UInt64.ofNat k).toNat < (UInt64.ofNat 2).toNat then (1 : UInt64) else 0) = 0 then x else y) =
      if k < 2 then y else x := by
  simp only [ofNat_lt_iff hk (show 2 < 2 ^ 64 by decide)]
  split_ifs <;> first | rfl | contradiction

private theorem odd_twice {k : ℕ} (hk : k < 2 ^ 32) :
    shl64 (UInt64.ofNat k) (UInt64.ofNat 1) &&& UInt64.ofNat 2 = UInt64.ofNat (2 * (k % 2)) := by
  rw [shl_ofNat (by decide) (by omega)]
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (show k * 2 ^ 1 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 2 * (k % 2) < 2 ^ 64 by omega)]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show (2 % 2 ^ 64) = 2 ^ 1 from rfl, Nat.testBit_two_pow, Nat.testBit_mul_two_pow,
    Nat.mul_comm 2, show k % 2 * 2 = k % 2 * 2 ^ 1 from rfl, Nat.testBit_mul_two_pow]
  rcases i with _ | _ | i
  · simp
  · simp [Nat.testBit_zero]
  · have h : (k % 2).testBit (i + 1) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (Nat.le_self_pow (by omega) 2))
    simp [h]

private theorem src_word {N k : ℕ} (hk : k < N) (hN : N < 2 ^ 32) :
    (if (if (UInt64.ofNat k).toNat < (UInt64.ofNat 2).toNat then (1 : UInt64) else 0) = 0 then
        UInt64.ofNat N - UInt64.ofNat k + (shl64 (UInt64.ofNat k) (UInt64.ofNat 1) &&& UInt64.ofNat 2)
      else UInt64.ofNat k) = UInt64.ofNat (trSrc N k) := by
  rw [small_flag (by omega), odd_twice (by omega), ← UInt64.ofNat_sub (by omega), ← UInt64.ofNat_add]
  unfold trSrc
  split_ifs <;> rfl

private theorem zero_flag (x a b : UInt64) :
    (if (if x = UInt64.ofNat 0 then (1 : UInt64) else 0) = 0 then a else b) = if x = 0 then b else a := by
  by_cases h : x = 0
  · subst h; rfl
  · rw [ite_eq_right h, ite_eq_right (show ¬x = UInt64.ofNat 0 from h)]; rfl

private theorem tr_step {T : Type} [Subsingleton T] [Inhabited T] {P : Prog T Nat Nat Loc Reg}
    {WL : Loc → Prop} {N : ℕ} (hN' : N < 2 ^ 32) {aA oA a : UInt64} {k : ℕ}
    (hk : k < N) (hC : (P.env default).code = transpose_kernel.body)
    (ha : RdG P WL (aA + UInt64.ofNat (8 * trSrc N k)) a)
    (hwr : WrG P WL (oA + UInt64.ofNat (8 * k)) k)
    {st : TState Reg} (h : Abs st 14 (trInv N aA oA k)) :
    ∃ st', Reach P WL st st' [(k, trWord k a)] ∧
      Abs st' (if k + 1 < N then 14 else 37) (trInv N aA oA (k + 1)) := by
  obtain ⟨s1, q1, h1⟩ := h.block hC 19 [a]
    ((31, oA + UInt64.ofNat (8 * k)) :: (29, trWord k a) :: trInv N aA oA k) rfl
    ⟨by
      change RdG P WL (aA + shl64 (if _ = 0 then _ else _) _) a
      rw [src_word hk hN', shl64_ofNat (by unfold trSrc; split_ifs <;> omega)]
      exact ha, congrArg some (by rw [← shl64_ofNat (show k < 2 ^ 60 by omega)]), congrArg some (by
        rw [small_flag (by omega)]
        simp only [trWord, zero_flag, pick_flag k]
        rfl), by live⟩
  obtain ⟨s2, q2, h2⟩ := h1.store hC k rfl rfl rfl hwr
  obtain ⟨s3, q3, h3⟩ := h2.block hC 2 []
    ((32, if k + 1 < N then 1 else 0) :: trInv N aA oA (k + 1)) rfl
    ⟨congrArg some (latch_flag hk hN'), rfl, congrArg some (idx_step k), rfl, rfl, trivial⟩
  obtain ⟨s4, q4, h4⟩ := h3.latch hC (t := 14) rfl rfl
  exact ⟨s4, q1.andThen ((q2.andThen' q3).andThen' q4), h4.tail rfl⟩

theorem trSrc_lt {N k : ℕ} (hk : k < N) (hN : N % 2 = 0) : trSrc N k < N := by
  unfold trSrc; split_ifs <;> omega

theorem tr_terminates {N : ℕ} (hN : 0 < N) (hN' : N < 2 ^ 32) (h2 : N % 2 = 0)
    (inViews : Fin 1 → ByteArray) (hsz : ∀ i, (inViews i).size = 8 * N) :
    ptxSemantics.Terminates transpose_prog (some singleThreadPtxConfig)
      [UInt64.ofNat N] 1 1 inViews
      (fun _ => 8) ByteArray.empty (fun _ => 8 * N) (fun _ => 8) 0 [] 0
      (fun _ => ofWords N fun k => trWord k (wordAt (inViews 0) (trSrc N k))) := by
  refine terminates_of_reach kernel_ok (N := N) _ inViews hsz
    (fun k => trWord k (wordAt (inViews 0) (trSrc N k))) _ (ofWords_size _ _) (ofWords_get _ _) ?_
  intro T _ _ P WL pA iD oD inA outA X st h
  obtain ⟨s1, q1, h1⟩ := h.block X.code 6 [pA, iD, oD, UInt64.ofNat N]
    [(5, 0), (4, UInt64.ofNat N), (1, iD), (2, oD)] rfl
    ⟨X.p0, X.p1, X.p2, X.prm 0 (by simp), congrArg some (nz_flag hN hN'), by live⟩
  obtain ⟨s2, q2, h2'⟩ := h1.fall X.code (t := 37) rfl rfl
  obtain ⟨s3, q3, h3⟩ := h2'.block X.code 7 [inA 0, outA] (trInv N (inA 0) outA 0) rfl
    ⟨X.inD 0, X.outD, by live⟩
  obtain ⟨s4, q4, h4⟩ := Reach.loop (P := P) (WL := WL) (n := N)
    (fun k st => Abs st (if k < N then 14 else 37) (trInv N (inA 0) outA k)) _
    (fun k hk st hst => tr_step hN' hk X.code (X.rd 0 _ (trSrc_lt hk h2)) (X.wr k hk)
      (by rwa [ite_eq_left hk] at hst))
    (by rw [ite_eq_left hN]; exact h3)
  rw [ite_eq_right (Nat.lt_irrefl N)] at h4
  exact ⟨s4, 37, _, q1.andThen (q2.andThen (q3.andThen q4)), h4, rfl⟩

end SigabaNeo.Lattices.GPU

import SigabaNeoStd.Circuit.RingOps.Shapes
import SigabaNeoStd.Circuit.RingOps.Impl.SampU
import SigabaNeoStd.Machines.ComponentMachine.Sampler.Bit

/-!
# `SampleBit` on column primitives

`SampleBit⟨n, N, K⟩` draws `n` coins and writes `n` constant ring elements, `1` if the coin is
set (`0` when `q = 2^K − 1 = 1`) and `0` otherwise. The machine writes `0^{n N K}` on the output
tape and shifts in, per element, `0^{K−1}` and the coin (or `0` when `K = 1`), then
`0^{(N−1) K}`: `Θ((n N K)²)` steps; with `n N K = 0` it halts in `O(1)` steps without coins.
-/

namespace SigabaNeo.Circuit.RingOps

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.Sampler

/-! ### The words of the elements -/

theorem bitsBE_one_bool (A : ℕ) (b : Bool) :
    Component.bitsBE (A + 1) b.toNat = rp false A ++ [b] := by
  induction A with
  | zero => cases b <;> rfl
  | succ A ih =>
    rw [bitsBE_succ_of_lt (by cases b <;> simp <;> exact Nat.one_lt_two_pow (by omega)), ih]
    rfl

theorem flatMap_zeros (B K : ℕ) : (List.replicate B 0).flatMap (Component.bitsBE K) = rp false (B * K) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [List.replicate_succ, List.flatMap_cons, ih, bitsBE_zero, Nat.succ_mul, Nat.add_comm (B * K)]
    simp only [rp, List.replicate_append_replicate]

theorem elem_word (N K : ℕ) (hN : 1 ≤ N) (hK : 1 ≤ K) (b : Bool) :
    (rcoefs N K (SigabaNeo.Lattices.bitVal b)).flatMap (Component.bitsBE K) = elemW N K b := by
  obtain ⟨B, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hc : ∀ i : Fin (B + 1), ((SigabaNeo.Lattices.bitVal b : RR (B + 1) K).coeffs i) =
      if (i : ℕ) = 0 then (if b then 1 else 0) else 0 := by
    intro i
    by_cases hb : b = true
    · simp [SigabaNeo.Lattices.bitVal, hb]
    · simp [SigabaNeo.Lattices.bitVal, hb]
  have hr : rcoefs (B + 1) K (SigabaNeo.Lattices.bitVal b) =
      ((if b then (1 : ZMod (modQ K)) else 0).val % 2 ^ K) :: List.replicate B 0 := by
    rw [rcoefs, List.ofFn_succ]
    congr 1
    · rw [hc]; rfl
    · apply List.ext_getElem (by simp)
      intro i h1 h2
      simp [hc]
  rw [hr, List.flatMap_cons, flatMap_zeros, elemW, firstW, Nat.add_sub_cancel]
  congr 1
  by_cases h1 : K = 1
  · rw [if_pos h1]
    subst h1
    have : ((if b then (1 : ZMod (modQ 1)) else 0).val % 2 ^ 1) = 0 := by
      by_cases hb : b = true
      · simp only [hb, if_true]; rfl
      · simp only [hb]; rfl
    rw [this]; rfl
  · rw [if_neg h1]
    obtain ⟨A, rfl⟩ := Nat.exists_eq_add_of_le' hK
    have hq : 1 < modQ (A + 1) := by
      have : 4 ≤ 2 ^ (A + 1) := by
        calc 4 = 2 ^ 2 := rfl
          _ ≤ 2 ^ (A + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      simp only [modQ]; omega
    haveI : Fact (1 < modQ (A + 1)) := ⟨hq⟩
    have : ((if b then (1 : ZMod (modQ (A + 1))) else 0).val % 2 ^ (A + 1)) = b.toNat := by
      by_cases hb : b = true
      · simp only [hb, if_true, ZMod.val_one, Bool.toNat_true]
        exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
      · simp [hb]
    rw [this, bitsBE_one_bool, Nat.add_sub_cancel]

theorem words_eq (n N K : ℕ) (hN : 1 ≤ N) (hK : 1 ≤ K) (l l' : List Bool) (hl : l.length = n) :
    wordsW N K l n =
      (rlist N K n fun r => SigabaNeo.Lattices.bitVal (SigabaNeo.CoinBlocks.bit (l ++ l') r)).flatMap
        (Component.bitsBE K) := by
  rw [rlist, List.flatMap_assoc, wordsW]
  apply List.flatMap_congr
  intro r hr
  rw [List.mem_range] at hr
  rw [elem_word N K hN hK]
  congr 1
  simp [SigabaNeo.CoinBlocks.bit, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : r < l.length)]

/-! ### Correctness -/

theorem inputStore_Bit (n N K : ℕ) : SampleBit.inputStore 20 [n, N, K] [] = T0 n N K 0 := by
  funext i; fin_cases i <;> rfl

theorem cut3_outputStore_Bit (n N K : ℕ) (y : List ℕ) (a b c : List Bool) :
    ComponentMachines.cut 3 (SampleBit.outputStore 20 [n, N, K] [y]) =
      ComponentMachines.cut 3 (ofList [a, b, c, y.flatMap (Component.bitsBE K)] : Tape.Store 20) := by
  funext i
  simp only [ComponentMachines.cut]
  split_ifs with h
  · have : ∀ j : ℕ, 3 ≤ j → ([[], [], [], y.flatMap (Component.bitsBE K)] : List (List Bool)).getD j [] =
        ([a, b, c, y.flatMap (Component.bitsBE K)] : List (List Bool)).getD j [] := by
      intro j hj
      match j, hj with
      | 3, _ => rfl
      | j + 4, _ => simp
    rw [ofList_apply, ← this _ h]
    rfl
  · rfl

/-- The number of coins drawn. -/
noncomputable def mBit (ps : List ℕ) : ℕ :=
  (run preB (T0 (ps.getD 0 0) (ps.getD 1 0) (ps.getD 2 0) 0) 10).length

theorem wf_preB : preB.WF := by
  have := wf_preBase
  simp [preB, preMainB, sk, skipP, unaryB, unaryBody, Prog.WF, Prog.Preserves, Prim.writes, this]

theorem coinFree_preB : preB.CoinFree := rfl

theorem postB_props : postB.WF ∧ postB.CoinFree ∧ postB.Obl := by
  refine ⟨?_, rfl, ?_⟩
  · simp [postB, postMainB, sk, skipP, elemP, zerosK, cleanup, push, sin, Prog.WF, Prog.Preserves,
      Prim.writes]
  · unfold postB postMainB sk skipP elemP zerosK cleanup push sin
    repeat' first
      | exact Obl.prim _
      | apply Obl.seq
      | apply Obl.loop
      | apply Obl.ifBlank
      | (refine Obl.ifBit _ ?_ ?_ rfl)

theorem implements_Bit :
    (toComponent (sampMachine preB 11 10 postB)).Implements SampleBit
      (sampSteps SampleBit preB 11 postB mBit) := by
  obtain ⟨pwf, pcf, pobl⟩ := postB_props
  refine implements_samp SampleBit rfl preB postB (by decide) wf_preB coinFree_preB pwf pcf mBit
    ?_ ?_ ?_ ?_ ?_
  · intro ps hps
    rw [ps3 hps]
    simp only [mBit, List.getD_cons_zero, List.getD_cons_succ]
    set n := ps.getD 0 0; set N := ps.getD 1 0; set K := ps.getD 2 0
    by_cases hz : n = 0 ∨ N = 0 ∨ K = 0
    · rw [(preB_zero hz).1]; simp [T0]
    · push Not at hz
      rw [(preB_main hz.1 hz.2.1 hz.2.2).1]
      simp only [SB, Function.update_self]
      simp
      exact le_of_eq rfl
  · intro ps hps
    rw [ps3 hps, inputStore_Bit]
    set n := ps.getD 0 0; set N := ps.getD 1 0; set K := ps.getD 2 0
    by_cases hz : n = 0 ∨ N = 0 ∨ K = 0
    · rw [(preB_zero hz).1]; rfl
    · push Not at hz
      rw [(preB_main hz.1 hz.2.1 hz.2.2).1]; rfl
  · intro ps hps
    rw [ps3 hps, inputStore_Bit]
    rfl
  · intro ps hps l hl
    rw [ps3 hps, inputStore_Bit] at *
    exact pobl.exactTime_eq (fun i => by
      by_cases hi : i = 11
      · subst hi; simp [hl]
      · simp [hi])
  · intro ps hps l l' hl hl'
    rw [ps3 hps, inputStore_Bit] at *
    simp only [List.length_cons, List.length_nil] at *
    set n := ps.getD 0 0; set N := ps.getD 1 0; set K := ps.getD 2 0
    simp only [mBit, List.getD_cons_zero, List.getD_cons_succ] at hl
    show ComponentMachines.cut 3 _ = ComponentMachines.cut 3 _
    rw [show SampleBit.meaning [n, N, K] [] (l ++ l') =
      [rlist N K n fun r => SigabaNeo.Lattices.bitVal (SigabaNeo.CoinBlocks.bit (l ++ l') r)] from rfl,
      cut3_outputStore_Bit n N K _ (Wb n) (Wb N) (Wb K)]
    by_cases hz : n = 0 ∨ N = 0 ∨ K = 0
    · have h1 := (preB_zero hz).1
      rw [h1] at hl ⊢
      have hl0 : l = [] := by simpa [T0] using hl
      subst hl0
      rw [show Function.update (T0 n N K 0) 11 [] = T0 n N K 0 by
        funext i; by_cases hi : i = 11
        · subst hi; rfl
        · simp [hi], (postB_zero hz).1]
      have : (rlist N K n fun r => SigabaNeo.Lattices.bitVal (SigabaNeo.CoinBlocks.bit ([] ++ l') r)).flatMap
          (Component.bitsBE K) = [] := by
        rcases hz with h | h | h
        · simp [rlist, h]
        · simp [rlist, rcoefs, h]
        · simp [h, Component.bitsBE]
      rw [this]
      funext i; simp only [ComponentMachines.cut]; split_ifs with h
      · simp only [T0, ofList_apply]
        match i, h with
        | ⟨3, _⟩, _ => rfl
        | ⟨j + 4, _⟩, _ => simp
      · rfl
    · push Not at hz
      obtain ⟨hn, hN, hK⟩ := hz
      have h1 := (preB_main hn hN hK).1
      rw [h1] at hl ⊢
      have hl2 : l.length = n := by simpa [SB] using hl
      rw [(postB_main hn hN hK l).1, run_postMainB hN hK l hl2,
        words_eq n N K (Nat.one_le_iff_ne_zero.mpr hN) (Nat.one_le_iff_ne_zero.mpr hK) l l' hl2]

/-! ### Running time -/

/-- The cost `(n N K)²`. -/
def bitCost : Size := .mul (.mul (.mul "n" "N") "K") (.mul (.mul "n" "N") "K")

theorem tight_Bit : ∃ C, 0 < C ∧ ∀ ps, ps.length = SampleBit.params.length →
    sampSteps SampleBit preB 11 postB mBit ps ≤ C * (bitCost.eval 0 (SampleBit.env ps) + 1) ∧
      bitCost.eval 0 (SampleBit.env ps) ≤ C * sampSteps SampleBit preB 11 postB mBit ps := by
  refine ⟨100000, by omega, fun ps hps => ?_⟩
  match ps, hps with
  | [n, N, K], _ =>
  have ec : bitCost.eval 0 (SampleBit.env [n, N, K]) = n * N * K * (n * N * K) := rfl
  rw [ec]
  simp only [sampSteps, mBit, inputStore_Bit, List.getD_cons_zero, List.getD_cons_succ]
  by_cases hz : n = 0 ∨ N = 0 ∨ K = 0
  · obtain ⟨h1, h2⟩ := preB_zero hz
    rw [h1]
    have hlen : (T0 n N K 0 10).length = 0 := rfl
    have e : Function.update (T0 n N K 0) 11 (List.replicate 0 false) = T0 n N K 0 := by
      funext i; by_cases hi : i = 11
      · subst hi; rfl
      · simp [hi]
    rw [hlen, e]
    have h3 := (postB_zero hz).2
    have hc : n * N * K = 0 := by
      rcases hz with h | h | h <;> simp [h]
    rw [hc]
    constructor
    · omega
    · simp
  push Not at hz
  obtain ⟨hn, hN, hK⟩ := hz
  obtain ⟨h1, h2⟩ := preB_main hn hN hK
  rw [h1]
  have hlen : (SB n N K 10).length = n := by simp [SB]
  rw [hlen]
  have hl : (List.replicate n false).length = n := by simp
  obtain ⟨_, t3⟩ := postB_main hn hN hK (List.replicate n false)
  obtain ⟨t1, t2⟩ := time_postMainB hn hN hK _ hl
  have tp := time_preMainB n N K
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr hK
  set P := n * N * K
  have hnN : 1 ≤ n * N := Nat.mul_le_mul hn1 hN1
  have hnP : n ≤ P := (Nat.le_mul_of_pos_right _ hN1).trans (Nat.le_mul_of_pos_right _ hK1)
  have hNP : N ≤ P := (Nat.le_mul_of_pos_left _ hn1).trans (Nat.le_mul_of_pos_right _ hK1)
  have hKP : K ≤ P := Nat.le_mul_of_pos_left _ hnN
  have hnNP : n * N ≤ P := Nat.le_mul_of_pos_right _ hK1
  have sn := Nat.size_le_self n; have sN := Nat.size_le_self N; have sK := Nat.size_le_self K
  have hL : Lp n N K 0 ≤ 9 * P := by simp only [Lp, Nat.size_zero, mul_zero]; omega
  have hP1 : 1 ≤ P := hnP.trans' hn1
  generalize exactTime preB (T0 n N K 0) = A at h2 ⊢
  generalize exactTime preMainB (T0 n N K 0) = A' at h2 tp
  generalize exactTime postB _ = B at t3 ⊢
  generalize exactTime postMainB _ = B' at t1 t2 t3
  generalize Lp n N K 0 = L at tp t1 hL
  have q1 : 400 * (L + 1) * (L + 1) ≤ 400 * ((10 * P) * (10 * P)) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
  have q2 : 200 * P * (L + 1) ≤ 200 * P * (10 * P) := Nat.mul_le_mul_left _ (by omega)
  have q3 : 400 * ((10 * P) * (10 * P)) = 40000 * (P * P) := by ring
  have q4 : 200 * P * (10 * P) = 2000 * (P * P) := by ring
  have q5 : P ≤ P * P := Nat.le_mul_self P
  constructor
  · omega
  · omega

/-- **`SampleBit`**: `Θ((n N K)²)` steps. -/
noncomputable def SampleBit.tm : Impl SampleBit where
  label := "tm"
  cost := bitCost
  steps := sampSteps SampleBit preB 11 postB mBit
  size := (toComponent (sampMachine preB 11 10 postB)).descLen
  shaped := SampleBit.shaped
  machine := ⟨_, implements_Bit, by decide, le_rfl⟩
  tight := tight_Bit

end SigabaNeo.Circuit.RingOps

import PE.RingBTVW.LayerGateRun
import PE.RingBTVW.LayerKeyLoaderCost
import SigabaNeoStd.Machines.Prog.StraightSize

namespace AdvancedEncryption.RingBTVW.LayerProgram.KeyInit
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.XProg SigabaNeo.Tape.ValVM
open RingBTVW.Prog

private theorem emit_bound (i : Fin 256) (w : List Bool) (M : ℕ) (hw : w.length ≤ M) :
    UB (emit i w) M (20*(M+1)^2) M := by
  unfold emit; split
  · rename_i h
    apply (ub_natP h.1.symm hw).mono _ le_rfl
    nlinarith [Nat.mul_le_mul_right (4*M+12) (Nat.mul_le_mul_left 2 hw)]
  · intro l hl
    have clock := Tape.Prog.timeBoundT_le_pcount _ (Tape.Prog.loopFree_putW i w) l hl
    rw [Tape.Prog.pcount_putW] at clock
    refine ⟨clock.trans ?_,?_⟩
    · apply (Nat.mul_le_mul (Nat.add_le_add_right hw 1) (show 2*(M+(w.length+1))+5 ≤ 2*(M+(M+1))+5 by omega)).trans
      nlinarith
    · intro j; change (Tape.Prog.putW i w).lenBoundT l j ≤ M
      rw [Tape.Prog.lenBoundT_putW,Function.update_apply]; split_ifs <;> first | exact hw | exact hl _

theorem install_bound (fixed : Store 256) (M : ℕ) (h : ∀ i, (fixed i).length ≤ M) :
    ∀ is, UB (install fixed is) M ((is.length+1)*(20*(M+1)^2)) M
  | [] => (ub_copyS 0 0 M).mono (by simp only [List.length_nil]; nlinarith) le_rfl
  | i::is => ((emit_bound i _ M (h i)).seq (install_bound fixed M h is)).mono
      (by simp only [List.length_cons]; apply le_of_eq; ring) le_rfl

private theorem emit_word (i j : Fin 256) (w : List Bool) (l : Fin 256 → ℕ) (hj : j ≠ tX2) :
    (emit i w).lenBoundT l j ≤ if j = i then w.length else l j := by
  unfold emit; split
  · rename_i h
    let M := max w.length (supB l)
    have v := (natP_bounds h.1.symm w.length l M
      (fun k => (le_supB l k).trans (le_max_right ..)) (le_max_left ..)).1 j
    simpa only [natB,if_neg hj] using v
  · simp only [XProg.lenBoundT,Tape.Prog.lenBoundT_putW,Function.update_apply]
    split_ifs <;> exact le_rfl

theorem install_word (fixed : Store 256) (j : Fin 256) (hj : j ≠ tX2) :
    ∀ is (l : Fin 256 → ℕ), (install fixed is).lenBoundT l j ≤ if j ∈ is then (fixed j).length else l j
  | [],l => by simp only [List.not_mem_nil,ite_false]; change (Prim.copy 0 0).lenT l j ≤ _
               simp [Prim.lenT,Function.update_apply]; split_ifs with eq <;> simp_all
  | i::is,l => by
    apply (install_word fixed j hj is ((emit i (fixed i)).lenBoundT l)).trans
    by_cases mem : j ∈ is
    · simp [mem]
    · simp only [mem,ite_false,List.mem_cons,or_false]
      have h := emit_word i j (fixed i) l hj
      split_ifs at * with eq <;> simp_all

private theorem install_append (fixed : Store 256) (a b : List (Fin 256)) (l : Fin 256 → ℕ) :
    (install fixed (a++b)).lenBoundT l = (install fixed b).lenBoundT ((install fixed a).lenBoundT l) := by
  induction a generalizing l with
  | nil =>
    have same : (install fixed []).lenBoundT l = l := by
      change Function.update l 0 (l 0) = l
      exact Function.update_eq_self ..
    rw [same]; rfl
  | cons i a ih => exact ih _

/-- Scratch is the final tape initialized; its literal is empty. -/
theorem scratch_clear (fixed : Store 256) (h : fixed tX2 = []) (l : Fin 256 → ℕ) :
    (install fixed fixedTapes).lenBoundT l tX2 = 0 := by
  have last : fixedTapes = fixedTapes.dropLast ++ [tX2] := by decide +kernel
  rw [last,install_append]
  change fixed (255 : Fin 256) = [] at h
  simp [install,emit,XProg.lenBoundT,Tape.Prog.lenBoundT,Prim.lenT,tX2,Tape.Prog.lenBoundT_putW,h]

theorem install_size (fixed : Store 256) (M : ℕ) (h : ∀ i, (fixed i).length ≤ M) :
    ∀ is, (install fixed is).size ≤ (is.length+1)*(200*(M+1))
  | [] => by change 36 ≤ (0+1)*(200*(M+1)); omega
  | i::is => by
    have e : (emit i (fixed i)).size ≤ 200*(M+1) := by
      unfold emit; split
      · have v := size_natP_le i tX2 (fixed i).length M ((h i).trans_lt (Nat.lt_two_pow_self ..))
        omega
      · have v := Tape.Prog.size_le_pcount _ (Tape.Prog.loopFree_putW i (fixed i))
        rw [Tape.Prog.pcount_putW] at v
        exact v.trans (by have := h i; omega)
    change (emit i (fixed i)).size + (install fixed is).size ≤ _
    exact (Nat.add_le_add e (install_size fixed M h is)).trans_eq (by simp only [List.length_cons]; ring)

end AdvancedEncryption.RingBTVW.LayerProgram.KeyInit

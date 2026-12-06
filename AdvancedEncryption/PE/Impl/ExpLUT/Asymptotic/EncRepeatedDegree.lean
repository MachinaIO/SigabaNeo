import PE.Impl.ExpLUT.Asymptotic.EncSymbolicDegree

/-! Family bounds for repeating a checked encryption block on its restored register layout. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.EncDegree
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Tape.Sym
open AdvancedEncryption.ExpLUT.Prog.EncTight

/-- Registers bounded by the ambient tape bound are covered by the no-growth property.
For each other register, compare the output and input polynomials coefficientwise. -/
def restores {k} (p : Tape.Prog k) (σ : Asg) : Bool :=
  match absRun 8 p σ with
  | none => false
  | some (reg, _) => (List.range k).all fun i =>
      isTop (aGet σ i) || pLe (aGet reg i) (aGet σ i)

theorem block_layout {k} {p : Tape.Prog k} {σ : Asg} (hr : restores p σ = true) (ρ : List ℕ) :
    TB p ρ σ σ ((2 * top ρ + 3) * pEval ρ (work p σ)) := by
  unfold restores at hr
  cases h : absRun 8 p σ with
  | none => simp [h] at hr
  | some z =>
    obtain ⟨reg,w⟩ := z
    simp only [h] at hr
    intro j u hu l hi ht
    have res := absRun_sound 8 p h ρ j u hu l hi ht
    have out := lenBoundT_le_const _ ((noGrow_of_absRun 8 p h).map u) ht
    refine ⟨fun i => ?_, out, by simpa only [work,h,Option.getD_some] using res.2⟩
    have ok := List.all_eq_true.mp hr i.val (List.mem_range.mpr i.isLt)
    rcases Bool.or_eq_true_iff.mp ok with H | H
    · exact (out (u i)).trans (pEval_of_isTop H ρ).ge
    · exact (res.1 i).trans (pEval_le_of_pLe ρ H)

/-- The literal widths of a round are independent of the family index. -/
theorem round_layout {k} {ρ : List ℕ} {σ : Asg} {T W : ℕ} {blk : Tape.Prog k}
    (hblk : TB blk ρ σ σ T) (a b : Fin k) (wa wb : List Bool)
    (ha : wa.length ≤ bnd ρ σ a) (hb : wb.length ≤ bnd ρ σ b)
    (hA : wa.length ≤ W) (hB : wb.length ≤ W) (hM : W ≤ top ρ) :
    TB (.seq (putW a wa) (.seq (putW b wb) (.seq blk (.seq (clr a) (clr b))))) ρ σ σ
      (T + 2 * ((W+1) * (2 * (top ρ + (W+1)) + 5)) + 2 * (2 * top ρ + 3)) := by
  have put (i : Fin k) (w : List Bool) (hw : w.length ≤ W) (hi : w.length ≤ bnd ρ σ i) :
      TB (putW i w) ρ σ σ ((W+1) * (2 * (top ρ + (W+1)) + 5)) := by
    apply (TB.putW i w ρ σ (hw.trans hM)).mono (fun _ => le_rfl)
    · intro j
      rw [bnd_aSet_apply]
      split_ifs with h
      · subst j; simpa using hi
      · exact le_rfl
    · gcongr
  have clear (i : Fin k) : TB (clr i) ρ σ σ (2 * top ρ + 3) :=
    (TB.clr i ρ σ).mono (fun _ => le_rfl)
      (fun j => by rw [bnd_aSet_apply]; split_ifs <;> simp) le_rfl
  exact ((put a wa hA ha).seq ((put b wb hB hb).seq (hblk.seq ((clear a).seq (clear b))))).mono
    (fun _ => le_rfl) (fun _ => le_rfl) (by omega)

/-- Both literal registers are overwritten before the block reads either one. -/
theorem round_from {k} {ρ : List ℕ} {σ τ : Asg} {T W : ℕ} {blk : Tape.Prog k}
    (hblk : TB blk ρ σ σ T) (a b : Fin k) (wa wb : List Bool)
    (hrest : ∀ j : Fin k, j ≠ a → j ≠ b → bnd ρ τ j ≤ bnd ρ σ j)
    (ha : wa.length ≤ bnd ρ σ a) (hb : wb.length ≤ bnd ρ σ b)
    (hA : wa.length ≤ W) (hB : wb.length ≤ W) (hM : W ≤ top ρ) :
    TB (.seq (putW a wa) (.seq (putW b wb) (.seq blk (.seq (clr a) (clr b))))) ρ τ σ
      (T + 2 * ((W+1) * (2 * (top ρ + (W+1)) + 5)) + 2 * (2 * top ρ + 3)) := by
  have first := TB.putW a wa ρ τ (hA.trans hM)
  have second := TB.putW b wb ρ (aSet τ a.val (pC wa.length)) (hB.trans hM)
  have ready := second.mono (fun _ => le_rfl) (σ'' := σ) (fun j => by
    rw [bnd_aSet_apply,bnd_aSet_apply]
    split_ifs with hb' ha'
    · subst j; simpa using hb
    · subst j; simpa using ha
    · exact hrest j ha' hb') le_rfl
  have clear (i : Fin k) : TB (clr i) ρ σ σ (2 * top ρ + 3) :=
    (TB.clr i ρ σ).mono (fun _ => le_rfl)
      (fun j => by rw [bnd_aSet_apply]; split_ifs <;> simp) le_rfl
  apply (first.seq (ready.seq (hblk.seq ((clear a).seq (clear b))))).mono (fun _ => le_rfl) (fun _ => le_rfl)
  have one (z : ℕ) (hz : z ≤ W) :
      (z+1)*(2*(top ρ+(z+1))+5) ≤ (W+1)*(2*(top ρ+(W+1))+5) := by gcongr
  have := one _ hA
  have := one _ hB
  omega

end AdvancedEncryption.ExpLUT.Asymptotic.EncDegree

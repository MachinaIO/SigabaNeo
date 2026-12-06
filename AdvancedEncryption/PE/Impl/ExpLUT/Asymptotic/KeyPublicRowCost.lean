import PE.Impl.ExpLUT.Asymptotic.KeyProposalBudget
import PE.Impl.ExpLUT.Prog.RedKeyTPub

/-! One public-map row with family-dependent automorphism, gathers, and signed dot products. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.Candidate
open Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.MVM
open AdvancedEncryption.ExpLUT.Prog AdvancedEncryption.ExpLUT.Prog.KeyTime
variable {D : Dims} {M I : ℕ}

def Caps (M : ℕ) (b : Fin 64 → ℕ) := ∀ r ∈ publicScratch, b r = M
theorem recover (b c : Fin 64 → ℕ) (hc : Caps M b)
    (ht : ∀ r, c r ≤ M) (hf : ∀ r, r ∉ publicScratch → c r = b r) : c ≤ b := by
  intro r
  by_cases hr : r ∈ publicScratch
  · rw [hc r hr]; exact ht r
  · exact (hf r hr).le


noncomputable def positiveTime (D : Dims) (M I : ℕ) :=
  (prefixTime M (bhPrefixLength D) + (gatherTime M D.N D.K I (bhIndices D).length +
    RedKeyT.autGT M D.N D.K (bhIndices D).length (2*D.N))) + ((2*M+5)+appendAFTime M D.N D.K)

theorem positive (ctx : Room D M I) (i : Fin (setting D).E.W) (b : Fin 64 → ℕ)
    (h : RingInputs M D.N D.K (layout M D.N D.K b)) (hc : Caps M b)
    (hb : b rB1 = 1) (hz : b rZ ≤ D.N*D.K) :
    Cert (MVM.compile (positiveCoeffC D i)) (layout M D.N D.K b) (layout M D.N D.K b) (positiveTime D M I) := by
  classical
  have hx : b rZ ≤ b rQx := by rw [hc rQx (by decide)]; exact hz.trans h.ring
  have hy : D.N*D.K ≤ b rQy := by rw [hc rQy (by decide)]; exact h.ring
  have hl := (bhIndices_length D).le.trans ctx.sizes.rows
  have he := (rowExponent_lt D i.val).le.trans ctx.exponent
  have hpref : bhPrefixLength D ≤ M := (Nat.mul_le_mul_right _ ctx.sizes.source).trans ctx.offsets
  have hs : 2*((bhIndices D).length*(D.N*D.K))+(2*D.K)*(D.N*D.K) ≤ M := by
    apply le_trans _ ctx.positive; gcongr
  have hs' : 2*((bhIndices D).length*(D.N*D.K)) ≤ M := by omega
  let c := bhResult D M i.val b
  let d := Function.update c 0 (b 8)
  have p0 := RedKeyT.rktMpkBHC D M I i.val b h hb hz hx hy ctx.sizes.source ctx.offsets (hl.trans ctx.indices) he hs'
  have hi := bhResult_inputs D M i.val b h hpref (hl.trans ctx.indices) he hs'
  have hd := hi.update_layout 0 _ (by simpa using h.top (tR 8))
  have p1 := layout_copy_update M D.N D.K c hi.top 0 8
  have h8 : c 8 = b 8 := bhResult_other D M i.val b 8 (by decide)
  rw [h8] at p1
  have hbit : d rB1 = 1 := by
    simp only [d, Function.update_of_ne (by decide : rB1 ≠ 0)]
    exact (bhResult_other D M i.val b rB1 (by decide)).trans hb
  have p2 := compile_appendAFC M D.N D.K (decide (i = (setting D).row0)) d hd hbit
    (by simpa only [d,c,Function.update_of_ne (by decide : (4 : Fin 64) ≠ 0),bhResult_length] using hs)
  have wide := positiveResult_inputs D M i b h hpref (hl.trans ctx.indices) he hs
  have out : positiveResult D M i b ≤ b := by
    apply recover b _ hc (fun r => by simpa using wide.top (tR r))
    intro r hr
    apply positiveResult_other
    intro hm; apply hr
    simp only [publicScratch,List.mem_cons] at hm ⊢
    tauto
  apply (p0.seq (p1.seq p2)).mono le_rfl (layout_mono M D.N D.K out)
  unfold positiveTime RedKeyT.bhT RedKeyT.autGT RedKeyT.autQT RedKeyT.autBT operationBound
  have hrow := (rowExponent_lt D i.val).le
  gcongr

noncomputable def negTime (D : Dims) (M : ℕ) :=
  ringOneTime M D.N D.K + negativeCoeffTime M D.N D.K (Enum.list (α := Jh D)).length
theorem negative (ctx : Room D M I) (b : Fin 64 → ℕ)
    (h : RingInputs M D.N D.K (layout M D.N D.K b)) (hc : Caps M b) (hb : b rB1 = 1) :
    Cert (MVM.compile (negativeReadyC D.N D.K (Enum.list (α := Jh D)).length))
      (layout M D.N D.K b) (layout M D.N D.K b) (negTime D M) := by
  have hh := ctx.sizes.helpers.trans ctx.indices
  have hi := negativeReadyResult_inputs M D.N D.K (Enum.list (α := Jh D)).length b h hh ctx.negative ctx.helpers
  apply (compile_negativeReadyC M D.N D.K _ b h hb (Nat.mul_pos D.N_pos D.K_pos) hh ctx.negative ctx.helpers).mono le_rfl _ le_rfl
  apply layout_mono
  apply recover b _ hc (fun r => by simpa using hi.top (tR r))
  intro r hr
  apply negativeReadyResult_other <;> intro he <;> subst r <;> exact hr (by decide)

theorem gather (ctx : Room D M I) (js : List ℕ) (b : Fin 64 → ℕ)
    (h : RingInputs M D.N D.K (layout M D.N D.K b))
    (hc : Caps M b) (hb : b rB1 = 1) (hz : b rZ ≤ D.N * D.K)
    (hj : ∀ j ∈ js, j ≤ I) (hl : js.length ≤ I) :
    Cert (MVM.compile (gatherC D.N D.K js)) (layout M D.N D.K b)
      (layout M D.N D.K b) (gatherTime M D.N D.K I I) := by
  have hs := (Nat.mul_le_mul_right (D.N*D.K) hl).trans ctx.offsets
  have hp := compile_gatherC M D.N D.K I js b h hb hz ctx.offsets hj hs
  have hi := (gatherBase_inputs M D.N D.K b h).update_layout 4 _ hs
  have hout : Function.update (gatherBase M b) 4 (js.length * (D.N * D.K)) ≤ b := by
    apply recover b _ hc (fun r ↦ by simpa using hi.top (tR r))
    intro r hr
    have hne (s : Fin 64) (hs : s ∈ publicScratch) : r ≠ s := fun he ↦ hr (he.symm ▸ hs)
    simp [gatherBase, Function.update_of_ne (hne 1 (by decide)),
      Function.update_of_ne (hne 2 (by decide)), Function.update_of_ne (hne 3 (by decide)),
      Function.update_of_ne (hne 4 (by decide))]
  apply hp.mono le_rfl (layout_mono _ _ _ hout)
  unfold gatherTime; gcongr

theorem selectedGather (ctx : Room D M I) {α β : Type} [Enum α] [Enum β] [DecidableEq α]
    (f : β → α) (ha : (Enum.list (α := α)).length ≤ I)
    (hβ : (Enum.list (α := β)).length ≤ I) (b : Fin 64 → ℕ)
    (h : RingInputs M D.N D.K (layout M D.N D.K b))
    (hc : Caps M b) (hb : b rB1 = 1) (hz : b rZ ≤ D.N * D.K) :
    Cert (MVM.compile (gatherC D.N D.K (Enum.list.map (Enum.index ∘ f))))
      (layout M D.N D.K b) (layout M D.N D.K b) (gatherTime M D.N D.K I I) := by
  apply gather ctx _ b h hc hb hz
  · intro j hj
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hj
    exact (Enum.index_lt (f x)).le.trans ha
  · simpa only [List.length_map] using hβ

theorem pubGather (ctx : Room D M I) (i : Fin (setting D).E.W) (b : Fin 64 → ℕ)
    (h : RingInputs M D.N D.K (layout M D.N D.K b))
    (hc : Caps M b) (hb : b rB1 = 1) (hz : b rZ ≤ D.N * D.K) :
    Cert (MVM.compile (positiveGatherC D i)) (layout M D.N D.K b)
      (layout M D.N D.K b) (gatherTime M D.N D.K I I) ∧
    Cert (MVM.compile (negativeGatherC D i)) (layout M D.N D.K b)
      (layout M D.N D.K b) (gatherTime M D.N D.K I I) := by
  let : DecidableEq (PIdx (Wb D) (Jh D) (setting D).τ (setting D).E.W) := Classical.decEq _
  exact ⟨selectedGather ctx (positiveSelection D i) ctx.sizes.candidate
    ctx.sizes.positive b h hc hb hz,
    selectedGather ctx (negativeSelection D i) ctx.sizes.candidate
      ctx.sizes.negative b h hc hb hz⟩

theorem pubCopy (b : Fin 64 → ℕ)
    (h : RingInputs M D.N D.K (layout M D.N D.K b))
    (hc : Caps M b) (d s : Fin 64) (hd : d ∈ publicScratch) :
    Cert (MVM.compile (.cp d s)) (layout M D.N D.K b)
      (layout M D.N D.K b) (2 * M + 5) := by
  apply layout_copy _ _ _ b h.top
  rw [hc d hd]
  simpa using h.top (tR s)

/-- Keep the size of the literal on its register when entering the signed dot products. -/
private theorem pubNat (ctx : Room D M I) (b : Fin 64 → ℕ)
    (h : RingInputs M D.N D.K (layout M D.N D.K b))
    (hb : b rB1 = 1) (r : Fin 64) (hne : r ≠ rB1) (n : ℕ) (hn : n ≤ I) :
    Cert (MVM.compile (natC r rB1 n)) (layout M D.N D.K b)
      (layout M D.N D.K (Function.update b r I)) ((32*I+4)*(2*M+5)) := by
  apply (layout_nat_update _ _ _ b h r rB1 hne n hb (hn.trans ctx.indices)).mono le_rfl
  · apply layout_mono
    intro i
    by_cases e : i = r
    · subst i; simpa using hn
    · simp [Function.update_of_ne e]
  · gcongr

noncomputable def rowClock (D : Dims) (M I : ℕ) :=
  6*(2*M+5) + positiveTime D M I + negTime D M + 2*gatherTime M D.N D.K I I +
    2*((32*I+4)*(2*M+5)) + RedKeyT.sdT M D.N D.K I

theorem publicRow (ctx : Room D M I) (i : Fin (setting D).E.W) (b : Fin 64 → ℕ)
    (h : RingInputs M D.N D.K (layout M D.N D.K b))
    (hc : Caps M b) (hb : b rB1 = 1) (hz : b rZ ≤ D.N * D.K) :
    Cert (MVM.compile (publicRowC D i)) (layout M D.N D.K b)
      (layout M D.N D.K (Function.update b rIa (D.N * D.K)))
      (rowClock D M I) := by
  have cp := pubCopy (D := D) b h hc
  have p := positive ctx i b h hc hb hz
  have n := negative ctx b h hc hb
  obtain ⟨gp, gn⟩ := pubGather ctx i b h hc hb hz
  let c := Function.update b rQc I
  let w := Function.update c 12 I
  have hi := h.update_layout rQc I ctx.indices
  have hw := hi.update_layout 12 I ctx.indices
  have nc := pubNat ctx b h hb rQc (by decide) _ ctx.sizes.positive
  have nn := pubNat ctx c hi (by simpa [c, Function.update_of_ne (by decide : rB1 ≠ rQc)] using hb)
    12 (by decide) _ ctx.sizes.negative
  have c12 : c 12 = M := by
    rw [show c 12 = b 12 from Function.update_of_ne (by decide : (12 : Fin 64) ≠ rQc) .., hc 12 (by decide)]
  have small : w ≤ b :=
    (cap_update_le c 12 I (ctx.indices.trans_eq c12.symm)).trans
        (cap_update_le b rQc I (by rw [hc rQc (by decide)]; exact ctx.indices))
  have cap (r : Fin 64) (hr : r ∈ publicScratch) : D.N * D.K ≤ b r := by
    rw [hc r hr]; exact h.ring
  have zcap (r : Fin 64) (hr : r ∈ publicScratch) : b rZ ≤ b r := hz.trans (cap r hr)
  have qa : QueueArithmeticCaps D.N D.K b :=
    ⟨cap _ (by decide), cap _ (by decide), cap _ (by decide),
      zcap _ (by decide), zcap _ (by decide)⟩
  have eqcap (r s : Fin 64) (hr : r ∈ publicScratch) (hs : s ∈ publicScratch) :
      b r ≤ b s := by rw [hc r hr, hc s hs]
  have qc : w rQc = I := by simp [w,c,Function.update_of_ne (by decide : rQc ≠ 12)]
  have qaw : QueueArithmeticCaps D.N D.K w := by
    constructor <;> simp (config := {decide := true}) only [w,c,Function.update_apply,ite_false]
    all_goals first | exact qa.x | exact qa.y | exact qa.acc | exact qa.zeroX | exact qa.zeroY
  have sd0 := RedKeyT.rktSignedDotC_le M D.N D.K I w hw qaw
    (by simpa (config := {decide := true}) [w,c,Function.update_apply] using hz)
    qc.le (by simpa (config := {decide := true}) [w,c,Function.update_apply] using cap 13 (by decide))
    (by simpa (config := {decide := true}) [w,c,Function.update_apply] using eqcap 10 rQa (by decide) (by decide))
    (by simpa (config := {decide := true}) [w,c,Function.update_apply] using eqcap 11 rQb (by decide) (by decide))
    (by rw [qc]; exact (Function.update_self ..).le)
  have sd := sd0.mono le_rfl (layout_mono M D.N D.K (show Function.update w rIa (D.N*D.K) ≤
      Function.update b rIa (D.N*D.K) from fun r => by
    by_cases e : r = rIa
    · subst r; simp
    · simpa only [Function.update_of_ne e] using small r)) le_rfl
  have all := (cp 0 14 (by decide)).seq
    ((p.seq (cp rQa 4 (by decide))).seq
    ((n.seq (cp 10 4 (by decide))).seq
    ((cp 0 9 (by decide)).seq
    ((gp.seq (cp rQb 4 (by decide))).seq
    ((gn.seq (cp 11 4 (by decide))).seq ((nc.seq nn).seq sd))))))
  apply all.mono le_rfl le_rfl
  unfold rowClock
  omega

end AdvancedEncryption.ExpLUT.Asymptotic.Candidate

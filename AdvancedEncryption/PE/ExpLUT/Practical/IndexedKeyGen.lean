import PE.ExpLUT.Practical.ExtensionCorrespondence
import PE.ExpLUT.Practical.FiniteInstances

/-! Indexed KeyGen with a fixed number of independent candidates per
extension coefficient. The first complete candidate agrees pointwise
with the original FiniteCore code, including exhaustion and cutoff. -/
namespace AdvancedEncryption.ExpLUT.Practical.Extension
open Cslib Cslib.Probability Compact BlockSampler PreimageSampling
open scoped ENNReal
noncomputable section

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

structure Matches (p : Params) (a : Profile) : Prop where
  known : a = short ∨ a = long
  nonzero : p.sigma ≠ 0
  raw : ⌊p.sigma * IntegerTable.unit⌋₊ = a.raw
  cutoff : p.keyCutoff = a.cutoff
  size : FinitePE.extension p * p.n ≤ 22911254528

theorem small_slots : FinitePE.extension small * small.n = 10144 := by
  unfold FinitePE.extension Params.keyLength Params.helperIndices
  rw [List.length_mergeSort, List.length_map]
  decide +kernel

theorem calendar_slots : FinitePE.extension calendar * calendar.n = calSlots := by
  unfold FinitePE.extension Params.keyLength Params.helperIndices
  rw [List.length_mergeSort, List.length_map]
  decide +kernel

theorem small_matches : Matches small short := by
  refine ⟨Or.inl rfl, by norm_num [small], ?_, rfl, by rw [small_slots]; decide⟩
  apply (Nat.floor_eq_iff (by norm_num [small, IntegerTable.unit])).mpr
  norm_num [small, IntegerTable.unit, short]

theorem noisy_matches : Matches smallNoisy short := by
  exact ⟨Or.inl rfl, small_matches.nonzero, small_matches.raw, rfl, small_matches.size⟩

theorem calendar_matches : Matches calendar long := by
  refine ⟨Or.inr rfl, by norm_num [calendar], ?_, rfl, calendar_slots.le⟩
  apply (Nat.floor_eq_iff (by norm_num [calendar, IntegerTable.unit])).mpr
  norm_num [calendar, IntegerTable.unit, long]

def slots (p : Params) := FinitePE.extension p * p.n
def gap (p : Params) := p.W * FinitePE.columnBits p
def allocated (p : Params) (extra : ℕ) := tapeBits (slots p) (gap p) extra

def encode (p : Params) (z : ℤ) : ZMod p.q := z

def indexOf (p : Params) (j : Fin p.keyLength) (h : ¬j.val < p.W*p.mB) (i : Fin p.n) :
    Fin (slots p) :=
  finProdFinEquiv (⟨j.val-p.W*p.mB, by unfold FinitePE.extension; omega⟩,i)

theorem index_val (p : Params) (j : Fin p.keyLength) (h : ¬j.val < p.W*p.mB) (i : Fin p.n) :
    (indexOf p j h i).val = (j.val-p.W*p.mB)*p.n+i.val := by
  change i.val + p.n*(j.val-p.W*p.mB) = _
  ac_rfl

def inflate (p : Params) (u : Fin (slots p) → ZMod p.q) : Key p := fun j =>
  if h : j.val < p.W*p.mB then 0 else fun i => u (indexOf p j h i)

private def rows (p : Params) (f : Fin (slots p) → Option (ZMod p.q)) : Option (Key p) :=
  gather fun j => if h : j.val < p.W*p.mB then some 0
    else gather fun i => f (indexOf p j h i)

private theorem gather_some {ι α : Type} [Fintype ι] (f : ι → α) :
    gather (fun i => some (f i)) = some f := by
  simp [gather]

private theorem gather_none {ι α : Type} [Fintype ι] (f : ι → Option α) (i : ι)
    (hi : f i = none) : gather f = none := by
  unfold gather
  refine dite_eq_right fun h => ?_
  simpa [hi] using h i

private theorem rows_eq (p : Params) (f : Fin (slots p) → Option (ZMod p.q)) :
    rows p f = (gather f).map (inflate p) := by
  by_cases hs : ∀ i, (f i).isSome
  · let g := fun i => (f i).get (hs i)
    have he : f = (fun i => some (g i)) := funext fun i => (Option.some_get (hs i)).symm
    rw [he, gather_some, Option.map_some, rows, ← gather_some (inflate p g)]
    apply congrArg gather
    funext j
    unfold inflate
    split
    · rfl
    · exact gather_some _
  · push Not at hs
    obtain ⟨s,hs⟩ := hs
    have hz : f s = none := by cases h : f s <;> simp_all
    rw [gather_none f s hz, Option.map_none]
    obtain ⟨⟨b,i⟩,hb⟩ := (@finProdFinEquiv (FinitePE.extension p) p.n).surjective s
    have hl := b.isLt
    unfold FinitePE.extension at hl
    let j : Fin p.keyLength := ⟨p.W*p.mB+b.val, by omega⟩
    have hj : ¬j.val < p.W*p.mB := by dsimp [j]; omega
    have hi : indexOf p j hj i = s := by
      rw [← hb]
      unfold indexOf
      apply congrArg finProdFinEquiv
      refine Prod.ext ?_ rfl
      apply Fin.ext
      exact Nat.add_sub_cancel_left _ _
    unfold rows
    apply gather_none _ j
    rw [dite_eq_right hj]
    apply gather_none _ i
    rwa [hi]

variable {p : Params} {a : Profile}

def firstDraw (p : Params) (a : Profile) (w : List Bool) (s : Fin (slots p)) :=
  readCandidate a (encode p) (slice w (s.val*width) width)

private theorem first_draw_eq (hm : Matches p a) (w : List Bool)
    (hw : slots p*width ≤ w.length) (s : Fin (slots p)) :
    firstDraw p a w s = (do
      let z ← FinitePE.gaussian ⟨0, ⌊p.sigma * IntegerTable.unit⌋₊, factors⟩ w (s.val*width)
      if (some p.keyCutoff).any (fun b => decide (b < z.natAbs)) then none
      else some (z : ZMod p.q)) := by
  have hlen : s.val*width + width ≤ w.length := by
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right _ s.isLt).trans hw
  have hv := table_valid hm.known
  rw [hm.raw, hm.cutoff]
  have hg : FinitePE.gaussian (parameters a) w (s.val*width) =
      layer (one a) 128 (slice w (s.val*width) width) := by
    rw [FinitePE.gaussian, dite_eq_left hv, ← sample_eq hm.known hv, slice_list _ _ _ hlen]
    rfl
  change _ = (FinitePE.gaussian (parameters a) w (s.val*width)).bind _
  rw [hg]
  simp [firstDraw, readCandidate, applyCut, encode]

/-- The trailing coefficients in the original key are exactly the first
candidate rows. The leading coefficients are reserved for the anchors. -/
theorem first_extension (hm : Matches p a) (w : List Bool) (hw : slots p*width ≤ w.length) :
    (FinitePE.extensionDraw p factors).read w =
      (gather (firstDraw p a w)).map (inflate p) := by
  rw [← rows_eq]
  unfold FinitePE.extensionDraw rows
  dsimp only
  apply congrArg gather
  funext j
  by_cases hj : j.val < p.W*p.mB
  · rw [ite_eq_left hj, dite_eq_left hj]
  · simp only [hj, ↓reduceIte, FinitePE.noisePoly, hm.nonzero]
    apply congrArg gather
    funext i
    rw [first_draw_eq hm w hw, index_val, Nat.add_mul]
    rfl

variable (H : FinitePE.Fits p) (P : SpectralSampler.Profile p) (D : Tables p)
  (F : FinitePE.BP p) (K : FinitePE.PK p) (T : Trap p)

def finish (u : Fin (slots p) → ZMod p.q) (w : List Bool) : Option (Key p) :=
  let v := inflate p u
  ((FinitePE.anchors H P D K T F v).read w).bind (FinitePE.checkedKey v)

def key (a : Profile) (extra : ℕ) :=
  readKey a (encode p) (slots p) (gap p) extra (finish H P D F K T)

theorem allocation (p : Params) : allocated p 0 = FinitePE.keyBits p := by
  rw [allocated, tapeBits, Nat.zero_add, one_mul]
  rfl

private theorem first_prefix (p : Params) (a : Profile) (w : List Bool) :
    firstDraw p a (w.take (slots p*width)) = firstDraw p a w := by
  funext s
  unfold firstDraw
  apply congrArg (readCandidate a (encode p))
  funext j
  have h : s.val*width + j.val < slots p*width :=
    (Nat.add_lt_add_left j.isLt (s.val*width)).trans_le
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ s.isLt)
  simp [slice, List.getD, h]

private theorem first_once {α : Type} (f : Fin 1 → Option α) : first 1 f = f 0 := by
  rw [first]
  cases f 0 <;> rfl

private theorem indexed_zero (p : Params) (a : Profile) (w : List Bool)
    (hl : slots p*width + gap p = w.length) :
    indexed a (encode p) (slots p) (gap p) 0 w =
      (gather (firstDraw p a w), w.drop (slots p*width)) := by
  have ha : List.ofFn (slice w (slots p*width) (gap p)) = w.drop (slots p*width) := by
    rw [slice_list _ _ _ hl.le, FinitePE.slot, List.take_of_length_le]
    rw [List.length_drop]
    omega
  rw [indexed, ha]
  refine Prod.ext ?_ rfl
  dsimp only
  apply congrArg gather
  funext i
  rw [first_once]
  simp [firstDraw, offset]

theorem key_original (hm : Matches p a) (w : List Bool) (hw : w.length = FinitePE.keyBits p) :
    key H P D F K T a 0 w = FinitePE.keyGen H P factors D F K T w := by
  have hl : slots p*width + gap p = w.length := hw.symm
  have he : (FinitePE.extensionDraw p factors).read (w.take (slots p*width)) =
      (gather (firstDraw p a w)).map (inflate p) := by
    rw [first_extension hm, first_prefix]
    rw [List.length_take]
    omega
  rw [key, readKey, indexed_zero p a w hl]
  simp only [FinitePE.keyGen, FiniteSampler.Draw.attempt, FiniteSampler.Draw.thenRead,
    show (FinitePE.extensionDraw p factors).size = slots p*width from rfl,
    he, Option.bind_map]
  rfl

def law (a : Profile) (extra : ℕ) : PMF (Option (Key p)) :=
  (BitString.uniformList (allocated p extra)).map (key H P D F K T a extra)

theorem original_law (hm : Matches p a) :
    law H P D F K T a 0 =
      (BitString.uniformList (FinitePE.keyBits p)).map (FinitePE.keyGen H P factors D F K T) := by
  rw [law, allocation]
  exact PMF.map_congr_on_support _ _ _ fun w hw => key_original H P D F K T hm w
    (BitString.length_of_mem_support_uniformList hw)

theorem calendar_original_abort (P : SpectralSampler.Profile calendar) (D : Tables calendar)
    (F : FinitePE.BP calendar) (K : FinitePE.PK calendar) (T : Trap calendar) :
    1/2 < (((BitString.uniformList (FinitePE.keyBits calendar)).map
      (FinitePE.keyGen FinitePE.calendar_fits P factors D F K T)) none).toReal := by
  rw [← original_law FinitePE.calendar_fits P D F K T calendar_matches]
  let _ : NeZero calendar.q := ⟨FinitePE.calendar_fits.hq.ne'⟩
  exact (stage_law _ _ (encode calendar) (slots calendar) (gap calendar)
    (finish FinitePE.calendar_fits P D F K T) long calendar_matches.known).2.2.1 rfl calendar_slots

theorem success_scale (hm : Matches p a) (r : ℕ) (k : Key p) :
    law H P D F K T a r (some k) =
      scale (candidate a (encode p) 128) (r+1) ^ slots p *
        ((BitString.uniformList (FinitePE.keyBits p)).map (FinitePE.keyGen H P factors D F K T))
          (some k) := by
  let _ : NeZero p.q := ⟨H.hq.ne'⟩
  rw [← original_law H P D F K T hm]
  exact (stage_law _ _ (encode p) (slots p) (gap p)
    (finish H P D F K T) a hm.known).1 r k

theorem five_abort (hm : Matches p a) (δ : ℝ≥0∞)
    (h : ∀ v, (∀ i, (v i : ZMod p.q).valMinAbs.natAbs ≤ p.keyCutoff) →
      ((BitString.uniformList (gap p)).map (finish H P D F K T v)) none ≤ δ) :
    law H P D F K T a 4 none ≤ ENNReal.ofReal (1/2^128) + δ := by
  let _ : NeZero p.q := ⟨H.hq.ne'⟩
  apply (stage_law _ _ (encode p) (slots p) (gap p)
    (finish H P D F K T) a hm.known).2.2.2 δ hm.size
  intro v hv
  apply h
  intro i
  have hval := ((word_law _ (encode p)).1 a hm.known).2.2.1 (slots p) 5 v
  rw [hval, batch_mass] at hv
  have hi : candidate a (encode p) 128 (some (v i)) ≠ 0 := by
    intro hi
    exact hv (by rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero])
  obtain ⟨x,_,he⟩ := (PMF.mem_support_map_iff _ _ _).mp ((PMF.mem_support_iff _ _).mpr hi)
  cases x with
  | none => cases he
  | some z =>
    change (if a.cutoff < z.natAbs then none else some (encode p z)) = some (v i) at he
    split at he
    · cases he
    · rename_i hz
      rw [← Option.some.inj he, hm.cutoff]
      apply le_trans _ (le_of_not_gt hz)
      unfold encode
      have hnat (n : ℕ) : (n : ZMod p.q).valMinAbs.natAbs ≤ n := by
        rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.val_natCast]
        exact (min_le_left _ _).trans (Nat.mod_le _ _)
      cases z with
      | ofNat n => simpa using hnat n
      | negSucc n =>
        rw [Int.cast_negSucc, ZMod.natAbs_valMinAbs_neg]
        simpa using hnat (n+1)

#print axioms first_extension
#print axioms key_original
#print axioms calendar_original_abort
#print axioms success_scale
#print axioms five_abort

end
end AdvancedEncryption.ExpLUT.Practical.Extension

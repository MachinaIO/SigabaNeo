import PE.ExpLUT.RunStripePassSpec

/-! # Fetching a padded row for either transform direction -/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Grid

namespace FeedProof

variable {D : Dims} {κ : ℕ} {p : Plan} {e : Env} {s : Bank D}

private theorem cell_index (κ : ℕ) (e : Env) (b : String) (i : ℕ) :
    (cell b).idx.eval κ (bindVar e "c" i) = i := by
  simp [cell, Index.eval, Size.eval, bindVar]

/-- The selector must be able to read the source across the whole physical
window, even though only the prefix below the cutoff affects the result. -/
private theorem maskedRow (h : Params D p e) (hz : s "O" 0 = 0)
    (mask : String) (src : Ref) (cut : ℕ) (addr : ℕ → ℕ)
    (hm : mask ≠ "row") (hs : src.buf ≠ "row")
    (hc : cap D p mask = 3 * span p)
    (hmask : ∀ i < span p, s mask i = if i < cut then 0 else 1)
    (hidx : ∀ i, src.idx.eval κ (bindVar e "c" i) = addr i)
    (hfit : ∀ i < span p, addr i < cap D p src.buf) :
    ∃ t, Runs D κ p e (.loop "c" "F" (.select (cell "row") (cell mask) (ptr "O") src)) s t ∧
      Preserves s t ["row"] ∧
      ∀ i < span p, t "row" i = if i < cut then s src.buf (addr i) else 0 := by
  let I := fun n (v : Bank D) => Preserves s v ["row"] ∧
    ∀ i < n, v "row" i = if i < cut then s src.buf (addr i) else 0
  refine Runs.loop_inv (I := I) (n := span p) h.f ⟨fun _ _ => rfl, by simp⟩ ?_
  rintro i hi v ⟨frame, prev⟩
  have fit (b : String) (hb : cap D p b = 3 * span p) :
      FitsRef D κ p (bindVar e "c" i) (cell b) := by
    refine ⟨?_, by decide⟩
    rw [cell_index]
    change i + 1 ≤ cap D p b
    rw [hb]
    omega
  have zero : FitsRef D κ p (bindVar e "c" i) (ptr "O") := by
    change 0 + 1 ≤ 3 * span p ∧ 0 < 1
    omega
  have source : FitsRef D κ p (bindVar e "c" i) src := by
    refine ⟨?_, by decide⟩
    rw [hidx]
    exact hfit i hi
  have run := Runs.sel (s := v) (fit "row" rfl) (fit mask hc) zero source
  unfold set get at run
  rw [cell_index, cell_index, hidx] at run
  change Runs _ _ _ _ _ v (put v "row" i
    (if v mask i = 0 then v src.buf (addr i) else v "O" 0)) at run
  rw [frame mask (by simp [hm]), frame src.buf (by simp [hs]),
    frame "O" (by decide), hz, hmask i hi] at run
  refine ⟨_, run, ?_, ?_⟩
  · intro b hb
    exact (Function.update_of_ne (by simpa using hb : b ≠ "row") _ _).trans (frame b hb)
  · intro j hj
    unfold put
    rw [Function.update_self]
    by_cases he : j = i
    · subst j
      rw [Function.update_self]
      by_cases hcut : i < cut <;> simp [hcut, unit_ne_zero D]
    · rw [Function.update_of_ne he, prev j (by omega)]

private def tableRef : Ref := ⟨"table",0,[("c","T"),("j",1)]⟩

private theorem inverse (h : Params D p e) (hf : Fixed p s) {rows : Rows D}
    (ht : Holds p s "table" rows) (hj : e "j" < p.T) :
    ∃ t, Runs D κ p e (Slots.feedRow true) s t ∧ Preserves s t ["row"] ∧
      ∀ i < span p, t "row" i = if i < p.P then rows (e "j") i else 0 := by
  have idx (i : ℕ) : tableRef.idx.eval κ (bindVar e "c" i) = i*p.T + e "j" := by
    simp [tableRef, Index.eval, Size.eval, bindVar, h.t, mul_comm]
  have fit (i : ℕ) (hi : i < span p) : i*p.T + e "j" < cap D p tableRef.buf := by
    change i*p.T + e "j" < span p * p.T
    have := Nat.mul_le_mul_right p.T hi
    rw [Nat.succ_mul] at this
    omega
  obtain ⟨t, run, frame, read⟩ := maskedRow h hf.zero "outside" tableRef p.P
    (fun i => i*p.T + e "j") (by decide) (by decide) rfl hf.outside idx fit
  refine ⟨t, run, frame, ?_⟩
  intro i hi
  rw [read i hi]
  split
  · exact ht _ hj i ‹i < p.P›
  · rfl

private theorem forward (h : Params D p e) (hf : Fixed p s) (x : Mem D)
    (hin : ∀ i < span p, s "input" i = if i < p.B*p.m then x i else 0)
    (hj : e "j" < p.T) (hp : s "pos" 0 = ↑(e "j"*p.m)) :
    ∃ t, Runs D κ p e (Slots.feedRow false) s t ∧
      Preserves s t ["part","tmp","test","row"] ∧
      ∀ i < span p, t "row" i = if i < p.P then chunk p x (e "j") i else 0 := by
  have pos : (s "pos" 0).val = e "j"*p.m := by
    rw [hp, ZMod.val_natCast_of_lt ((shift_fit p hj).trans h.width)]
  have input : zext (D := D) p (s "input") = fun u => if u < p.B*p.m then x u else 0 := by
    funext u
    unfold zext
    split
    · exact hin u ‹u < span p›
    · have := span_degree p
      exact (ite_eq_right (by omega)).symm
  obtain ⟨u, slide, keep, part⟩ := slide_grid (κ := κ) false "part" "input" "pos" h hf.zero
    (by rw [pos]; exact shift_fit p hj) (by decide) (by decide) (by decide) (by decide) (by decide)
  have disjoint : ∀ b ∈ constants, b ∉ ["part","tmp","test"] := by decide
  have fixed : Fixed p u := hf.keep fun b hb => keep b (disjoint b hb)
  obtain ⟨t, run, frame, read⟩ := maskedRow h fixed.zero "tail" (cell "part") p.m
    (fun i => i) (by decide) (by decide) rfl fixed.tail (cell_index κ e "part")
    (by intro i hi; change i < 3 * span p; omega)
  refine ⟨t, Runs.cons slide (.cons run .nil), ?_, ?_⟩
  · intro b hb
    simp at hb
    rw [frame b (by simp [hb]), keep b (by simp [hb])]
  · intro i hi
    rw [read i hi]
    change (if i < p.m then u "part" i else 0) = _
    by_cases hiP : i < p.P
    · rw [ite_eq_left hiP, part i hi, pos, input]
      exact padded_chunk p x (e "j") i
    · have hm : ¬i < p.m := by unfold Plan.P Plan.M at hiP; omega
      rw [ite_eq_right hiP, ite_eq_right hm]

end FeedProof

/-- Both source layouts produce a row padded with zeros to the full scan length. -/
theorem feed_grid : FeedSpec := by
  intro D κ p e s inv rows h hf origin hj hp
  cases inv
  · rw [Origin, ite_eq_right (by decide)] at origin
    obtain ⟨x, rfl, hin⟩ := origin
    exact FeedProof.forward h hf x hin hj hp
  · obtain ⟨t, run, frame, read⟩ := FeedProof.inverse (κ := κ) h hf (rows := rows) origin hj
    refine ⟨t, run, ?_, read⟩
    intro b hb
    exact frame b (by simp at hb; simp [hb])

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes

import PE.ExpLUT.RunStripePassSpec

/-! # One padded Horner step in either transform direction -/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Grid

namespace RotateProof

variable {D : Dims} {κ i : ℕ} {p : Plan} {e : Env} {s : Bank D}

private theorem cellIndex (b : String) :
    (cell b).idx.eval κ (bindVar e "c" i) = i := by
  simp [cell, Index.eval, Size.eval, bindVar]

private theorem cellFits {b : String} (hi : i < span p) (hb : cap D p b = 3 * span p) :
    FitsRef D κ p (bindVar e "c" i) (cell b) := by
  unfold FitsRef
  rw [cellIndex]
  change i + 1 ≤ cap D p b ∧ 0 < 1
  rw [hb]
  omega

private theorem ptrFits {b : String} (hb : cap D p b = 3 * span p) :
    FitsRef D κ p e (ptr b) := by
  change 0 + 1 ≤ cap D p b ∧ 0 < 1
  rw [hb]
  have := span_pos p
  omega

/-- The unprocessed suffix still contains the previous sum. -/
private theorem sumLoop {body : Node} (h : Params D p e) (v : Mem D)
    (step : ∀ i < span p, ∀ t : Bank D, Preserves s t ["sum"] → t "sum" i = s "sum" i →
      Runs D κ p (bindVar e "c" i) body t (put t "sum" i (v i))) :
    ∃ t, Runs D κ p e (.loop "c" "F" body) s t ∧ Preserves s t ["sum"] ∧
      ∀ i < span p, t "sum" i = v i := by
  let I := fun j (t : Bank D) => Preserves s t ["sum"] ∧
    ∀ i, t "sum" i = if i < j then v i else s "sum" i
  have init : I 0 s := ⟨fun _ _ => rfl, by simp⟩
  have next : ∀ j < span p, ∀ t, I j t → ∃ u,
      Runs D κ p (bindVar e "c" j) body t u ∧ I (j+1) u := by
    rintro j hj t ⟨ft, ht⟩
    refine ⟨_, step j hj t ft (by simp [ht]), ?_, ?_⟩
    · intro b hb
      exact (Function.update_of_ne (show b ≠ "sum" by simpa using hb) _ _).trans (ft b hb)
    · intro i
      by_cases he : i = j
      · subst i
        simp [put]
      · simp [put, he, ht, show i < j+1 ↔ i < j by omega]
  obtain ⟨t, rt, ft, ht⟩ := Runs.loop_inv (show Size.eval κ e "F" = span p from h.f) init next
  exact ⟨t, rt, ft, fun i hi => (ht i).trans (ite_eq_left hi)⟩

private theorem accumulate (h : Params D p e) (s : Bank D) :
    ∃ t, Runs D κ p e (.loop "c" "F" (add (cell "sum") (cell "sum") (cell "row"))) s t ∧
      Preserves s t ["sum"] ∧ ∀ i < span p, t "sum" i = s "sum" i + s "row" i := by
  apply sumLoop h (fun i => s "sum" i + s "row" i)
  intro i hi t ft hu
  have hz : FitsRef D κ p (bindVar e "c" i) (cell "sum") := cellFits hi rfl
  have hr := Runs.add (s := t) (h.bind "c" i (by decide)).k hz hz
    (cellFits (b := "row") hi rfl)
  unfold set get at hr
  simp only [cellIndex] at hr
  change Runs _ _ _ _ _ t (put t "sum" i (t "sum" i + t "row" i)) at hr
  rw [hu, ft "row" (by decide)] at hr
  exact hr

private def merge : Node := .seq [
  add (cell "sum") (cell "direct") (cell "wrap"),
  .select (cell "sum") (cell "outside") (ptr "O") (cell "sum")]

private theorem mergeLoop (h : Params D p e) (hz : s "O" 0 = 0)
    (hm : ∀ i < span p, s "outside" i = if i < p.P then 0 else 1) :
    ∃ t, Runs D κ p e (.loop "c" "F" merge) s t ∧ Preserves s t ["sum"] ∧
      ∀ i < span p, t "sum" i = if i < p.P then s "direct" i + s "wrap" i else 0 := by
  apply sumLoop h (fun i => if i < p.P then s "direct" i + s "wrap" i else 0)
  intro i hi t ft _
  have hs : FitsRef D κ p (bindVar e "c" i) (cell "sum") := cellFits hi rfl
  let u := put t "sum" i (s "direct" i + s "wrap" i)
  have ra := Runs.add (s := t) (h.bind "c" i (by decide)).k hs
    (cellFits (b := "direct") hi rfl) (cellFits (b := "wrap") hi rfl)
  unfold set get at ra
  simp only [cellIndex] at ra
  change Runs _ _ _ _ _ t (put t "sum" i (t "direct" i + t "wrap" i)) at ra
  rw [ft "direct" (by decide), ft "wrap" (by decide)] at ra
  have rs := Runs.sel (s := u) hs (cellFits (b := "outside") hi rfl)
    (ptrFits (b := "O") rfl) hs
  unfold set get at rs
  simp only [cellIndex] at rs
  change Runs _ _ _ _ _ u (put u "sum" i
    (if u "outside" i = 0 then u "sum" i else u "O" 0)) at rs
  refine Runs.cons ra (.cons ?_ .nil)
  by_cases hin : i < p.P <;>
    simpa [u, put, ft "outside" (by decide), ft "O" (by decide), hm i hi, hz, hin,
      unit_ne_zero D] using rs

/-- Only indices within the period are consulted by the cyclic rotation. -/
private theorem combine (inv : Bool) {k : ℕ} (hk : k < p.T) (v x : Mem D)
    (hv : ∀ i < span p, v i = if i < p.P then x i else 0) (hi : i < p.P) :
    slideAt (!inv) (k*p.step) (zext (D := D) p v) i +
      slideAt inv (p.P-k*p.step) (zext (D := D) p v) i = rotate p inv k x i := by
  have hz : ∀ j, p.P ≤ j → zext (D := D) p v j = 0 := by
    intro j hj
    by_cases h : j < span p
    · simp [zext, h, hv j h, not_lt.mpr hj]
    · simp [zext, h]
  have hx : ∀ j < p.P, zext (D := D) p v j = x j := by
    intro j hj
    have h := hj.trans (period_lt_span p)
    simp [zext, h, hv j h, hj]
  rw [barrel_rotate p inv hk _ hz hi]
  have := p.shift_lt hk
  cases inv <;> simp only [rotate, left, right, Bool.false_eq_true, ite_true, ite_false] <;>
    apply hx <;> split <;> omega

end RotateProof
open RotateProof

/-- Feed one row, rotate its accumulated sum, restore padding and advance the input offset. -/
theorem rotate_grid (feed : FeedSpec) : RotateSpec := by
  intro D κ p e s inv rows h fixed origin hj hk pos tw other old
  obtain ⟨a, ra, fa, row⟩ := feed (κ := κ) h fixed origin hj pos
  obtain ⟨b, rb, fb, added⟩ := accumulate (κ := κ) h a
  let x := fun i => horner p inv rows (e "k") (e "j") i + rows (e "j") i
  have sum : ∀ i < span p, b "sum" i = if i < p.P then x i else 0 := by
    intro i hi
    rw [added i hi, fa "sum" (by decide), old i hi, row i hi]
    by_cases hin : i < p.P <;> simp [hin, x]
  have zero : b "O" 0 = 0 := by rw [fb _ (by decide), fa _ (by decide), fixed.zero]
  have ht := step_fit p hk
  have ht' : (b "twiddle" 0).val = e "k"*p.step := by
    rw [fb _ (by decide), fa _ (by decide), tw, ZMod.val_natCast_of_lt (ht.trans h.width)]
  obtain ⟨c, rc, fc, direct⟩ := slide_grid (κ := κ) (!inv) "direct" "sum" "twiddle"
    h zero (ht'.symm ▸ ht) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ho : p.P - e "k"*p.step < span p := (Nat.sub_le _ _).trans_lt (period_lt_span p)
  have ho' : (c "other" 0).val = p.P - e "k"*p.step := by
    rw [fc _ (by decide), fb _ (by decide), fa _ (by decide), other,
      ZMod.val_natCast_of_lt (ho.trans h.width)]
  obtain ⟨d, rd, fd, wrap⟩ := slide_grid (κ := κ) inv "wrap" "sum" "other" h
    (by rw [fc _ (by decide), zero]) (ho'.symm ▸ ho)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have keep : Preserves s d ["part","tmp","test","row","sum","direct","wrap"] := by
    intro n hn
    simp at hn
    rw [fd n (by simp [hn]), fc n (by simp [hn]), fb n (by simp [hn]), fa n (by simp [hn])]
  obtain ⟨t, rt, ft, merged⟩ := mergeLoop (κ := κ) (s := d) h
    (by rw [keep _ (by decide), fixed.zero])
    (by rw [keep "outside" (by decide)]; exact fixed.outside)
  have hp : FitsRef D κ p e (ptr "pos") := ptrFits rfl
  have ru := Runs.add (s := t) h.k hp hp (ptrFits (b := "block") rfl)
  change Runs _ _ _ _ _ t (put t "pos" 0 (t "pos" 0 + t "block" 0)) at ru
  refine ⟨_, Runs.cons ra (.cons rb (.cons rc (.cons rd (.cons rt (.cons ru .nil))))), ?_, ?_, ?_⟩
  · intro n hn
    simp [rowWork] at hn
    rw [put, Function.update_of_ne (show n ≠ "pos" by simp [hn]),
      ft n (by simp [hn]), keep n (by simp [hn])]
  · simp only [put, Function.update_self, ft "pos" (by decide), ft "block" (by decide),
      keep "pos" (by decide), keep "block" (by decide), pos, fixed.block, add_mul, one_mul,
      Nat.cast_add]
  · intro i hi
    rw [put, Function.update_of_ne (by decide : "sum" ≠ "pos"), merged i hi]
    by_cases hin : i < p.P
    · rw [ite_eq_left hin, ite_eq_left hin, fd "direct" (by decide), direct i hi, wrap i hi,
        fc "sum" (by decide), ht', ho', RotateProof.combine inv hk _ x sum hin, horner]
    · rw [ite_eq_right hin, ite_eq_right hin]

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes

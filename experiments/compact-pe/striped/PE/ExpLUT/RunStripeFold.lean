import PE.ExpLUT.RunStripeContracts

/-!
# Folding the interleaved convolution grid

The digit copies extend a periodic prefix by one word per iteration.
The two selects stage the next base in J while every read of R still
sees the original bank. Only the final bulk copy changes R.
-/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Grid

namespace FoldGrid

variable {D : Dims} {κ : ℕ} {p : Plan} {e : Env} {s v w : Bank D} {c : ℕ}

private def columnBody : Node := .seq [
  .copy (cell "Dg" "c" "T") (cell "Dg") 1,
  times (ptr "digitBit") (cell "Dg") (cell "V"),
  add (cell "A") (cell "A") (ptr "digitBit"),
  add (cell "V") (cell "V") (cell "V"),
  .select (cell "J") (cell "H" "r" 1) (cell "R") (cell "R" "c" "T"),
  .select (cell "V") (cell "H" "r" 1) (cell "J") (cell "V")]

private def changes := ["Dg","digitBit","V","A","J"]

private structure Effect (p : Plan) (e : Env) (c : ℕ) (v w : Bank D) : Prop where
  frame : Preserves v w changes
  digit : w "Dg" = Function.update (v "Dg") (p.T + c) (v "Dg" c)
  acc : w "A" = Function.update (v "A") c (v "A" c + v "Dg" c * v "V" c)
  scale : w "V" = Function.update (v "V") c
    (if marker e v = 0 then v "V" c + v "V" c else v "R" c)
  base : w "J" = Function.update (v "J") c
    (if marker e v = 0 then v "R" (p.T + c) else v "R" c)

-- Name each intermediate bank and expose just its two read rules.
private structure Write (v w : Bank D) (b : String) (i : ℕ) (x : ZMod D.q) : Prop where
  same : w b = Function.update (v b) i x
  other : ∀ a, a ≠ b → w a = v a

private theorem save {n : Node} {z : Ref} {x : ZMod D.q}
    (h : Runs D κ p e n v (set v κ e z x)) :
    ∃ w, Runs D κ p e n v w ∧ Write v w z.buf (z.idx.eval κ e) x := by
  exact ⟨_, h, by simp [set, put], fun a ha => Function.update_of_ne ha _ _⟩

private theorem column (hp : Params D p e) (hr : e "r" < span p) (hc : c < 2 * span p)
    (hd : zabs (v "Dg" c) ≤ 16) :
    ∃ w, Runs D κ p (bindVar e "c" c) columnBody v w ∧ Effect p e c v w := by
  let f := bindVar e "c" c
  have hk : f "K" = D.K := hp.k
  have ht := T_le_span p
  have hpos := p.T_pos
  have fits (b : String) (hb : cap D p b = 3 * span p) :
      FitsRef D κ p f (cell b) ∧ FitsRef D κ p f (cell b "c" "T") := by
    simp [FitsRef, cell, Index.eval, Size.eval, f, bindVar, hp.t, hb]
    omega
  obtain ⟨d, d'⟩ := fits "Dg" rfl
  obtain ⟨r, r'⟩ := fits "R" rfl
  have a := (fits "A" rfl).1
  have j := (fits "J" rfl).1
  have y := (fits "V" rfl).1
  have u : FitsRef D κ p f (ptr "digitBit") := by
    change 0 + 1 ≤ 3 * span p ∧ 0 < 1
    omega
  have tag : FitsRef D κ p f (cell "H" "r" 1) := by
    have hcap : cap D p "H" = 3 * span p := rfl
    simp [FitsRef, cell, Index.eval, Size.eval, f, bindVar, hcap]
    omega
  obtain ⟨v₁, h₁, w₁⟩ := save (Runs.copy_one (s := v) d' d)
  simp [get, cell, Index.eval, Size.eval, f, bindVar, hp.t] at w₁
  have hn : c ≠ p.T + c := by omega
  have small : zabs (get v₁ κ f (cell "Dg")) ≤ 16 := by
    simpa [get, cell, Index.eval, Size.eval, f, bindVar, w₁.same,
      Function.update_of_ne hn] using hd
  obtain ⟨v₂, h₂, w₂⟩ := save (Runs.times hk u d y small)
  obtain ⟨v₃, h₃, w₃⟩ := save (Runs.add (s := v₂) hk a a u)
  obtain ⟨v₄, h₄, w₄⟩ := save (Runs.add (s := v₃) hk y y y)
  obtain ⟨v₅, h₅, w₅⟩ := save (Runs.sel (s := v₄) j tag r r')
  obtain ⟨w, h₆, w₆⟩ := save (Runs.sel (s := v₅) y tag j y)
  simp [get, cell, ptr, Index.eval, Size.eval, f, bindVar, hp.t] at w₂ w₃ w₄ w₅ w₆
  refine ⟨w, .cons h₁ (.cons h₂ (.cons h₃ (.cons h₄ (.cons h₅ (.cons h₆ .nil))))),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb
    simp [changes] at hb
    obtain ⟨bd, bw, bv, ba, bj⟩ := hb
    rw [w₆.other b bv, w₅.other b bj, w₄.other b bv, w₃.other b ba,
      w₂.other b bw, w₁.other b bd]
  · simp [w₆.other, w₅.other, w₄.other, w₃.other, w₂.other, w₁.same]
  · simp [w₆.other, w₅.other, w₄.other, w₃.same, w₂.same, w₂.other,
      w₁.same, w₁.other, Function.update_of_ne hn]
  · by_cases hm : marker e v = 0
    all_goals
      unfold marker at hm ⊢
      simp [w₆.same, w₅.same, w₅.other, w₄.same, w₄.other, w₃.other,
        w₂.other, w₁.other, hm]
  · simp [marker, w₆.other, w₅.same, w₄.other, w₃.other, w₂.other, w₁.other]
    rfl

-- Each of A, V and J has a completed prefix and an untouched suffix.
private def Staged {α : Type} (x f : ℕ → α) (n : ℕ) (y : ℕ → α) : Prop :=
  ∀ i, y i = if i < n then f i else x i

private theorem Staged.advance {α : Type} {x f y : ℕ → α} {z : α}
    (h : Staged x f c y) (hz : z = f c) :
    Staged x f (c + 1) (Function.update y c z) := by
  intro i
  by_cases hi : i = c
  · subst i
    simp [hz]
  · simp only [Function.update_of_ne hi, h i, show i < c + 1 ↔ i < c by omega]

private structure Inv (p : Plan) (e : Env) (s : Bank D) (c : ℕ) (v : Bank D) : Prop where
  frame : Preserves s v changes
  digit : ∀ i < p.T + c, v "Dg" i = s "Dg" (i % p.T)
  acc : Staged (s "A") (fun i => s "A" i + s "Dg" (i % p.T) * s "V" i) c (v "A")
  scale : Staged (s "V") (fun i =>
    if marker e s = 0 then s "V" i + s "V" i else s "R" i) c (v "V")
  base : Staged (s "J") (fun i =>
    if marker e s = 0 then s "R" (p.T + i) else s "R" i) c (v "J")

private theorem initial : Inv p e s 0 s := by
  refine ⟨fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [Nat.mod_eq_of_lt (by omega : i < p.T)]
  all_goals simp [Staged]

private theorem advance (h : Inv p e s c v) (hw : Effect p e c v w) :
    Inv p e s (c + 1) w := by
  have hd := h.digit c (Nat.lt_add_of_pos_left p.T_pos)
  have ha : v "A" c = s "A" c := by simpa using h.acc c
  have hy : v "V" c = s "V" c := by simpa using h.scale c
  have hr := h.frame "R" (by decide)
  have hm : marker e v = marker e s := by
    unfold marker
    rw [h.frame "H" (by decide)]
  refine ⟨fun b hb => (hw.frame b hb).trans (h.frame b hb), ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hw.digit]
    by_cases he : i = p.T + c
    · subst i
      rw [Function.update_self, hd, Nat.add_mod_left]
    · rw [Function.update_of_ne he, h.digit i (by omega)]
  · rw [hw.acc]
    apply h.acc.advance
    rw [ha, hd, hy]
  · rw [hw.scale]
    apply h.scale.advance
    rw [hm, hy, hr]
  · rw [hw.base]
    apply h.base.advance
    rw [hm, hr]

private theorem columns (hp : Params D p e) (hr : e "r" < span p)
    (hd : ∀ j < p.T, zabs (s "Dg" j) ≤ 16) :
    ∃ v, Runs D κ p e (.loop "c" (.mul 2 "F") columnBody) s v ∧
      Inv p e s (2 * span p) v := by
  refine Runs.loop_inv (I := Inv p e s) (by simp [Size.eval, hp.f]) initial ?_
  intro c hc v h
  have small : zabs (v "Dg" c) ≤ 16 := by
    rw [h.digit c (Nat.lt_add_of_pos_left p.T_pos)]
    exact hd _ (Nat.mod_lt _ p.T_pos)
  obtain ⟨w, run, effect⟩ := column (κ := κ) hp hr hc small
  exact ⟨w, run, advance h effect⟩

end FoldGrid

open FoldGrid in
/-- Execute the last two nodes of a tick, including the delayed update to R. -/
theorem fold_grid : FoldSpec := by
  intro D κ p e s hp hr hd
  obtain ⟨v, loopRun, h⟩ := columns (κ := κ) hp hr hd
  have ht := T_le_span p
  have pos := span_pos p
  have dst : FitsRef D κ p e (ptr "R" "T") (2 * span p) := by
    change e "T" + 2 * span p ≤ 3 * span p ∧ 0 < 2 * span p
    rw [hp.t]
    omega
  have src : FitsRef D κ p e (ptr "J") (2 * span p) := by
    change 0 + 2 * span p ≤ 3 * span p ∧ 0 < 2 * span p
    omega
  have copyRun := Runs.copy (s := v) (sz := .mul 2 "F")
    (by simp [Size.eval, hp.f]) dst src
  simp [ptr, Index.eval, Size.eval, hp.t] at copyRun
  refine ⟨_, .cons loopRun (.cons copyRun .nil), ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb
    simp at hb
    obtain ⟨bd, bw, bv, ba, bj, br⟩ := hb
    rw [writeRange, Function.update_of_ne br]
    exact h.frame b (by simp [changes, bd, bw, bv, ba, bj])
  · intro i hi
    simp [writeRange, h.acc i, hi]
  · intro i hi
    simp [writeRange, h.scale i, hi]
  · intro i hi
    simp [writeRange, h.base i, hi]
  · intro i hi
    simp [writeRange, Nat.not_le_of_lt hi, h.frame "R" (by decide)]

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes

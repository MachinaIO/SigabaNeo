import SigabaNeoStd.Machines.ComponentMachine.Gaussian.Blocks

/-!
# Straight-line template programs with their stores, lengths and steps

`Step L c p s s'`: from a store `s` of words at most `L` long, the program `p` reaches the store
`s'`, never holds a word longer than `L`, and takes at most `c` steps with every sweep charged
`L`. Steps compose (`Step.seq`). The blocks are single primitives (`step_upd`), appending a unary
copy of a word (`appT`) and appending a unary product (`mulT`).
-/

namespace SigabaNeo.ComponentMachines.Gaussian

open Cslib SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.Sampler

variable {k : ℕ}

/-- `p` maps `s` to `s'` within words of length `L` and `c` steps charged `L`. -/
def Step (L c : ℕ) (p : Prog k) (s s' : Store k) : Prop :=
  maxLen s ≤ L → run p s = s' ∧ MaxLe L p s ∧ cnt L p s ≤ c ∧ maxLen s' ≤ L

theorem Step.seq {L c d : ℕ} {p q : Prog k} {s s' s'' : Store k} (h1 : Step L c p s s')
    (h2 : Step L d q s' s'') : Step L (c + d) (.seq p q) s s'' := fun hs => by
  obtain ⟨r1, m1, c1, l1⟩ := h1 hs
  obtain ⟨r2, m2, c2, l2⟩ := h2 l1
  refine ⟨by rw [run_seq, r1, r2], ⟨m1, by rw [r1]; exact m2⟩, ?_, l2⟩
  show cnt L p s + cnt L q (run p s) ≤ c + d
  rw [r1]; omega

/-- The uniform cost of a block. -/
def blk (L : ℕ) : ℕ := 30 * ((L + 1) * (L + 1))

theorem Step.mono {L c c' : ℕ} {p : Prog k} {s s' : Store k} (h : Step L c p s s')
    (hc : c ≤ c') : Step L c' p s s' := fun hs => by
  obtain ⟨r, m, c1, l⟩ := h hs
  exact ⟨r, m, c1.trans hc, l⟩

/-- One more block of cost `blk L` in front. -/
theorem Step.cons {L m : ℕ} {p q : Prog k} {s s' s'' : Store k} (h1 : Step L (blk L) p s s')
    (h2 : Step L (m * blk L) q s' s'') : Step L ((m + 1) * blk L) (.seq p q) s s'' :=
  (h1.seq h2).mono (by rw [Nat.add_mul, one_mul, Nat.add_comm])

theorem Step.last {L : ℕ} {p : Prog k} {s s' t : Store k} (h : Step L (blk L) p s s')
    (e : s' = t) : Step L (1 * blk L) p s t := by
  subst e; rwa [one_mul]

/-- A primitive whose effect is the update of one tape. -/
theorem step_upd {L : ℕ} (p : Prim k) (s : Store k) (i : Fin k) (v : List Bool)
    (hr : run (.prim p) s = Function.update s i v) (hv : v.length ≤ L) :
    Step L (blk L) (.prim p) s (Function.update s i v) := fun hs => by
  refine ⟨hr, hs, ?_, maxLen_update_le _ _ _ hs hv⟩
  have : p.pad ≤ 1 := by cases p <;> simp [Prim.pad]
  have hq : L + 1 ≤ (L + 1) * (L + 1) := Nat.le_mul_self _
  simp only [cnt, blk]; omega

/-! ### Appending a unary copy -/

/-- `D := D ++ 1^|src|`, through the blank counter `C`. -/
def appT (src C D : Fin k) : Prog k := .seq (.prim (.copy C src)) (fill C D true)

theorem step_appT {L : ℕ} {src C D : Fin k} (hCD : C ≠ D) (s : Store k) (v : List Bool)
    (hC : s C = []) (hv : s D ++ rp true (s src).length = v) (hl : v.length ≤ L) :
    Step L (blk L) (appT src C D) s (Function.update s D v) := fun hs => by
  have hsrc : (s src).length ≤ L := (length_le_maxLen s src).trans hs
  have hD : (s D).length + (s src).length ≤ L := by
    rw [← hv] at hl; simpa using hl
  have e1 : run (.prim (.copy C src)) s = Function.update s C (s src) := rfl
  have e2 : run (appT src C D) s = Function.update s D v := by
    rw [appT, run_seq, e1, run_fill' hCD, hv]
    funext x
    by_cases hx : x = C
    · subst hx; simp [Function.update_of_ne hCD, hC]
    · simp [hx]
  refine ⟨e2, ⟨hs, by rw [e1]; exact maxLe_fill hCD true s (s src) hs hsrc hD⟩, ?_,
    maxLen_update_le _ _ _ hs hl⟩
  show cnt L (.prim (.copy C src)) s + cnt L (fill C D true) (run (.prim (.copy C src)) s) ≤ _
  rw [e1, cnt_fill, Function.update_self]
  have hb := ite_nil_le (s src) (4 * L + 9)
  have h1 : (s src).length * (4 * L + 9) ≤ L * (4 * L + 9) := Nat.mul_le_mul_right _ hsrc
  simp only [cnt, Prim.pad, blk]
  nlinarith

/-! ### Appending a unary product -/

/-- `D := D ++ 1^(|a| |b|)`, through the blank counters `A` and `C`. -/
def mulT (a b A C D : Fin k) : Prog k := .seq (.prim (.copy A a)) (rep A b C D true)

theorem step_mulT {L : ℕ} {a b A C D : Fin k} (hAb : A ≠ b) (hAC : A ≠ C) (hAD : A ≠ D)
    (hbC : b ≠ C) (hbD : b ≠ D) (hCD : C ≠ D) (s : Store k) (v : List Bool) (hA : s A = [])
    (hC : s C = []) (hv : s D ++ rp true ((s a).length * (s b).length) = v) (hl : v.length ≤ L) :
    Step L (blk L) (mulT a b A C D) s (Function.update s D v) := fun hs => by
  have ha : (s a).length ≤ L := (length_le_maxLen s a).trans hs
  have hb : (s b).length ≤ L := (length_le_maxLen s b).trans hs
  have hD : (s D).length + (s a).length * (s b).length ≤ L := by
    rw [← hv] at hl; simpa using hl
  set s1 := Function.update s A (s a) with hs1
  have e1 : run (.prim (.copy A a)) s = s1 := rfl
  have hC1 : s1 C = [] := by simp [hs1, Function.update_of_ne hAC.symm, hC]
  have hA1 : s1 A = s a := by simp [hs1]
  have hb1 : s1 b = s b := by simp [hs1, Function.update_of_ne hAb.symm]
  have hD1 : s1 D = s D := by simp [hs1, Function.update_of_ne hAD.symm]
  have hm1 : maxLen s1 ≤ L := maxLen_update_le _ _ _ hs ha
  have e2 : run (mulT a b A C D) s = Function.update s D v := by
    rw [mulT, run_seq, e1, run_rep hAb hAC hAD hbC hbD hCD true s1 hC1, hA1, hb1, hD1, hv]
    funext x
    by_cases hx : x = A
    · subst hx; simp [Function.update_of_ne hAD, hA]
    · by_cases hx' : x = D
      · subst hx'; simp [hx]
      · simp [hx, hx', hs1]
  refine ⟨e2, ⟨hs, by
    rw [e1]
    exact maxLe_rep hAb hAC hAD hbC hbD hCD true s1 hC1 hm1 (by rw [hA1, hb1, hD1]; exact hD)⟩,
    ?_, maxLen_update_le _ _ _ hs hl⟩
  show cnt L (.prim (.copy A a)) s + cnt L (rep A b C D true) (run (.prim (.copy A a)) s) ≤ _
  rw [e1, cnt_rep hAb hAC hAD hbC hbD hCD true L s1 hC1, hA1, hb1]
  have hbb := ite_nil_le (s b) (4 * L + 9)
  have haa := ite_nil_le (s a) (2 * L + 4 + (2 * L + 3 + (1 + if s b = [] then 1 else
    (s b).length * (4 * L + 9))))
  generalize (if s b = [] then 1 else (s b).length * (4 * L + 9)) = I at hbb haa
  have h1 : (s a).length * (2 * L + 4 + (2 * L + 3 + (1 + I))) ≤
      (s a).length * (4 * L + 9) + (s a).length * (s b).length * (4 * L + 9) := by
    have := Nat.mul_le_mul_left (s a).length hbb
    nlinarith
  have h2 : (s a).length * (s b).length * (4 * L + 9) ≤ L * (4 * L + 9) :=
    Nat.mul_le_mul_right _ (by omega)
  have h3 : (s a).length * (4 * L + 9) ≤ L * (4 * L + 9) := Nat.mul_le_mul_right _ ha
  simp only [cnt, Prim.pad, blk]
  nlinarith

end SigabaNeo.ComponentMachines.Gaussian

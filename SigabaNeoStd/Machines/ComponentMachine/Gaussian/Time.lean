import SigabaNeoStd.Machines.ComponentMachine.Gaussian.Prog
import SigabaNeoStd.Lattices.Trapdoor.MP12.Tape

/-!
# The steps of the coefficient program of the Gaussian sampler machine

With every sweep charged `M`, the steps of `innerG` depend only on the unary templates of the
loops (`Tm`): they are `RG X M` (`cnt_innerG`), between `2 M` per coin (`RG_lo`) and
`100 (M + 1)` per coin (`RG_hi`).
-/

namespace SigabaNeo.ComponentMachines.Gaussian

open Cslib SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.Sampler SigabaNeo.Lattices.Trapdoor.MP12

/-! ### The templates -/

/-- The unary templates of the loops. -/
structure Tm (X : ℕ) (t : Store 40) : Prop where
  h6 : t 6 = rp true X
  h20 : t 20 = rp true (2 * X)
  h21 : t 21 = rp true (4 * X)
  h22 : t 22 = rp true (Dyadic.magnitudeBits X)
  h23 : t 23 = rp true (8 * X * X)

/-- No coin, and no write to a template. -/
def presTB (p : Prog 40) : Bool :=
  p.coinFreeB && p.preservesB 6 && p.preservesB 20 && p.preservesB 21 && p.preservesB 22 &&
    p.preservesB 23

theorem Tm.run {X : ℕ} {t : Store 40} {p : Prog 40} (hp : presTB p = true) (h : Tm X t) :
    Tm X (run p t) := by
  simp only [presTB, Bool.and_eq_true] at hp
  obtain ⟨⟨⟨⟨⟨hc, p6⟩, p20⟩, p21⟩, p22⟩, p23⟩ := hp
  exact ⟨by rw [run_eq_of_preserves p hc (preserves_of_preservesB p6)]; exact h.h6,
    by rw [run_eq_of_preserves p hc (preserves_of_preservesB p20)]; exact h.h20,
    by rw [run_eq_of_preserves p hc (preserves_of_preservesB p21)]; exact h.h21,
    by rw [run_eq_of_preserves p hc (preserves_of_preservesB p22)]; exact h.h22,
    by rw [run_eq_of_preserves p hc (preserves_of_preservesB p23)]; exact h.h23⟩

theorem Tm.tailAt {X : ℕ} {t : Store 40} (c : Fin 40)
    (hc : c ≠ 6 ∧ c ≠ 20 ∧ c ≠ 21 ∧ c ≠ 22 ∧ c ≠ 23) (h : Tm X t) : Tm X (tailAt c t) := by
  obtain ⟨c6, c20, c21, c22, c23⟩ := hc
  exact ⟨by rw [Tape.tailAt, Function.update_of_ne c6.symm]; exact h.h6,
    by rw [Tape.tailAt, Function.update_of_ne c20.symm]; exact h.h20,
    by rw [Tape.tailAt, Function.update_of_ne c21.symm]; exact h.h21,
    by rw [Tape.tailAt, Function.update_of_ne c22.symm]; exact h.h22,
    by rw [Tape.tailAt, Function.update_of_ne c23.symm]; exact h.h23⟩

/-- Close a goal `Tm X (run p (run q …))` from an assumption `Tm X t`. -/
macro "tm" : tactic =>
  `(tactic| repeat' first | assumption | exact rfl | apply Tm.run)

/-! ### Counting -/

theorem cnt_seq (M : ℕ) (p q : Prog 40) (s : Store 40) :
    cnt M (.seq p q) s = cnt M p s + cnt M q (run p s) := rfl

theorem cnt_prim (M : ℕ) (p : Prim 40) (s : Store 40) :
    cnt M (.prim p) s = 2 * (M + p.pad) + 3 := rfl

theorem cnt_ifBit (M : ℕ) (i : Fin 40) (p q : Prog 40) (s : Store 40) :
    cnt M (.ifBit i p q) s = 1 + if hd (s i) = true then cnt M p s else cnt M q s := rfl

theorem cnt_shiftL' {k : ℕ} (M : ℕ) (C O Y : Fin k) (s : Store k) :
    cnt M (shiftL C O Y) s = lc (s C).length (4 * M + 7) M := by
  rw [cnt_shiftL, lc]
  by_cases h : s C = []
  · simp [h]
  · rw [if_neg h, if_neg (by simpa using h)]; ring

/-- A loop over a counter copied from a template. -/
theorem cnt_copyLoop (M X : ℕ) (c tpl : Fin 40) (body : Prog 40)
    (hc : c ≠ 6 ∧ c ≠ 20 ∧ c ≠ 21 ∧ c ≠ 22 ∧ c ≠ 23) (hp : presTB body = true) {R n : ℕ}
    (hR : ∀ t, Tm X t → cnt M body t = R) (hn : ∀ t, Tm X t → (t tpl).length = n)
    (s : Store 40) (hs : Tm X s) :
    cnt M (.loop c body) (run (.prim (.copy c tpl)) s) = lc n R M := by
  have hs' : Tm X (run (.prim (.copy c tpl)) s) := by
    obtain ⟨c6, c20, c21, c22, c23⟩ := hc
    exact ⟨by rw [run_copy, Function.update_of_ne c6.symm]; exact hs.h6,
      by rw [run_copy, Function.update_of_ne c20.symm]; exact hs.h20,
      by rw [run_copy, Function.update_of_ne c21.symm]; exact hs.h21,
      by rw [run_copy, Function.update_of_ne c22.symm]; exact hs.h22,
      by rw [run_copy, Function.update_of_ne c23.symm]; exact hs.h23⟩
  rw [cnt_loop_inv M c body (Tm X) (fun t h => h.tailAt c hc) (fun t h => h.run hp) hR _ hs',
    run_copy, Function.update_self, hn s hs]

theorem cnt_shiftT (M X : ℕ) (O Y : Fin 40) (s : Store 40) (hs : Tm X s) :
    cnt M (shiftL 31 O Y) (run (.prim (.copy 31 20)) s) = lc (2 * X) (4 * M + 7) M := by
  rw [cnt_shiftL', run_copy, Function.update_self, hs.h20, List.length_replicate]

/-! ### The steps of the blocks -/

def cW (X M : ℕ) : ℕ := 6 * (2 * M + 3) + 1 + lc (2 * X) (4 * M + 7) M
def cTr (X M : ℕ) : ℕ := 3 * cW X M + 3 * (2 * M + 3) + 1
def cTe (X M : ℕ) : ℕ := 8 * (2 * M + 3) + 1 + lc (4 * X) (cTr X M) M
def cTests (X M : ℕ) : ℕ := 2 * (2 * M + 3) + lc X (cTe X M) M
def cRead (X M : ℕ) : ℕ :=
  7 * (2 * M + 3) + lc (2 * X) (4 * M + 7) M + lc (Dyadic.magnitudeBits X) (14 * M + 23) M
def cSel (M : ℕ) : ℕ := 13 * (2 * M + 3) + 4
def cAtt (X M : ℕ) : ℕ := cRead X M + cTests X M + cSel M
/-- The steps of `innerG`. -/
def RG (X M : ℕ) : ℕ := 4 * (2 * M + 3) + lc (8 * X * X) (cAtt X M) M

variable {X : ℕ} {t : Store 40}

theorem cnt_cmpW (M : ℕ) (b : Fin 40) (h : Tm X t) : cnt M (cmpW b) t = cW X M := by
  simp only [cmpW, andF, cnt_seq, cnt_prim, cnt_ifBit, Prim.pad, ite_self, run_seq]
  rw [cnt_shiftT M X _ _ _ (by tm)]
  simp only [cW]; ring

theorem cnt_tripleBody (M : ℕ) (h : Tm X t) : cnt M tripleBody t = cTr X M := by
  simp only [tripleBody, xorF, cnt_seq, cnt_prim, cnt_ifBit, Prim.pad, ite_self, run_seq]
  rw [cnt_cmpW M 32 h, cnt_cmpW M 32 (t := run (cmpW 32) t) (by tm),
    cnt_cmpW M 33 (t := run (cmpW 32) (run (cmpW 32) t)) (by tm)]
  simp only [cTr]; ring

theorem cnt_testBody (M : ℕ) (h : Tm X t) : cnt M testBody t = cTe X M := by
  simp only [testBody, andF, cnt_seq, cnt_prim, cnt_ifBit, Prim.pad, ite_self, run_seq]
  rw [cnt_copyLoop M X 30 21 tripleBody (by decide) rfl (fun _ h => cnt_tripleBody M h)
    (n := 4 * X) (fun _ h => by rw [h.h21, List.length_replicate]) _ (by tm)]
  simp only [cTe]; ring

theorem cnt_readA (M : ℕ) (h : Tm X t) : cnt M readA t = cRead X M := by
  simp only [readA, cnt_seq, cnt_prim, Prim.pad, run_seq]
  rw [cnt_shiftT M X _ _ _ (by tm),
    cnt_copyLoop M X 31 22 (hornerStepG 13 11 8 14) (by decide) rfl
      (fun _ _ => cnt_hornerStepG M _ _ _ _ _) (n := Dyadic.magnitudeBits X)
      (fun _ h => by rw [h.h22, List.length_replicate]) _ (by tm)]
  simp only [cRead]; ring

theorem cnt_testsA (M : ℕ) (h : Tm X t) : cnt M testsA t = cTests X M := by
  simp only [testsA, cnt_seq, cnt_prim, Prim.pad, run_seq]
  rw [cnt_copyLoop M X 29 6 testBody (by decide) rfl (fun _ h => cnt_testBody M h)
    (n := X) (fun _ h => by rw [h.h6, List.length_replicate]) _ (by tm)]
  simp only [cTests]; ring

theorem cnt_selectA (M : ℕ) (s : Store 40) : cnt M selectA s = cSel M := by
  simp only [selectA, negA, commitA, selF, andNotF, orF, cnt_seq, cnt_prim, cnt_ifBit, Prim.pad,
    ite_self, cSel]
  ring

theorem cnt_attemptBody (M : ℕ) (h : Tm X t) : cnt M attemptBody t = cAtt X M := by
  simp only [attemptBody, cnt_seq, run_seq]
  rw [cnt_readA M h, cnt_testsA M (t := run readA t) (by tm), cnt_selectA, cAtt]
  ring

/-- **The steps of the coefficient program** are determined by the templates. -/
theorem cnt_innerG (M : ℕ) (h : Tm X t) : cnt M innerG t = RG X M := by
  simp only [innerG, setZero, cnt_seq, cnt_prim, Prim.pad, run_seq]
  rw [cnt_copyLoop M X 28 23 attemptBody (by decide) rfl (fun _ h => cnt_attemptBody M h)
    (n := 8 * X * X) (fun _ h => by rw [h.h23, List.length_replicate]) _ (by tm)]
  simp only [RG]; ring

/-! ### Bounds -/

/-- **At least one sweep per coin.** -/
theorem RG_lo (X M : ℕ) : Dyadic.tapeBits X * (2 * M) ≤ RG X M := by
  have hW : 2 * X * (2 * M) ≤ cW X M :=
    le_trans (Nat.mul_le_mul_left _ (by omega))
      (le_trans (le_lc (2 * X) (4 * M + 7) M) (by unfold cW; omega))
  have hTr : Dyadic.tripleBits (2 * X) * (2 * M) ≤ cTr X M := by
    have e : Dyadic.tripleBits (2 * X) * (2 * M) = 3 * (2 * X * (2 * M)) := by
      simp only [Dyadic.tripleBits]; ring
    rw [e]; unfold cTr; omega
  have hTe : Dyadic.testBits X * (2 * M) ≤ cTe X M := by
    have h1 := Nat.mul_le_mul_left (4 * X) hTr
    have h2 := le_lc (4 * X) (cTr X M) M
    have h3 : 4 * X * cTr X M ≤ 4 * X * (2 * M + 4 + cTr X M) :=
      Nat.mul_le_mul_left _ (by omega)
    have e : Dyadic.testBits X * (2 * M) = 4 * X * (Dyadic.tripleBits (2 * X) * (2 * M)) := by
      simp only [Dyadic.testBits]; ring
    rw [e]; unfold cTe; omega
  have hTests : X * Dyadic.testBits X * (2 * M) ≤ cTests X M := by
    have h1 := Nat.mul_le_mul_left X hTe
    have h2 := le_lc X (cTe X M) M
    have h3 : X * cTe X M ≤ X * (2 * M + 4 + cTe X M) := Nat.mul_le_mul_left _ (by omega)
    have e : X * Dyadic.testBits X * (2 * M) = X * (Dyadic.testBits X * (2 * M)) := by ring
    rw [e]; unfold cTests; omega
  have hRead : (1 + Dyadic.magnitudeBits X) * (2 * M) ≤ cRead X M := by
    have h2 := le_lc (Dyadic.magnitudeBits X) (14 * M + 23) M
    have h3 : Dyadic.magnitudeBits X * (2 * M) ≤
        Dyadic.magnitudeBits X * (2 * M + 4 + (14 * M + 23)) := Nat.mul_le_mul_left _ (by omega)
    have e : (1 + Dyadic.magnitudeBits X) * (2 * M) =
        2 * M + Dyadic.magnitudeBits X * (2 * M) := by ring
    rw [e]; unfold cRead; omega
  have hAtt : Dyadic.attemptBits X * (2 * M) ≤ cAtt X M := by
    have e : Dyadic.attemptBits X * (2 * M) =
        (1 + Dyadic.magnitudeBits X) * (2 * M) + X * Dyadic.testBits X * (2 * M) := by
      simp only [Dyadic.attemptBits]; ring
    rw [e]; unfold cAtt; omega
  have h1 := Nat.mul_le_mul_left (8 * X * X) hAtt
  have h2 := le_lc (8 * X * X) (cAtt X M) M
  have h3 : 8 * X * X * cAtt X M ≤ 8 * X * X * (2 * M + 4 + cAtt X M) :=
    Nat.mul_le_mul_left _ (by omega)
  have e : Dyadic.tapeBits X * (2 * M) = 8 * X * X * (Dyadic.attemptBits X * (2 * M)) := by
    simp only [Dyadic.tapeBits]; ring
  rw [e]; unfold RG; omega

/-- **At most a constant number of sweeps per coin.** -/
theorem RG_hi (X M : ℕ) : RG X M ≤ 100 * (Dyadic.tapeBits X + 1) * (M + 1) := by
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · simp only [RG, lc, Dyadic.tapeBits]
    simp
    omega
  have h01 : M + 1 ≤ X * (M + 1) := Nat.le_mul_of_pos_left _ hX
  have h12 : X * (M + 1) ≤ X * X * (M + 1) := by
    have := Nat.mul_le_mul_left X h01
    rwa [← Nat.mul_assoc] at this
  have h23 : X * X * (M + 1) ≤ X * X * X * (M + 1) := by
    have := Nat.mul_le_mul_left X h12
    have e1 : X * (X * (M + 1)) = X * X * (M + 1) := by ring
    have e2 : X * (X * X * (M + 1)) = X * X * X * (M + 1) := by ring
    omega
  have hS : lc (2 * X) (4 * M + 7) M ≤ 22 * (X * (M + 1)) + 2 := by
    have h := lc_le (2 * X) (4 * M + 7) M
    have k : 2 * X * (2 * M + 4 + (4 * M + 7)) ≤ 2 * X * (11 * (M + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    have e : 2 * X * (11 * (M + 1)) = 22 * (X * (M + 1)) := by ring
    omega
  have hW : cW X M ≤ 44 * (X * (M + 1)) := by unfold cW; omega
  have hTr : cTr X M ≤ 142 * (X * (M + 1)) := by unfold cTr; omega
  have hTe : cTe X M ≤ 611 * (X * X * (M + 1)) := by
    have h := lc_le (4 * X) (cTr X M) M
    have k : 4 * X * (2 * M + 4 + cTr X M) ≤ 4 * X * (4 * (M + 1) + 142 * (X * (M + 1))) :=
      Nat.mul_le_mul_left _ (by omega)
    have e : 4 * X * (4 * (M + 1) + 142 * (X * (M + 1))) =
        16 * (X * (M + 1)) + 568 * (X * X * (M + 1)) := by ring
    unfold cTe; omega
  have hTests : cTests X M ≤ 623 * (X * X * X * (M + 1)) := by
    have h := lc_le X (cTe X M) M
    have k : X * (2 * M + 4 + cTe X M) ≤ X * (4 * (M + 1) + 611 * (X * X * (M + 1))) :=
      Nat.mul_le_mul_left _ (by omega)
    have e : X * (4 * (M + 1) + 611 * (X * X * (M + 1))) =
        4 * (X * (M + 1)) + 611 * (X * X * X * (M + 1)) := by ring
    unfold cTests; omega
  have hRead : cRead X M ≤ 25 * (M + 1) + 22 * (X * (M + 1)) +
      27 * (Dyadic.magnitudeBits X * (M + 1)) := by
    have h := lc_le (Dyadic.magnitudeBits X) (14 * M + 23) M
    have k : Dyadic.magnitudeBits X * (2 * M + 4 + (14 * M + 23)) ≤
        Dyadic.magnitudeBits X * (27 * (M + 1)) := Nat.mul_le_mul_left _ (by omega)
    have e : Dyadic.magnitudeBits X * (27 * (M + 1)) =
        27 * (Dyadic.magnitudeBits X * (M + 1)) := by ring
    unfold cRead; omega
  have hSel : cSel M ≤ 43 * (M + 1) := by unfold cSel; omega
  have eab : Dyadic.attemptBits X * (M + 1) = (M + 1) + Dyadic.magnitudeBits X * (M + 1) +
      24 * (X * X * X * (M + 1)) := by
    simp only [Dyadic.attemptBits, Dyadic.testBits, Dyadic.tripleBits]; ring
  have hAtt : cAtt X M ≤ 68 * (Dyadic.attemptBits X * (M + 1)) := by
    unfold cAtt; omega
  have hab : M + 1 ≤ Dyadic.attemptBits X * (M + 1) :=
    Nat.le_mul_of_pos_left _ (by simp [Dyadic.attemptBits])
  have h := lc_le (8 * X * X) (cAtt X M) M
  have k : 8 * X * X * (2 * M + 4 + cAtt X M) ≤
      8 * X * X * (72 * (Dyadic.attemptBits X * (M + 1))) := Nat.mul_le_mul_left _ (by omega)
  have e : 8 * X * X * (72 * (Dyadic.attemptBits X * (M + 1))) =
      72 * (Dyadic.tapeBits X * (M + 1)) := by
    simp only [Dyadic.tapeBits]; ring
  have e2 : 100 * (Dyadic.tapeBits X + 1) * (M + 1) =
      100 * (Dyadic.tapeBits X * (M + 1)) + 100 * (M + 1) := by ring
  rw [e2]; unfold RG; omega

end SigabaNeo.ComponentMachines.Gaussian

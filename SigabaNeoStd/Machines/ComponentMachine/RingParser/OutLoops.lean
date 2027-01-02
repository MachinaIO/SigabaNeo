import SigabaNeoStd.Machines.ComponentMachine.Time
import SigabaNeoStd.Machines.ComponentMachine.Words.Cond
import SigabaNeoStd.Machines.ComponentMachine.RingParser.Spec

/-!
# Loops over families of stores, and bit loops

Generic tools for the output phase of the `ParseInst` machine (`RingParser.Out`):

* `cloop C U body`: `C := U`, then loop over `C`.
* `run_loop_fam`, `run_cloop_fam`: a loop whose body maps the store `S t m` of a family to
  `S t (m + c)` runs through the family. The family is indexed by a *base store* `t`, so that
  counters of enclosing loops (updates of `t`) pass through.
* `maxLe_loop_fam`, `maxLe_cloop_fam`: the corresponding `MaxLe` facts.
* `Bnd M p s e₁ e₂`: two-sided bounds `2 M e₁ ≤ cnt M p s ≤ (2 M + 5) e₂` on the charged time,
  with rules for primitives, sequences, branches and loops (`Bnd.loop`, under an invariant that
  the loop body keeps, e.g. fixed unary tapes, `Fix`).
* Bit loops: `mvB` (move the first bit of `Y` to the end of `O`), `rvB` (push the first bit of
  `X` in front of `T`), `shB` (shift the first bit of `T` into the register `Z`), `rotB` (rotate
  `Y` by one bit), `cpB` (append the first bit of `Y` to `O` and rotate `Y`), with their loops
  over a copy of a unary word.
-/

namespace SigabaNeo.ComponentMachines.RingParser

open SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines

variable {k : ℕ}

/-- Prove an equality of stores built by `Function.update`, tape by tape. -/
macro "upd" : tactic => `(tactic| (funext x; simp only [Function.update_apply]; split_ifs <;> simp_all))

/-! ### Lengths -/

/-- Every word of the store is at most `M` long. -/
def LenLe (M : ℕ) (s : Store k) : Prop := ∀ i, (s i).length ≤ M

theorem LenLe.maxLen {M : ℕ} {s : Store k} (h : LenLe M s) : maxLen s ≤ M :=
  (maxLen_le_iff s M).2 h

theorem LenLe.update {M : ℕ} {s : Store k} (h : LenLe M s) (i : Fin k) {w : List Bool}
    (hw : w.length ≤ M) : LenLe M (Function.update s i w) := by
  intro t
  by_cases hti : t = i
  · subst hti; simpa using hw
  · rw [Function.update_of_ne hti]; exact h t

/-! ### Loops over families -/

/-- `C := U`, then loop over `C`. -/
def cloop (C U : Fin k) (body : Prog k) : Prog k := .seq (.prim (.copy C U)) (.loop C body)

section Fam

variable (C : Fin k) (body : Prog k) (S : Store k → ℕ → Store k) (P : Store k → Prop) (c B : ℕ)

theorem fam_counter (hS : ∀ t m w, Function.update (S t m) C w = S (Function.update t C w) m)
    (t : Store k) (m : ℕ) : S t m C = t C := by
  have h := congrFun (hS t m (t C)) C
  rw [Function.update_self, Function.update_eq_self] at h
  exact h.symm

theorem iter_loop_fam (hS : ∀ t m w, Function.update (S t m) C w = S (Function.update t C w) m)
    (hP : ∀ t w, P t → P (Function.update t C w))
    (hb : ∀ t m, P t → m + c ≤ B → run body (S t m) = S t (m + c))
    (t : Store k) (m : ℕ) (ht : P t) :
    ∀ j ≤ (t C).length, m + j * c ≤ B →
      (roundStep C body)^[j] (S t m) = S (Function.update t C ((t C).drop j)) (m + j * c) := by
  intro j
  induction j with
  | zero =>
    intro _ _
    simp only [Function.iterate_zero, id_eq, List.drop_zero, zero_mul, add_zero]
    rw [Function.update_eq_self]
  | succ j ih =>
    intro hj hB
    rw [Function.iterate_succ_apply', ih (by omega) (by nlinarith), roundStep, Tape.tailAt,
      fam_counter C S hS, Function.update_self, hS, Function.update_idem, List.tail_drop,
      hb _ _ (hP _ _ ht) (by nlinarith)]
    congr 1
    ring

/-- **A loop through a family.** -/
theorem run_loop_fam (hS : ∀ t m w, Function.update (S t m) C w = S (Function.update t C w) m)
    (hP : ∀ t w, P t → P (Function.update t C w))
    (hb : ∀ t m, P t → m + c ≤ B → run body (S t m) = S t (m + c))
    (t : Store k) (m : ℕ) (ht : P t) (hB : m + (t C).length * c ≤ B) :
    run (.loop C body) (S t m) = S (Function.update t C []) (m + (t C).length * c) := by
  rw [run_loop_roundStep, fam_counter C S hS, iter_loop_fam C body S P c B hS hP hb t m ht _
    le_rfl hB, List.drop_length]

/-- **A loop over a copy of `U` through a family.** -/
theorem run_cloop_fam (U : Fin k)
    (hS : ∀ t m w, Function.update (S t m) C w = S (Function.update t C w) m)
    (hP : ∀ t w, P t → P (Function.update t C w))
    (hb : ∀ t m, P t → m + c ≤ B → run body (S t m) = S t (m + c))
    (t : Store k) (m : ℕ) (ht : P t) (hB : m + (S t m U).length * c ≤ B) :
    run (cloop C U body) (S t m) = S (Function.update t C []) (m + (S t m U).length * c) := by
  rw [cloop, run_seq, run_copy, hS]
  have := run_loop_fam C body S P c B hS hP hb (Function.update t C (S t m U)) m (hP _ _ ht)
    (by simpa using hB)
  rw [this, Function.update_idem]
  simp

theorem maxLe_loop_fam {M : ℕ}
    (hS : ∀ t m w, Function.update (S t m) C w = S (Function.update t C w) m)
    (hP : ∀ t w, P t → P (Function.update t C w))
    (hb : ∀ t m, P t → m + c ≤ B → run body (S t m) = S t (m + c))
    (t : Store k) (m : ℕ) (ht : P t) (hB : m + (t C).length * c ≤ B)
    (hR : ∀ (w : List Bool) (j : ℕ), j < (t C).length → w.length ≤ (t C).length →
      maxLen (S (Function.update t C w) (m + j * c)) ≤ M ∧
        MaxLe M body (S (Function.update t C w) (m + j * c))) :
    MaxLe M (.loop C body) (S t m) := by
  intro j hj
  rw [fam_counter C S hS] at hj
  rw [iter_loop_fam C body S P c B hS hP hb t m ht j hj.le (by nlinarith)]
  refine ⟨(hR _ _ hj (by simp)).1, ?_⟩
  rw [Tape.tailAt, fam_counter C S hS, Function.update_self, hS, Function.update_idem]
  exact (hR _ _ hj (by simp)).2

theorem maxLe_cloop_fam {M : ℕ} (U : Fin k)
    (hS : ∀ t m w, Function.update (S t m) C w = S (Function.update t C w) m)
    (hP : ∀ t w, P t → P (Function.update t C w))
    (hb : ∀ t m, P t → m + c ≤ B → run body (S t m) = S t (m + c))
    (t : Store k) (m : ℕ) (ht : P t) (hB : m + (S t m U).length * c ≤ B)
    (h0 : maxLen (S t m) ≤ M)
    (hR : ∀ (w : List Bool) (j : ℕ), j < (S t m U).length → w.length ≤ (S t m U).length →
      maxLen (S (Function.update t C w) (m + j * c)) ≤ M ∧
        MaxLe M body (S (Function.update t C w) (m + j * c))) :
    MaxLe M (cloop C U body) (S t m) := by
  refine ⟨h0, ?_⟩
  show MaxLe M (.loop C body) (Function.update (S t m) C (S t m U))
  rw [hS]
  refine maxLe_loop_fam C body S P c B hS hP hb _ m (hP _ _ ht) (by simpa using hB) ?_
  intro w j hj hw
  rw [Function.update_idem]
  exact hR w j (by simpa using hj) (by simpa using hw)

end Fam

/-! ### Two-sided bounds on the charged time -/

/-- `2 M e₁ ≤ cnt M p s ≤ (2 M + 5) e₂`. -/
def Bnd (M : ℕ) (p : Prog k) (s : Store k) (e₁ e₂ : ℕ) : Prop :=
  2 * M * e₁ ≤ cnt M p s ∧ cnt M p s ≤ (2 * M + 5) * e₂

theorem Bnd.prim (M : ℕ) (p : Prim k) (s : Store k) : Bnd M (.prim p) s 1 1 := by
  have : p.pad ≤ 1 := by cases p <;> simp [Prim.pad]
  simp only [Bnd, cnt]; constructor <;> omega

theorem Bnd.seq {M : ℕ} {p q : Prog k} {s : Store k} {a₁ a₂ b₁ b₂ : ℕ} (hp : Bnd M p s a₁ a₂)
    (hq : Bnd M q (run p s) b₁ b₂) : Bnd M (.seq p q) s (a₁ + b₁) (a₂ + b₂) := by
  simp only [Bnd, cnt] at *
  constructor <;> nlinarith

theorem Bnd.mono {M : ℕ} {p : Prog k} {s : Store k} {a₁ a₂ b₁ b₂ : ℕ} (h : Bnd M p s a₁ a₂)
    (h₁ : b₁ ≤ a₁) (h₂ : a₂ ≤ b₂) : Bnd M p s b₁ b₂ :=
  ⟨le_trans (Nat.mul_le_mul_left _ h₁) h.1, le_trans h.2 (Nat.mul_le_mul_left _ h₂)⟩

theorem Bnd.congr {M : ℕ} {p : Prog k} {s : Store k} {a₁ a₂ b₁ b₂ : ℕ} (h : Bnd M p s a₁ a₂)
    (h₁ : b₁ = a₁) (h₂ : a₂ = b₂) : Bnd M p s b₁ b₂ := h₁ ▸ h₂ ▸ h

theorem Bnd.ifBit {M : ℕ} {i : Fin k} {p q : Prog k} {s : Store k} {e₁ e₂ : ℕ}
    (hp : Bnd M p s e₁ e₂) (hq : Bnd M q s e₁ e₂) : Bnd M (.ifBit i p q) s e₁ (e₂ + 1) := by
  simp only [Bnd, cnt] at *
  split_ifs <;> constructor <;> nlinarith

theorem iter_inv (i : Fin k) (body : Prog k) (Q : Store k → Prop)
    (hQt : ∀ t, Q t → Q (tailAt i t)) (hQb : ∀ t, Q t → Q (run body t)) (s : Store k)
    (hs : Q s) : ∀ j, Q ((roundStep i body)^[j] s) := by
  intro j
  induction j with
  | zero => exact hs
  | succ j ih => rw [Function.iterate_succ_apply']; exact hQb _ (hQt _ ih)

theorem Bnd.loop {M : ℕ} (i : Fin k) (body : Prog k) (Q : Store k → Prop) {b₁ b₂ : ℕ}
    (hQt : ∀ t, Q t → Q (tailAt i t)) (hQb : ∀ t, Q t → Q (run body t))
    (hb : ∀ t, Q t → Bnd M body t b₁ b₂) (s : Store k) (hs : Q s) :
    Bnd M (.loop i body) s ((s i).length * (1 + b₁)) (2 + (s i).length * (1 + b₂)) := by
  have hj : ∀ j, Bnd M body (tailAt i ((roundStep i body)^[j] s)) b₁ b₂ :=
    fun j => hb _ (hQt _ (iter_inv i body Q hQt hQb s hs j))
  simp only [Bnd, cnt]
  split_ifs with h0
  · simp [h0]
  · constructor
    · calc 2 * M * ((s i).length * (1 + b₁))
          = ∑ _j ∈ Finset.range (s i).length, (2 * M + 2 * M * b₁) := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
        _ ≤ ∑ j ∈ Finset.range (s i).length,
            (2 * M + 3 + cnt M body (tailAt i ((roundStep i body)^[j] s)) + 1) :=
            Finset.sum_le_sum fun j _ => by have := (hj j).1; omega
        _ ≤ _ := Nat.le_add_left _ _
    · have hs' : ∑ j ∈ Finset.range (s i).length,
          (2 * M + 3 + cnt M body (tailAt i ((roundStep i body)^[j] s)) + 1) ≤
          ∑ _j ∈ Finset.range (s i).length, (2 * M + 4 + (2 * M + 5) * b₂) :=
        Finset.sum_le_sum fun j _ => by have := (hj j).2; omega
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hs'
      nlinarith

theorem Bnd.cloop {M : ℕ} (C U : Fin k) (body : Prog k) (Q : Store k → Prop) {b₁ b₂ : ℕ}
    (hQt : ∀ t, Q t → Q (tailAt C t)) (hQb : ∀ t, Q t → Q (run body t))
    (hb : ∀ t, Q t → Bnd M body t b₁ b₂) (s : Store k) (hs : Q (Function.update s C (s U))) :
    Bnd M (cloop C U body) s (1 + (s U).length * (1 + b₁)) (1 + (2 + (s U).length * (1 + b₂))) :=
  (Bnd.prim M _ s).seq (by
    have := Bnd.loop C body Q hQt hQb hb _ hs
    simpa [run_copy] using this)

/-- The tapes `S` hold the words of `c`. -/
def Fix (S : List (Fin k)) (c : Store k) (t : Store k) : Prop := ∀ u ∈ S, t u = c u

theorem Fix.update {S : List (Fin k)} {c t : Store k} (h : Fix S c t) {i : Fin k} (hi : i ∉ S)
    (w : List Bool) : Fix S c (Function.update t i w) := fun u hu => by
  have : u ≠ i := fun e => hi (e ▸ hu)
  rw [Function.update_of_ne this]; exact h u hu

theorem Fix.tailAt {S : List (Fin k)} {c t : Store k} (h : Fix S c t) {i : Fin k} (hi : i ∉ S) :
    Fix S c (tailAt i t) := h.update hi _

theorem Fix.run {S : List (Fin k)} {c t : Store k} (h : Fix S c t) {p : Prog k}
    (hc : p.CoinFree) (hp : ∀ u ∈ S, p.Preserves u) : Fix S c (Prog.run p t) := fun u hu => by
  rw [run_eq_of_preserves p hc (hp u hu)]; exact h u hu

/-! ### Bit bodies -/

/-- Move the first bit of `Y` to the end of `O`. -/
def mvB (O Y : Fin k) : Prog k := .seq (.prim (.snocHead O Y)) (.prim (.tail Y))
/-- Push the first bit of `X` in front of `T`. -/
def rvB (T X : Fin k) : Prog k := .seq (.prim (.consHead T X)) (.prim (.tail X))
/-- Shift the first bit of `T` into the register `Z` (dropping its first bit); drop it from `T`. -/
def shB (Z T : Fin k) : Prog k :=
  .seq (.prim (.snocHead Z T)) (.seq (.prim (.tail Z)) (.prim (.tail T)))
/-- Rotate `Y` by one bit. -/
def rotB (Y : Fin k) : Prog k := .seq (.prim (.snocHead Y Y)) (.prim (.tail Y))
/-- Append the first bit of `Y` to `O`, then rotate `Y` by one bit. -/
def cpB (O Y : Fin k) : Prog k := .seq (.prim (.snocHead O Y)) (rotB Y)

theorem bnd_mvB (M : ℕ) (O Y : Fin k) (s : Store k) : Bnd M (mvB O Y) s 2 2 :=
  (Bnd.prim M _ _).seq (Bnd.prim M _ _)
theorem bnd_rvB (M : ℕ) (T X : Fin k) (s : Store k) : Bnd M (rvB T X) s 2 2 :=
  (Bnd.prim M _ _).seq (Bnd.prim M _ _)
theorem bnd_shB (M : ℕ) (Z T : Fin k) (s : Store k) : Bnd M (shB Z T) s 3 3 :=
  (Bnd.prim M _ _).seq ((Bnd.prim M _ _).seq (Bnd.prim M _ _))
theorem bnd_rotB (M : ℕ) (Y : Fin k) (s : Store k) : Bnd M (rotB Y) s 2 2 :=
  (Bnd.prim M _ _).seq (Bnd.prim M _ _)
theorem bnd_cpB (M : ℕ) (O Y : Fin k) (s : Store k) : Bnd M (cpB O Y) s 3 3 :=
  (Bnd.prim M _ _).seq (bnd_rotB M Y _)

/-- A loop over a copy of `U` whose body is a straight-line program with bounds `(b, b)`. -/
theorem bnd_cloop_const {M : ℕ} (C U : Fin k) (body : Prog k) {b : ℕ}
    (hb : ∀ t, Bnd M body t b b) (s : Store k) :
    Bnd M (cloop C U body) s (1 + (s U).length * (1 + b)) (3 + (s U).length * (1 + b)) :=
  (Bnd.cloop C U body (fun _ => True) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun t _ => hb t) s trivial).congr rfl (by ring)

/-! ### Bit loops -/

section BitLoops

variable {C U O Y : Fin k}

theorem take_succ_eq {l : List Bool} {j : ℕ} (hj : j < l.length) :
    l.take (j + 1) = l.take j ++ [l[j]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj]; rfl

/-- The store after moving `j` bits of `Y` to `O`. -/
def mvS (O Y : Fin k) (t : Store k) (j : ℕ) : Store k :=
  Function.update (Function.update t O (t O ++ (t Y).take j)) Y ((t Y).drop j)

theorem mvS_zero (O Y : Fin k) (t : Store k) : mvS O Y t 0 = t := by
  simp [mvS, Function.update_eq_self]

theorem mvS_comm (hCO : C ≠ O) (hCY : C ≠ Y) (t : Store k) (j : ℕ) (w : List Bool) :
    Function.update (mvS O Y t j) C w = mvS O Y (Function.update t C w) j := by
  simp only [mvS, Function.update_of_ne hCO.symm, Function.update_of_ne hCY.symm]
  upd

theorem run_mvB_step (hOY : O ≠ Y) (t : Store k) (j : ℕ) (hj : j + 1 ≤ (t Y).length) :
    run (mvB O Y) (mvS O Y t j) = mvS O Y t (j + 1) := by
  have hd : (t Y).drop j = (t Y)[j] :: (t Y).drop (j + 1) := List.drop_eq_getElem_cons (by omega)
  simp only [mvB, run_seq, run_prim, Prim.apply, mvS, Function.update_self,
    Function.update_of_ne hOY, Function.update_of_ne hOY.symm, hd, List.take_one,
    List.head?_cons, Option.toList_some, List.tail_cons,
    take_succ_eq (show j < (t Y).length by omega), List.append_assoc]
  upd

/-- **Move `n = |U|` bits** of `Y` to the end of `O`. -/
theorem run_mvLoop (hCO : C ≠ O) (hCY : C ≠ Y) (hOY : O ≠ Y) (t : Store k)
    (hn : (t U).length ≤ (t Y).length) :
    run (cloop C U (mvB O Y)) t = mvS O Y (Function.update t C []) (t U).length := by
  have := run_cloop_fam C (mvB O Y) (mvS O Y) (fun t' => (t Y).length ≤ (t' Y).length) 1
    (t Y).length U (fun t m w => mvS_comm hCO hCY t m w)
    (fun t' w h => by rwa [Function.update_of_ne hCY.symm]) (fun t' m h hm =>
      run_mvB_step hOY t' m (by omega)) t 0 le_rfl
  simp only [mvS_zero, zero_add, mul_one] at this
  exact this hn

/-- The store after pushing `j` bits of `X` in front of `T`. -/
def rvS (T X : Fin k) (t : Store k) (j : ℕ) : Store k :=
  Function.update (Function.update t T (((t X).take j).reverse ++ t T)) X ((t X).drop j)

theorem rvS_zero (T X : Fin k) (t : Store k) : rvS T X t 0 = t := by
  simp [rvS, Function.update_eq_self]

theorem rvS_comm {C T X : Fin k} (hCT : C ≠ T) (hCX : C ≠ X) (t : Store k) (j : ℕ)
    (w : List Bool) : Function.update (rvS T X t j) C w = rvS T X (Function.update t C w) j := by
  simp only [rvS, Function.update_of_ne hCT.symm, Function.update_of_ne hCX.symm]
  upd

theorem run_rvB_step {T X : Fin k} (hTX : T ≠ X) (t : Store k) (j : ℕ)
    (hj : j + 1 ≤ (t X).length) : run (rvB T X) (rvS T X t j) = rvS T X t (j + 1) := by
  have hd : (t X).drop j = (t X)[j] :: (t X).drop (j + 1) := List.drop_eq_getElem_cons (by omega)
  simp only [rvB, run_seq, run_prim, Prim.apply, rvS, Function.update_self,
    Function.update_of_ne hTX, Function.update_of_ne hTX.symm, hd, List.take_one,
    List.head?_cons, Option.toList_some, List.tail_cons,
    take_succ_eq (show j < (t X).length by omega), List.reverse_append, List.append_assoc]
  upd

/-- **Push `n = |U|` bits** of `X` in front of `T` (reversing them). -/
theorem run_rvLoop {C U T X : Fin k} (hCT : C ≠ T) (hCX : C ≠ X) (hTX : T ≠ X) (t : Store k)
    (hn : (t U).length ≤ (t X).length) :
    run (cloop C U (rvB T X)) t = rvS T X (Function.update t C []) (t U).length := by
  have := run_cloop_fam C (rvB T X) (rvS T X) (fun t' => (t X).length ≤ (t' X).length) 1
    (t X).length U (fun t m w => rvS_comm hCT hCX t m w)
    (fun t' w h => by rwa [Function.update_of_ne hCX.symm]) (fun t' m h hm =>
      run_rvB_step hTX t' m (by omega)) t 0 le_rfl
  simp only [rvS_zero, zero_add, mul_one] at this
  exact this hn

/-- The store after shifting `j` bits of `T` into the register `Z`. -/
def shS (Z T : Fin k) (t : Store k) (j : ℕ) : Store k :=
  Function.update (Function.update t Z ((t Z ++ (t T).take j).drop j)) T ((t T).drop j)

theorem shS_zero (Z T : Fin k) (t : Store k) : shS Z T t 0 = t := by
  simp [shS, Function.update_eq_self]

theorem shS_comm {C Z T : Fin k} (hCZ : C ≠ Z) (hCT : C ≠ T) (t : Store k) (j : ℕ)
    (w : List Bool) : Function.update (shS Z T t j) C w = shS Z T (Function.update t C w) j := by
  simp only [shS, Function.update_of_ne hCZ.symm, Function.update_of_ne hCT.symm]
  upd

theorem shift_step (z l : List Bool) (j : ℕ) (hj : j < l.length) :
    ((z ++ l.take j).drop j ++ [l[j]]).tail = (z ++ l.take (j + 1)).drop (j + 1) := by
  rw [take_succ_eq hj, ← List.append_assoc, ← List.drop_append_of_le_length (by simp; omega),
    List.tail_drop]

theorem run_shB_step {Z T : Fin k} (hZT : Z ≠ T) (t : Store k) (j : ℕ)
    (hj : j + 1 ≤ (t T).length) : run (shB Z T) (shS Z T t j) = shS Z T t (j + 1) := by
  have hd : (t T).drop j = (t T)[j] :: (t T).drop (j + 1) := List.drop_eq_getElem_cons (by omega)
  simp only [shB, run_seq, run_prim, Prim.apply, shS, Function.update_self,
    Function.update_of_ne hZT, Function.update_of_ne hZT.symm, hd, List.take_one,
    List.head?_cons, Option.toList_some, List.tail_cons, Function.update_idem]
  rw [shift_step _ _ _ (by omega)]
  upd

/-- **Shift `n = |U|` bits** of `T` into the register `Z`. -/
theorem run_shLoop {C U Z T : Fin k} (hCZ : C ≠ Z) (hCT : C ≠ T) (hZT : Z ≠ T) (t : Store k)
    (hn : (t U).length ≤ (t T).length) :
    run (cloop C U (shB Z T)) t = shS Z T (Function.update t C []) (t U).length := by
  have := run_cloop_fam C (shB Z T) (shS Z T) (fun t' => (t T).length ≤ (t' T).length) 1
    (t T).length U (fun t m w => shS_comm hCZ hCT t m w)
    (fun t' w h => by rwa [Function.update_of_ne hCT.symm]) (fun t' m h hm =>
      run_shB_step hZT t' m (by omega)) t 0 le_rfl
  simp only [shS_zero, zero_add, mul_one] at this
  exact this hn

/-- The store after appending `j` bits of `Y` to `O` and rotating `Y` by `j` bits (`O = Y`
excluded); with `O` unused (`cp = false`), just the rotation. -/
def cpS (cp : Bool) (O Y : Fin k) (t : Store k) (j : ℕ) : Store k :=
  Function.update (if cp then Function.update t O (t O ++ (t Y).take j) else t) Y ((t Y).rotate j)

theorem cpS_zero (cp : Bool) (O Y : Fin k) (t : Store k) : cpS cp O Y t 0 = t := by
  cases cp <;> simp [cpS, Function.update_eq_self]

theorem cpS_comm {cp : Bool} {C O Y : Fin k} (hCO : C ≠ O) (hCY : C ≠ Y) (t : Store k) (j : ℕ)
    (w : List Bool) : Function.update (cpS cp O Y t j) C w = cpS cp O Y (Function.update t C w) j := by
  cases cp <;> simp only [cpS, Function.update_of_ne hCO.symm, Function.update_of_ne hCY.symm,
    Bool.false_eq_true, ite_false, ite_true] <;> upd

theorem rot_step (l : List Bool) (j : ℕ) (hj : j < l.length) :
    (l.rotate j ++ (l.rotate j).take 1).tail = l.rotate (j + 1) := by
  have hd : l.drop j = l[j] :: l.drop (j + 1) := List.drop_eq_getElem_cons hj
  rw [List.rotate_eq_drop_append_take hj.le, List.rotate_eq_drop_append_take (by omega), hd,
    take_succ_eq hj]
  simp only [List.cons_append, List.take_one, List.head?_cons, Option.toList_some,
    List.tail_cons, List.append_assoc]

theorem take_one_rotL (l : List Bool) (j : ℕ) (hj : j < l.length) :
    (l.rotate j).take 1 = [l[j]] := by
  rw [List.rotate_eq_drop_append_take hj.le, List.drop_eq_getElem_cons hj]
  simp only [List.cons_append, List.take_one, List.head?_cons, Option.toList_some]

theorem run_rotB_step {Y : Fin k} (O : Fin k) (t : Store k) (j : ℕ) (hj : j + 1 ≤ (t Y).length) :
    run (rotB Y) (cpS false O Y t j) = cpS false O Y t (j + 1) := by
  simp only [rotB, run_seq, run_prim, Prim.apply, cpS, Function.update_self,
    Function.update_idem, Bool.false_eq_true, ite_false]
  rw [rot_step _ _ (by omega)]

theorem run_cpB_step {O Y : Fin k} (hOY : O ≠ Y) (t : Store k) (j : ℕ)
    (hj : j + 1 ≤ (t Y).length) : run (cpB O Y) (cpS true O Y t j) = cpS true O Y t (j + 1) := by
  simp only [cpB, rotB, run_seq, run_prim, Prim.apply, cpS, Function.update_self, ite_true,
    Function.update_of_ne hOY, Function.update_of_ne hOY.symm, Function.update_idem]
  rw [rot_step _ _ (by omega), take_one_rotL _ _ (by omega),
    take_succ_eq (show j < (t Y).length by omega), List.append_assoc]
  upd

/-- **Rotate** (`cp = false`) or **copy and rotate** (`cp = true`) `n = |U|` bits of `Y`. -/
theorem run_cpLoop (cp : Bool) {C U O Y : Fin k} (hCO : C ≠ O) (hCY : C ≠ Y) (hOY : O ≠ Y)
    (t : Store k) (hn : (t U).length ≤ (t Y).length) :
    run (cloop C U (if cp then cpB O Y else rotB Y)) t =
      cpS cp O Y (Function.update t C []) (t U).length := by
  have := run_cloop_fam C (if cp then cpB O Y else rotB Y) (cpS cp O Y)
    (fun t' => (t Y).length ≤ (t' Y).length) 1
    (t Y).length U (fun t m w => cpS_comm hCO hCY t m w)
    (fun t' w h => by rwa [Function.update_of_ne hCY.symm]) (fun t' m h hm => by
      cases cp
      · exact run_rotB_step O t' m (by omega)
      · exact run_cpB_step hOY t' m (by omega)) t 0 le_rfl
  simp only [cpS_zero, zero_add, mul_one] at this
  exact this hn

end BitLoops

/-! ### Longest words of the bit loops -/

section MaxLeBit

variable {M : ℕ}

theorem length_append_take_one_le (a b : List Bool) : (a ++ b.take 1).length ≤ a.length + 1 := by
  simp

theorem maxLe_mvB {O Y : Fin k} {s : Store k} (hL : LenLe M s) (hO : (s O).length + 1 ≤ M) :
    MaxLe M (mvB O Y) s :=
  ⟨hL.maxLen, (hL.update O ((length_append_take_one_le _ _).trans hO)).maxLen⟩

theorem maxLe_rvB {T X : Fin k} {s : Store k} (hL : LenLe M s) (hT : (s T).length + 1 ≤ M) :
    MaxLe M (rvB T X) s :=
  ⟨hL.maxLen, (hL.update T (by simp; omega)).maxLen⟩

theorem maxLe_shB {Z T : Fin k} {s : Store k} (hL : LenLe M s) (hZ : (s Z).length + 1 ≤ M) :
    MaxLe M (shB Z T) s := by
  have h1 := hL.update Z ((length_append_take_one_le (s Z) (s T)).trans hZ)
  refine ⟨hL.maxLen, h1.maxLen, ?_⟩
  simp only [run_prim, Prim.apply]
  exact (h1.update Z (by simp; omega)).maxLen

theorem maxLe_rotB {Y : Fin k} {s : Store k} (hL : LenLe M s) (hY : (s Y).length + 1 ≤ M) :
    MaxLe M (rotB Y) s :=
  ⟨hL.maxLen, (hL.update Y ((length_append_take_one_le _ _).trans hY)).maxLen⟩

theorem maxLe_cpB {O Y : Fin k} (hOY : O ≠ Y) {s : Store k} (hL : LenLe M s)
    (hO : (s O).length + 1 ≤ M) (hY : (s Y).length + 1 ≤ M) : MaxLe M (cpB O Y) s := by
  have h1 := hL.update O ((length_append_take_one_le (s O) (s Y)).trans hO)
  refine ⟨hL.maxLen, ?_⟩
  simp only [run_prim, Prim.apply]
  exact maxLe_rotB h1 (by rwa [Function.update_of_ne hOY.symm])

variable {C U O Y : Fin k}

theorem maxLe_mvLoop (hCO : C ≠ O) (hCY : C ≠ Y) (hOY : O ≠ Y) (t : Store k)
    (hL : LenLe M t) (hn : (t U).length ≤ (t Y).length) (hO : (t O).length + (t U).length ≤ M) :
    MaxLe M (cloop C U (mvB O Y)) t := by
  have h := maxLe_cloop_fam C (mvB O Y) (mvS O Y) (fun t' => (t Y).length ≤ (t' Y).length) 1
    (t Y).length U (M := M) (fun t m w => mvS_comm hCO hCY t m w)
    (fun t' w h => by rwa [Function.update_of_ne hCY.symm])
    (fun t' m _ hm => run_mvB_step hOY t' m (by omega)) t 0 le_rfl
  simp only [mvS_zero, zero_add, mul_one] at h
  refine h hn hL.maxLen fun w j hj hw => ?_
  have hwM : w.length ≤ M := hw.trans (hL U)
  have e : mvS O Y (Function.update t C w) j = Function.update (Function.update
      (Function.update t C w) O (t O ++ (t Y).take j)) Y ((t Y).drop j) := by
    simp only [mvS, Function.update_of_ne hCO.symm, Function.update_of_ne hCY.symm]
  rw [e]
  have hL' := ((hL.update C hwM).update O (w := t O ++ (t Y).take j)
    (by simp; omega)).update Y (w := (t Y).drop j) (by simp; have := hL Y; omega)
  refine ⟨hL'.maxLen, maxLe_mvB hL' ?_⟩
  rw [Function.update_of_ne hOY, Function.update_self]
  simp; omega

theorem maxLe_rvLoop {T X : Fin k} (hCT : C ≠ T) (hCX : C ≠ X) (hTX : T ≠ X) (t : Store k)
    (hL : LenLe M t) (hn : (t U).length ≤ (t X).length) (hT : (t T).length + (t U).length ≤ M) :
    MaxLe M (cloop C U (rvB T X)) t := by
  have h := maxLe_cloop_fam C (rvB T X) (rvS T X) (fun t' => (t X).length ≤ (t' X).length) 1
    (t X).length U (M := M) (fun t m w => rvS_comm hCT hCX t m w)
    (fun t' w h => by rwa [Function.update_of_ne hCX.symm])
    (fun t' m _ hm => run_rvB_step hTX t' m (by omega)) t 0 le_rfl
  simp only [rvS_zero, zero_add, mul_one] at h
  refine h hn hL.maxLen fun w j hj hw => ?_
  have hwM : w.length ≤ M := hw.trans (hL U)
  have e : rvS T X (Function.update t C w) j = Function.update (Function.update
      (Function.update t C w) T (((t X).take j).reverse ++ t T)) X ((t X).drop j) := by
    simp only [rvS, Function.update_of_ne hCT.symm, Function.update_of_ne hCX.symm]
  rw [e]
  have hL' := ((hL.update C hwM).update T (w := ((t X).take j).reverse ++ t T)
    (by simp; omega)).update X (w := (t X).drop j) (by simp; have := hL X; omega)
  refine ⟨hL'.maxLen, maxLe_rvB hL' ?_⟩
  rw [Function.update_of_ne hTX, Function.update_self]
  simp; omega

theorem length_shift (z l : List Bool) {j : ℕ} (hj : j ≤ l.length) :
    ((z ++ l.take j).drop j).length = z.length := by
  simp; omega

theorem maxLe_shLoop {Z T : Fin k} (hCZ : C ≠ Z) (hCT : C ≠ T) (hZT : Z ≠ T) (t : Store k)
    (hL : LenLe M t) (hn : (t U).length ≤ (t T).length) (hZ : (t Z).length + 1 ≤ M) :
    MaxLe M (cloop C U (shB Z T)) t := by
  have h := maxLe_cloop_fam C (shB Z T) (shS Z T) (fun t' => (t T).length ≤ (t' T).length) 1
    (t T).length U (M := M) (fun t m w => shS_comm hCZ hCT t m w)
    (fun t' w h => by rwa [Function.update_of_ne hCT.symm])
    (fun t' m _ hm => run_shB_step hZT t' m (by omega)) t 0 le_rfl
  simp only [shS_zero, zero_add, mul_one] at h
  refine h hn hL.maxLen fun w j hj hw => ?_
  have hwM : w.length ≤ M := hw.trans (hL U)
  have e : shS Z T (Function.update t C w) j = Function.update (Function.update
      (Function.update t C w) Z ((t Z ++ (t T).take j).drop j)) T ((t T).drop j) := by
    simp only [shS, Function.update_of_ne hCZ.symm, Function.update_of_ne hCT.symm]
  rw [e]
  have hz := length_shift (t Z) (t T) (j := j) (by omega)
  have hL' := ((hL.update C hwM).update Z (w := (t Z ++ (t T).take j).drop j)
    (by omega)).update T (w := (t T).drop j) (by simp; have := hL T; omega)
  refine ⟨hL'.maxLen, maxLe_shB hL' ?_⟩
  rw [Function.update_of_ne hZT, Function.update_self]
  omega

theorem maxLe_cpLoop (cp : Bool) (hCO : C ≠ O) (hCY : C ≠ Y) (hOY : O ≠ Y) (t : Store k)
    (hL : LenLe M t) (hn : (t U).length ≤ (t Y).length) (hY : (t Y).length + 1 ≤ M)
    (hO : cp = true → (t O).length + (t U).length ≤ M) :
    MaxLe M (cloop C U (if cp then cpB O Y else rotB Y)) t := by
  have h := maxLe_cloop_fam C (if cp then cpB O Y else rotB Y) (cpS cp O Y)
    (fun t' => (t Y).length ≤ (t' Y).length) 1
    (t Y).length U (M := M) (fun t m w => cpS_comm hCO hCY t m w)
    (fun t' w h => by rwa [Function.update_of_ne hCY.symm]) (fun t' m h hm => by
      cases cp
      · exact run_rotB_step O t' m (by omega)
      · exact run_cpB_step hOY t' m (by omega)) t 0 le_rfl
  simp only [cpS_zero, zero_add, mul_one] at h
  refine h hn hL.maxLen fun w j hj hw => ?_
  have hwM : w.length ≤ M := hw.trans (hL U)
  cases cp
  · have e : cpS false O Y (Function.update t C w) j = Function.update
        (Function.update t C w) Y ((t Y).rotate j) := by
      simp only [cpS, Function.update_of_ne hCY.symm, Bool.false_eq_true, ite_false]
    rw [e]
    have hL' := (hL.update C hwM).update Y (w := (t Y).rotate j) (by simp; omega)
    refine ⟨hL'.maxLen, ?_⟩
    simp only [Bool.false_eq_true, ite_false]
    exact maxLe_rotB hL' (by simp; omega)
  · have hO' := hO rfl
    have e : cpS true O Y (Function.update t C w) j = Function.update (Function.update
        (Function.update t C w) O (t O ++ (t Y).take j)) Y ((t Y).rotate j) := by
      simp only [cpS, Function.update_of_ne hCO.symm, Function.update_of_ne hCY.symm, ite_true]
    rw [e]
    have hL' := ((hL.update C hwM).update O (w := t O ++ (t Y).take j)
      (by simp; omega)).update Y (w := (t Y).rotate j) (by simp; omega)
    refine ⟨hL'.maxLen, ?_⟩
    simp only [ite_true]
    refine maxLe_cpB hOY hL' ?_ (by simp; omega)
    rw [Function.update_of_ne hOY, Function.update_self]
    simp; omega

end MaxLeBit

end SigabaNeo.ComponentMachines.RingParser

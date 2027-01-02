import SigabaNeoStd.Machines.ComponentMachine.RingParser.OutLoops

/-!
# The output phase: formatting registers

The output phase of the `ParseInst` machine (`RingParser.Out`) runs on 27 tapes:

| tape | role |
|------|------|
| `0 … 5` | the output words of the ports `aB, vB, ad, vd, aH, vH` |
| `6`, `7` | the coefficient registers `A = a.flatten`, the value registers `V = v.flatten` |
| `8` | the verdict `[ok]` |
| `9 … 14` | the unary words `1^N, 1^K, 1^Kp, 1^(mb + K), 1^(2b), 1^R` (never written) |
| `15` | `X`: the registers being formatted |
| `16`, `17`, `18` | `O1, O2, O3`: the three port words of one pass |
| `19` | `Y`: the formatted helper rows |
| `20`, `21` | `Z`: a `Kp`-bit register, `T`: a reversed register |
| `22 … 26` | loop counters `C1 … C5` |

This file: `fmtReg O` formats the first register of `X` (`K` bits, least significant first) as
`Component.bitsBE Kp` of its value (`fmtW`) and appends it to `O`: reverse the register onto `T`, shift
it into the zero register `Z` of `Kp` bits, move `Z` to `O` (`run_fmtReg`), `O(K + Kp)`
primitives. `fS` is the family of stores after formatting `m` registers of a list `r`.
-/

namespace SigabaNeo.ComponentMachines.RingParser

open SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines

namespace OutTM

/-! ### Formatting one register -/

/-- The word of a register in a port: its value, `Kp` bits, most significant first. -/
def fmtW (Kp : ℕ) (x : List Bool) : List Bool := Circuit.Component.bitsBE Kp (lsbVal x)

theorem testBit_lsbVal : ∀ (x : List Bool) (i : ℕ), (lsbVal x).testBit i = x.getD i false
  | [], i => by simp [lsbVal]
  | b :: x, 0 => by
    show (b.toNat + 2 * lsbVal x).testBit 0 = b
    cases b <;> simp [Nat.testBit_zero]
  | b :: x, i + 1 => by
    show (b.toNat + 2 * lsbVal x).testBit (i + 1) = x.getD i false
    rw [Nat.testBit_succ, ← testBit_lsbVal x i]
    congr 1
    cases b <;> simp; omega

/-- **Shifting the reversed register into a zero register** gives its port word. -/
theorem fmt_eq (Kp : ℕ) (x : List Bool) :
    (List.replicate Kp false ++ x.reverse).drop x.length = fmtW Kp x := by
  rw [show List.replicate Kp false ++ x.reverse = (x ++ List.replicate Kp false).reverse by simp,
    List.drop_reverse, fmtW, Circuit.Component.bitsBE]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_map, List.getElem_range, testBit_lsbVal]
    simp only [List.length_append, List.length_replicate, Nat.add_sub_cancel_left] at h1
    by_cases hi : i < x.length
    · rw [List.getElem_append_left hi]; simp [hi]
    · rw [List.getElem_append_right (by omega)]
      simp only [List.getElem_replicate]
      rw [List.getD_eq_default _ _ (by omega)]

@[simp] theorem length_fmtW (Kp : ℕ) (x : List Bool) : (fmtW Kp x).length = Kp := by
  simp [fmtW, Circuit.Component.bitsBE]

/-- **Format the first register of `X`** (tape `15`) onto `O`. -/
def fmtReg (O : Fin 27) : Prog 27 :=
  .seq (.prim (.copy 20 11)) (.seq (setZero 20) (.seq (cloop 24 10 (rvB 21 15))
    (.seq (cloop 24 10 (shB 20 21)) (cloop 24 11 (mvB O 20)))))

/-- The tapes a formatting target may be. -/
def Tgt (O : Fin 27) : Prop := 16 ≤ O.val ∧ O.val ≤ 19

theorem Tgt.ne {O : Fin 27} (h : Tgt O) (u : Fin 27) (hu : u.val < 16 ∨ 19 < u.val) : O ≠ u :=
  fun e => by subst e; unfold Tgt at h; omega

/-- The store after the first two loops of `fmtReg`. -/
theorem run_fmtReg_pre (t : Store 27) {K Kp : ℕ} (ht : t 21 = []) (hK : (t 10).length = K)
    (hKp : (t 11).length = Kp) (hX : K ≤ (t 15).length) :
    run (.seq (.prim (.copy 20 11)) (.seq (setZero 20) (.seq (cloop 24 10 (rvB 21 15))
      (cloop 24 10 (shB 20 21))))) t =
      Function.update (Function.update (Function.update t 15 ((t 15).drop K)) 20
        (fmtW Kp ((t 15).take K))) 24 [] := by
  simp only [run_seq, run_copy, run_setZero]
  rw [run_rvLoop (by decide) (by decide) (by decide) _ (by simpa [hK] using hX)]
  rw [run_shLoop (by decide) (by decide) (by decide) _ (by simp [rvS, hK, ht]; omega)]
  have e1 : (List.take K (t 15)).reverse.length = K := by simp; omega
  have hf := fmt_eq Kp (List.take K (t 15))
  rw [show (List.take K (t 15)).length = K by simp; omega] at hf
  funext x
  simp only [rvS, shS]
  fin_cases x <;> simp [hK, hKp, ht, List.take_of_length_le e1.le, hf]

theorem run_fmtReg (O : Fin 27) (hO : Tgt O) (t : Store 27) {K Kp : ℕ} (ht : t 21 = [])
    (hK : (t 10).length = K) (hKp : (t 11).length = Kp) (hX : K ≤ (t 15).length) :
    run (fmtReg O) t = Function.update (Function.update (Function.update (Function.update t 15
      ((t 15).drop K)) O (t O ++ fmtW Kp ((t 15).take K))) 20 []) 24 [] := by
  have hpre := run_fmtReg_pre t ht hK hKp hX
  simp only [fmtReg, run_seq] at hpre ⊢
  rw [hpre, run_mvLoop (hO.ne 24 (by simp)).symm (by decide) (hO.ne 20 (by simp)) _ (by simp [hKp])]
  have h15 := hO.ne 15 (by simp)
  have h20 := hO.ne 20 (by simp)
  have h24 := hO.ne 24 (by simp)
  have h11 := hO.ne 11 (by simp)
  have e1 : (fmtW Kp (List.take K (t 15))).take Kp = fmtW Kp (List.take K (t 15)) :=
    List.take_of_length_le (by simp)
  have e2 : (fmtW Kp (List.take K (t 15))).drop Kp = [] := List.drop_of_length_le (by simp)
  funext x
  simp only [mvS, Function.update_apply]
  split_ifs <;> simp_all

/-! ### Formatting a list of registers -/

/-- The store after formatting `m` registers of `r` onto `O`: `X` holds the rest. -/
def fS (Kp : ℕ) (O : Fin 27) (r : List (List Bool)) (t : Store 27) (m : ℕ) : Store 27 :=
  Function.update (Function.update t 15 (r.drop m).flatten) O
    (t O ++ (r.take m).flatMap (fmtW Kp))

theorem fS_comm {Kp : ℕ} {O : Fin 27} (r : List (List Bool)) {C : Fin 27} (hC15 : C ≠ 15)
    (hCO : C ≠ O) (t : Store 27) (m : ℕ) (w : List Bool) :
    Function.update (fS Kp O r t m) C w = fS Kp O r (Function.update t C w) m := by
  simp only [fS, Function.update_of_ne hCO.symm]
  upd

theorem fS_zero {Kp : ℕ} {O : Fin 27} (hO : Tgt O) (r : List (List Bool)) (t : Store 27)
    (h : t 15 = r.flatten) : fS Kp O r t 0 = t := by
  have h15 := hO.ne 15 (by simp)
  simp only [fS, List.drop_zero, List.take_zero, List.flatMap_nil, List.append_nil]
  upd

theorem flatten_drop {r : List (List Bool)} {m : ℕ} (hm : m < r.length) :
    (r.drop m).flatten = r[m] ++ (r.drop (m + 1)).flatten := by
  rw [List.drop_eq_getElem_cons hm, List.flatten_cons]

/-- The invariant of the base stores of `fS`. -/
def FP (K Kp : ℕ) (t : Store 27) : Prop :=
  t 20 = [] ∧ t 21 = [] ∧ t 24 = [] ∧ (t 10).length = K ∧ (t 11).length = Kp

theorem FP.update {K Kp : ℕ} {t : Store 27} (h : FP K Kp t) {C : Fin 27}
    (hC : C ∉ [20, 21, 24, 10, 11]) (w : List Bool) : FP K Kp (Function.update t C w) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hC
  obtain ⟨h1, h2, h3, h4, h5⟩ := hC
  obtain ⟨g1, g2, g3, g4, g5⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Function.update_of_ne (Ne.symm h1), Function.update_of_ne (Ne.symm h2),
      Function.update_of_ne (Ne.symm h3), Function.update_of_ne (Ne.symm h4),
      Function.update_of_ne (Ne.symm h5), *]

/-- **One register of the family.** -/
theorem run_fmtReg_fS {K Kp : ℕ} (O : Fin 27) (hO : Tgt O) (r : List (List Bool))
    (hr : ∀ x ∈ r, x.length = K) (t : Store 27) (ht : FP K Kp t) (m : ℕ)
    (hm : m + 1 ≤ r.length) : run (fmtReg O) (fS Kp O r t m) = fS Kp O r t (m + 1) := by
  obtain ⟨g20, g21, g24, g10, g11⟩ := ht
  have h15 := hO.ne 15 (by simp)
  have h20 := hO.ne 20 (by simp)
  have h21 := hO.ne 21 (by simp)
  have h24 := hO.ne 24 (by simp)
  have h10 := hO.ne 10 (by simp)
  have h11 := hO.ne 11 (by simp)
  have hrm : r[m].length = K := hr _ (List.getElem_mem _)
  have hfl := flatten_drop (r := r) (m := m) (by omega)
  rw [run_fmtReg O hO _ (K := K) (Kp := Kp)]
  · simp only [fS, Function.update_of_ne h15.symm, Function.update_self, hfl, List.drop_left' hrm, List.take_left' hrm,
      take_succ_eq' hm, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.append_assoc]
    funext x
    simp only [Function.update_apply]
    split_ifs <;> simp_all
  · simp [fS, Function.update_of_ne h21.symm, g21]
  · simp [fS, Function.update_of_ne h10.symm, g10]
  · simp [fS, Function.update_of_ne h11.symm, g11]
  · simp only [fS, Function.update_of_ne h15.symm, Function.update_self, hfl, List.length_append,
      hrm]; omega
where
  take_succ_eq' {r : List (List Bool)} {m : ℕ} (hm : m + 1 ≤ r.length) :
      r.take (m + 1) = r.take m ++ [r[m]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl

/-! ### Longest words and time of `fmtReg` -/

theorem maxLe_fmtReg {M K Kp : ℕ} (O : Fin 27) (hO : Tgt O) (t : Store 27) (ht : t 21 = [])
    (hK : (t 10).length = K) (hKp : (t 11).length = Kp) (hX : K ≤ (t 15).length)
    (hL : LenLe M t) (hOM : (t O).length + Kp ≤ M) (hKpM : Kp + 1 ≤ M) :
    MaxLe M (fmtReg O) t := by
  have h15 := hO.ne 15 (by simp)
  have h20 := hO.ne 20 (by simp)
  have h21 := hO.ne 21 (by simp)
  have h24 := hO.ne 24 (by simp)
  have hKM : K ≤ M := hK ▸ hL 10
  have hpre := run_fmtReg_pre t ht hK hKp hX
  simp only [run_seq] at hpre
  -- the stores
  have e2 : run (setZero 20) (run (.prim (.copy 20 11)) t) =
      Function.update t 20 (List.replicate Kp false) := by
    simp [hKp]
  have hL2 : LenLe M (Function.update t 20 (List.replicate Kp false)) :=
    hL.update 20 (by simp; omega)
  have e3 := run_rvLoop (C := 24) (U := 10) (T := 21) (X := 15) (by decide) (by decide)
    (by decide) (Function.update t 20 (List.replicate Kp false)) (by simpa [hK] using hX)
  have hL3 : LenLe M (run (cloop 24 10 (rvB 21 15))
      (Function.update t 20 (List.replicate Kp false))) := by
    rw [e3]
    simp only [rvS]
    refine (((hL2.update 24 (by simp)).update 21 ?_).update 15 ?_)
    · simp [ht, hK]; omega
    · simp
      have := hL 15; omega
  refine ⟨hL.maxLen, ?_, ?_⟩
  · simp only [run_copy]; exact (hL.update 20 (hL 11)).maxLen
  rw [e2]
  refine ⟨?_, ?_⟩
  · exact maxLe_rvLoop (C := 24) (U := 10) (T := 21) (X := 15) (by decide) (by decide)
      (by decide) _ hL2 (by simpa [hK] using hX) (by simp [ht, hK]; omega)
  refine ⟨?_, ?_⟩
  · refine maxLe_shLoop (C := 24) (U := 10) (Z := 20) (T := 21) (by decide) (by decide)
      (by decide) _ hL3 ?_ ?_
    · rw [e3]; simp [rvS, hK, ht]; omega
    · rw [e3]; simp [rvS]; omega
  · rw [← e2, hpre]
    have hL4 : LenLe M (Function.update (Function.update (Function.update t 15 ((t 15).drop K))
        20 (fmtW Kp ((t 15).take K))) 24 []) :=
      ((hL.update 15 (by simp; have := hL 15; omega)).update 20 (by simp; omega)).update 24
        (by simp)
    refine maxLe_mvLoop h24.symm (by decide) h20 _ hL4 (by simp [hKp]) ?_
    simpa [Function.update_of_ne h24, Function.update_of_ne h20, Function.update_of_ne h15, hKp]
      using hOM

/-- The primitive counts of `fmtReg`: lower `fe₁`, upper `fe₂`. -/
def fe₁ (K Kp : ℕ) : ℕ := 5 + 7 * K + 3 * Kp
def fe₂ (K Kp : ℕ) : ℕ := 11 + 7 * K + 3 * Kp

theorem bnd_fmtReg (M : ℕ) {K Kp : ℕ} (O : Fin 27) (t : Store 27) (hK : (t 10).length = K)
    (hKp : (t 11).length = Kp) : Bnd M (fmtReg O) t (fe₁ K Kp) (fe₂ K Kp) := by
  have p1 : ∀ s : Store 27, (run (cloop 24 10 (rvB 21 15)) s) 10 = s 10 := fun s =>
    run_eq_of_preserves (cloop 24 10 (rvB 21 15)) rfl (preserves_of_preservesB rfl) s
  have p2 : ∀ s : Store 27, (run (cloop 24 10 (shB 20 21)) s) 11 = s 11 := fun s =>
    run_eq_of_preserves (cloop 24 10 (shB 20 21)) rfl (preserves_of_preservesB rfl) s
  have p3 : ∀ s : Store 27, (run (cloop 24 10 (rvB 21 15)) s) 11 = s 11 := fun s =>
    run_eq_of_preserves (cloop 24 10 (rvB 21 15)) rfl (preserves_of_preservesB rfl) s
  refine ((Bnd.prim M _ t).seq ((Bnd.prim M _ _).seq ((bnd_cloop_const 24 10 _
    (bnd_rvB M 21 15) _).seq ((bnd_cloop_const 24 10 _ (bnd_shB M 20 21) _).seq
    (bnd_cloop_const 24 11 _ (bnd_mvB M O 20) _))))).congr ?_ ?_
  · simp only [run_prim, Prim.apply, p1, p2, p3, fe₁]
    simp [hK, hKp]; ring
  · simp only [run_prim, Prim.apply, p1, p2, p3, fe₂]
    simp [hK, hKp]; ring

/-! ### Loops through the family `fS` -/

theorem fS_U {Kp : ℕ} {O : Fin 27} (r : List (List Bool)) (t : Store 27) (m : ℕ) {U : Fin 27}
    (h15 : U ≠ 15) (hO : U ≠ O) : fS Kp O r t m U = t U := by
  simp [fS, Function.update_of_ne h15, Function.update_of_ne hO]

theorem run_cloop_fS {Kp : ℕ} {O : Fin 27} (r : List (List Bool)) {C U : Fin 27}
    (hC15 : C ≠ 15) (hCO : C ≠ O) (hU15 : U ≠ 15) (hUO : U ≠ O) (body : Prog 27) (c : ℕ)
    (Q : Store 27 → Prop) (hQ : ∀ t w, Q t → Q (Function.update t C w))
    (hb : ∀ t m, Q t → m + c ≤ r.length → run body (fS Kp O r t m) = fS Kp O r t (m + c))
    (t : Store 27) (m : ℕ) (ht : Q t) (htC : t C = []) (hm : m + (t U).length * c ≤ r.length) :
    run (cloop C U body) (fS Kp O r t m) = fS Kp O r t (m + (t U).length * c) := by
  have := run_cloop_fam C body (fS Kp O r) Q c r.length U (fS_comm r hC15 hCO) hQ hb t m ht
    (by rwa [fS_U r t m hU15 hUO])
  rw [this, fS_U r t m hU15 hUO, Function.update_eq_self_iff.mpr htC.symm]

theorem length_flatMap_fmtW (Kp : ℕ) (l : List (List Bool)) :
    (l.flatMap (fmtW Kp)).length = l.length * Kp := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih]; ring

theorem length_flatten_drop_le (r : List (List Bool)) (m : ℕ) :
    (r.drop m).flatten.length ≤ r.flatten.length := by
  conv_rhs => rw [← List.take_append_drop m r, List.flatten_append, List.length_append]
  omega

theorem lenLe_fS {M Kp : ℕ} {O : Fin 27} (r : List (List Bool)) (t : Store 27) (m : ℕ)
    (hL : LenLe M t) (hX : r.flatten.length ≤ M) (hO : (t O).length + r.length * Kp ≤ M) :
    LenLe M (fS Kp O r t m) := by
  refine (hL.update 15 ((length_flatten_drop_le r m).trans hX)).update O ?_
  rw [List.length_append, length_flatMap_fmtW]
  have : (r.take m).length ≤ r.length := by simp
  have := Nat.mul_le_mul_right Kp this
  omega

theorem maxLe_cloop_fS {M Kp : ℕ} {O : Fin 27} (r : List (List Bool)) {C U : Fin 27}
    (hC15 : C ≠ 15) (hCO : C ≠ O) (hU15 : U ≠ 15) (hUO : U ≠ O) (body : Prog 27) (c : ℕ)
    (Q : Store 27 → Prop) (hQ : ∀ t w, Q t → Q (Function.update t C w))
    (hb : ∀ t m, Q t → m + c ≤ r.length → run body (fS Kp O r t m) = fS Kp O r t (m + c))
    (t : Store 27) (m : ℕ) (ht : Q t) (hm : m + (t U).length * c ≤ r.length)
    (hL : LenLe M t) (hX : r.flatten.length ≤ M) (hO : (t O).length + r.length * Kp ≤ M)
    (hB : ∀ t' m', Q t' → LenLe M t' → t' O = t O → m' + c ≤ r.length →
      MaxLe M body (fS Kp O r t' m')) :
    MaxLe M (cloop C U body) (fS Kp O r t m) := by
  refine maxLe_cloop_fam C body (fS Kp O r) Q c r.length U (fS_comm r hC15 hCO) hQ hb t m ht
    (by rwa [fS_U r t m hU15 hUO]) (lenLe_fS r t m hL hX hO).maxLen ?_
  intro w j hj hw
  rw [fS_U r t m hU15 hUO] at hj hw
  have hwM : w.length ≤ M := hw.trans (hL U)
  have hL' := hL.update C hwM
  have hO' : (Function.update t C w) O = t O := Function.update_of_ne hCO.symm _ _
  refine ⟨(lenLe_fS r _ _ hL' hX (by rw [hO']; exact hO)).maxLen, hB _ _ (hQ _ _ ht) hL' hO' ?_⟩
  have : (j + 1) * c ≤ (t U).length * c := Nat.mul_le_mul_right c hj
  nlinarith

/-- The body `fmtReg O` on the family. -/
theorem maxLe_fmtReg_fS {M K Kp : ℕ} (O : Fin 27) (hO : Tgt O) (r : List (List Bool))
    (hr : ∀ x ∈ r, x.length = K) (t : Store 27) (ht : FP K Kp t) (m : ℕ)
    (hm : m + 1 ≤ r.length) (hL : LenLe M t) (hX : r.flatten.length ≤ M)
    (hOM : (t O).length + r.length * Kp ≤ M) (hKpM : Kp + 1 ≤ M) :
    MaxLe M (fmtReg O) (fS Kp O r t m) := by
  obtain ⟨g20, g21, g24, g10, g11⟩ := ht
  have h15 := hO.ne 15 (by simp)
  have hrm : r[m].length = K := hr _ (List.getElem_mem _)
  refine maxLe_fmtReg O hO _ (K := K) ?_ ?_ ?_ ?_ (lenLe_fS r t m hL hX hOM) ?_ hKpM
  · rw [fS_U r t m (by decide) (hO.ne 21 (by simp)).symm, g21]
  · rw [fS_U r t m (by decide) (hO.ne 10 (by simp)).symm, g10]
  · rw [fS_U r t m (by decide) (hO.ne 11 (by simp)).symm, g11]
  · simp only [fS, Function.update_of_ne h15.symm, Function.update_self,
      flatten_drop (r := r) (m := m) (by omega), List.length_append, hrm]
    omega
  · simp only [fS, Function.update_self, List.length_append, length_flatMap_fmtW]
    have : (r.take m).length = m := by simp; omega
    rw [this]
    have := Nat.mul_le_mul_right Kp hm
    rw [Nat.add_mul, one_mul] at this
    omega

/-! ### Fixed unary tapes -/

/-- The unary tapes `9 … 13` have the lengths `N, K, Kp, mk, b2`. -/
def UQ (N K Kp mk b2 : ℕ) (t : Store 27) : Prop :=
  (t 9).length = N ∧ (t 10).length = K ∧ (t 11).length = Kp ∧ (t 12).length = mk ∧
    (t 13).length = b2

/-- A program that leaves the unary tapes `9 … 13` alone. -/
def KeepU (p : Prog 27) : Prop :=
  p.CoinFree ∧ (p.preservesB 9 && p.preservesB 10 && p.preservesB 11 && p.preservesB 12 &&
    p.preservesB 13) = true

theorem UQ.run {N K Kp mk b2 : ℕ} {t : Store 27} (h : UQ N K Kp mk b2 t) {p : Prog 27}
    (hp : KeepU p) : UQ N K Kp mk b2 (Prog.run p t) := by
  obtain ⟨hc, hb⟩ := hp
  simp only [Bool.and_eq_true] at hb
  obtain ⟨⟨⟨⟨b9, b10⟩, b11⟩, b12⟩, b13⟩ := hb
  obtain ⟨g9, g10, g11, g12, g13⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [run_eq_of_preserves p hc (preserves_of_preservesB b9)]; exact g9
  · rw [run_eq_of_preserves p hc (preserves_of_preservesB b10)]; exact g10
  · rw [run_eq_of_preserves p hc (preserves_of_preservesB b11)]; exact g11
  · rw [run_eq_of_preserves p hc (preserves_of_preservesB b12)]; exact g12
  · rw [run_eq_of_preserves p hc (preserves_of_preservesB b13)]; exact g13

theorem UQ.update {N K Kp mk b2 : ℕ} {t : Store 27} (h : UQ N K Kp mk b2 t) {C : Fin 27}
    (hC : 13 < C.val ∨ C.val < 9) (w : List Bool) : UQ N K Kp mk b2 (Function.update t C w) := by
  have ne : ∀ u : Fin 27, 9 ≤ u.val → u.val ≤ 13 → u ≠ C := fun u h1 h2 e => by subst e; omega
  obtain ⟨g9, g10, g11, g12, g13⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Function.update_of_ne (ne 9 (by simp) (by simp))]; exact g9
  · rw [Function.update_of_ne (ne 10 (by simp) (by simp))]; exact g10
  · rw [Function.update_of_ne (ne 11 (by simp) (by simp))]; exact g11
  · rw [Function.update_of_ne (ne 12 (by simp) (by simp))]; exact g12
  · rw [Function.update_of_ne (ne 13 (by simp) (by simp))]; exact g13

theorem bnd_cloop_uq {M N K Kp mk b2 : ℕ} (C U : Fin 27) (hC : 13 < C.val ∨ C.val < 9)
    (body : Prog 27) (hk : KeepU body) {b₁ b₂ : ℕ}
    (hb : ∀ t, UQ N K Kp mk b2 t → Bnd M body t b₁ b₂) (s : Store 27) (hs : UQ N K Kp mk b2 s)
    {n : ℕ} (hn : (s U).length = n) :
    Bnd M (cloop C U body) s (1 + n * (1 + b₁)) (1 + (2 + n * (1 + b₂))) :=
  hn ▸ Bnd.cloop C U body (UQ N K Kp mk b2) (fun _ h => h.update hC _) (fun _ h => h.run hk) hb s
    (hs.update hC _)

/-! ### The three formatting phases of a pass -/

/-- The registers of `B`: `mk · N` registers onto `O1`. -/
def fmtO1 : Prog 27 := cloop 22 12 (cloop 23 9 (fmtReg 16))
/-- The registers of `d`: `N` registers onto `O2`. -/
def fmtO2 : Prog 27 := cloop 23 9 (fmtReg 17)
/-- The helper registers: `K · b2 · N · 2` registers onto `Y`. -/
def fmtY : Prog 27 := cloop 22 10 (cloop 23 13 (cloop 25 9 (.seq (fmtReg 19) (fmtReg 19))))

theorem tgt16 : Tgt 16 := ⟨by simp, by simp⟩
theorem tgt17 : Tgt 17 := ⟨by simp, by simp⟩
theorem tgt19 : Tgt 19 := ⟨by simp, by simp⟩

/-- `N` registers through the counter `C` over the unary tape `9`. -/
theorem run_fmtN {K Kp N : ℕ} (O : Fin 27) (hO : Tgt O) (C : Fin 27) (hC15 : C ≠ 15)
    (hCO : C ≠ O) (hC : C ∉ [20, 21, 24, 10, 11]) (r : List (List Bool))
    (hr : ∀ x ∈ r, x.length = K) (t : Store 27) (ht : FP K Kp t) (htC : t C = [])
    (hN : (t 9).length = N) (m : ℕ) (hm : m + N ≤ r.length) :
    run (cloop C 9 (fmtReg O)) (fS Kp O r t m) = fS Kp O r t (m + N) := by
  have := run_cloop_fS r hC15 hCO (by decide) (hO.ne 9 (by simp)).symm (fmtReg O) 1 (FP K Kp)
    (fun t w h => h.update hC w) (fun t m h hm => run_fmtReg_fS O hO r hr t h m hm) t m ht htC
    (by rw [hN]; simpa using hm)
  rwa [hN, mul_one] at this

theorem run_fmtO1 {K Kp N mk : ℕ} (r : List (List Bool)) (hr : ∀ x ∈ r, x.length = K)
    (t : Store 27) (ht : FP K Kp t) (h22 : t 22 = []) (h23 : t 23 = [])
    (hN : (t 9).length = N) (hmk : (t 12).length = mk) (m : ℕ) (hm : m + mk * N ≤ r.length) :
    run fmtO1 (fS Kp 16 r t m) = fS Kp 16 r t (m + mk * N) := by
  have := run_cloop_fS r (C := 22) (U := 12) (by decide) (by decide) (by decide) (by decide)
    (cloop 23 9 (fmtReg 16)) N (fun t => FP K Kp t ∧ t 23 = [] ∧ (t 9).length = N)
    (fun t w h => ⟨h.1.update (by decide) w, by simp [h.2.1], by simp [h.2.2]⟩)
    (fun t m h hm => run_fmtN 16 tgt16 23 (by decide) (by decide) (by decide) r hr t h.1 h.2.1
      h.2.2 m hm) t m ⟨ht, h23, hN⟩ h22 (by rw [hmk]; exact hm)
  rwa [hmk] at this

theorem run_fmtO2 {K Kp N : ℕ} (r : List (List Bool)) (hr : ∀ x ∈ r, x.length = K)
    (t : Store 27) (ht : FP K Kp t) (h23 : t 23 = []) (hN : (t 9).length = N) (m : ℕ)
    (hm : m + N ≤ r.length) : run fmtO2 (fS Kp 17 r t m) = fS Kp 17 r t (m + N) :=
  run_fmtN 17 tgt17 23 (by decide) (by decide) (by decide) r hr t ht h23 hN m hm

theorem run_fmtY {K Kp N b2 : ℕ} (r : List (List Bool)) (hr : ∀ x ∈ r, x.length = K)
    (t : Store 27) (ht : FP K Kp t) (h22 : t 22 = []) (h23 : t 23 = []) (h25 : t 25 = [])
    (hN : (t 9).length = N) (hK : (t 10).length = K) (hb : (t 13).length = b2) (m : ℕ)
    (hm : m + K * (b2 * (N * 2)) ≤ r.length) :
    run fmtY (fS Kp 19 r t m) = fS Kp 19 r t (m + K * (b2 * (N * 2))) := by
  have step : ∀ t m, FP K Kp t → m + 2 ≤ r.length →
      run (.seq (fmtReg 19) (fmtReg 19)) (fS Kp 19 r t m) = fS Kp 19 r t (m + 2) := by
    intro t m h hm
    rw [run_seq, run_fmtReg_fS 19 tgt19 r hr t h m (by omega),
      run_fmtReg_fS 19 tgt19 r hr t h (m + 1) (by omega)]
  have inner : ∀ t m, FP K Kp t ∧ t 25 = [] ∧ (t 9).length = N → m + N * 2 ≤ r.length →
      run (cloop 25 9 (.seq (fmtReg 19) (fmtReg 19))) (fS Kp 19 r t m) =
        fS Kp 19 r t (m + N * 2) := by
    intro t m h hm
    have := run_cloop_fS r (C := 25) (U := 9) (by decide) (by decide) (by decide) (by decide) _ 2
      (FP K Kp) (fun t w h => h.update (by decide) w) step t m h.1 h.2.1
      (by rw [h.2.2]; exact hm)
    rwa [h.2.2] at this
  have mid : ∀ t m, (FP K Kp t ∧ t 25 = [] ∧ (t 9).length = N) ∧ t 23 = [] ∧
      (t 13).length = b2 → m + b2 * (N * 2) ≤ r.length →
      run (cloop 23 13 (cloop 25 9 (.seq (fmtReg 19) (fmtReg 19)))) (fS Kp 19 r t m) =
        fS Kp 19 r t (m + b2 * (N * 2)) := by
    intro t m h hm
    have := run_cloop_fS r (C := 23) (U := 13) (by decide) (by decide) (by decide) (by decide) _
      (N * 2) (fun t => FP K Kp t ∧ t 25 = [] ∧ (t 9).length = N)
      (fun t w h => ⟨h.1.update (by decide) w, by simp [h.2.1], by simp [h.2.2]⟩) inner t m h.1
      h.2.1 (by rw [h.2.2]; exact hm)
    rwa [h.2.2] at this
  have := run_cloop_fS r (C := 22) (U := 10) (by decide) (by decide) (by decide) (by decide) _
    (b2 * (N * 2)) (fun t => (FP K Kp t ∧ t 25 = [] ∧ (t 9).length = N) ∧ t 23 = [] ∧
      (t 13).length = b2)
    (fun t w h => ⟨⟨h.1.1.update (by decide) w, by simp [h.1.2.1], by simp [h.1.2.2]⟩,
      by simp [h.2.1], by simp [h.2.2]⟩) mid t m ⟨⟨ht, h25, hN⟩, h23, hb⟩ h22
    (by rw [hK]; exact hm)
  rwa [hK] at this

theorem maxLe_fmtN {M K Kp N : ℕ} (O : Fin 27) (hO : Tgt O) (C : Fin 27) (hC15 : C ≠ 15)
    (hCO : C ≠ O) (hC : C ∉ [20, 21, 24, 10, 11]) (r : List (List Bool))
    (hr : ∀ x ∈ r, x.length = K) (t : Store 27) (ht : FP K Kp t)
    (hN : (t 9).length = N) (m : ℕ) (hm : m + N ≤ r.length) (hL : LenLe M t)
    (hX : r.flatten.length ≤ M) (hOM : (t O).length + r.length * Kp ≤ M) (hKpM : Kp + 1 ≤ M) :
    MaxLe M (cloop C 9 (fmtReg O)) (fS Kp O r t m) :=
  maxLe_cloop_fS r hC15 hCO (by decide) (hO.ne 9 (by simp)).symm (fmtReg O) 1 (FP K Kp)
    (fun t w h => h.update hC w) (fun t m h hm => run_fmtReg_fS O hO r hr t h m hm) t m ht
    (by rw [hN]; simpa using hm) hL hX hOM
    (fun t' m' h hL' hO' hm' => maxLe_fmtReg_fS O hO r hr t' h m' hm' hL' hX (by rw [hO']; exact hOM)
      hKpM)

theorem maxLe_fmtO1 {M K Kp N mk : ℕ} (r : List (List Bool)) (hr : ∀ x ∈ r, x.length = K)
    (t : Store 27) (ht : FP K Kp t) (h23 : t 23 = [])
    (hN : (t 9).length = N) (hmk : (t 12).length = mk) (m : ℕ) (hm : m + mk * N ≤ r.length)
    (hL : LenLe M t) (hX : r.flatten.length ≤ M) (hOM : (t 16).length + r.length * Kp ≤ M)
    (hKpM : Kp + 1 ≤ M) : MaxLe M fmtO1 (fS Kp 16 r t m) :=
  maxLe_cloop_fS r (C := 22) (U := 12) (by decide) (by decide) (by decide) (by decide)
    (cloop 23 9 (fmtReg 16)) N (fun t => FP K Kp t ∧ t 23 = [] ∧ (t 9).length = N)
    (fun t w h => ⟨h.1.update (by decide) w, by simp [h.2.1], by simp [h.2.2]⟩)
    (fun t m h hm => run_fmtN 16 tgt16 23 (by decide) (by decide) (by decide) r hr t h.1 h.2.1
      h.2.2 m hm) t m ⟨ht, h23, hN⟩ (by rw [hmk]; exact hm) hL hX hOM
    (fun t' m' h hL' hO' hm' => maxLe_fmtN 16 tgt16 23 (by decide) (by decide) (by decide) r hr t'
      h.1 h.2.2 m' hm' hL' hX (by rw [hO']; exact hOM) hKpM)

theorem maxLe_fmtO2 {M K Kp N : ℕ} (r : List (List Bool)) (hr : ∀ x ∈ r, x.length = K)
    (t : Store 27) (ht : FP K Kp t) (hN : (t 9).length = N) (m : ℕ)
    (hm : m + N ≤ r.length) (hL : LenLe M t) (hX : r.flatten.length ≤ M)
    (hOM : (t 17).length + r.length * Kp ≤ M) (hKpM : Kp + 1 ≤ M) :
    MaxLe M fmtO2 (fS Kp 17 r t m) :=
  maxLe_fmtN 17 tgt17 23 (by decide) (by decide) (by decide) r hr t ht hN m hm hL hX hOM hKpM

theorem maxLe_fmtY {M K Kp N b2 : ℕ} (r : List (List Bool)) (hr : ∀ x ∈ r, x.length = K)
    (t : Store 27) (ht : FP K Kp t) (h23 : t 23 = []) (h25 : t 25 = [])
    (hN : (t 9).length = N) (hK : (t 10).length = K) (hb : (t 13).length = b2) (m : ℕ)
    (hm : m + K * (b2 * (N * 2)) ≤ r.length) (hL : LenLe M t) (hX : r.flatten.length ≤ M)
    (hOM : (t 19).length + r.length * Kp ≤ M) (hKpM : Kp + 1 ≤ M) :
    MaxLe M fmtY (fS Kp 19 r t m) := by
  have step : ∀ t m, FP K Kp t → m + 2 ≤ r.length →
      run (.seq (fmtReg 19) (fmtReg 19)) (fS Kp 19 r t m) = fS Kp 19 r t (m + 2) := by
    intro t m h hm
    rw [run_seq, run_fmtReg_fS 19 tgt19 r hr t h m (by omega),
      run_fmtReg_fS 19 tgt19 r hr t h (m + 1) (by omega)]
  have stepM : ∀ t' m', FP K Kp t' → LenLe M t' → t' 19 = t 19 → m' + 2 ≤ r.length →
      MaxLe M (.seq (fmtReg 19) (fmtReg 19)) (fS Kp 19 r t' m') := by
    intro t' m' h hL' hO' hm'
    refine ⟨maxLe_fmtReg_fS 19 tgt19 r hr t' h m' (by omega) hL' hX (by rw [hO']; exact hOM)
      hKpM, ?_⟩
    rw [run_fmtReg_fS 19 tgt19 r hr t' h m' (by omega)]
    exact maxLe_fmtReg_fS 19 tgt19 r hr t' h (m' + 1) (by omega) hL' hX
      (by rw [hO']; exact hOM) hKpM
  have inner : ∀ t m, FP K Kp t ∧ t 25 = [] ∧ (t 9).length = N → m + N * 2 ≤ r.length →
      run (cloop 25 9 (.seq (fmtReg 19) (fmtReg 19))) (fS Kp 19 r t m) =
        fS Kp 19 r t (m + N * 2) := by
    intro t m h hm
    have := run_cloop_fS r (C := 25) (U := 9) (by decide) (by decide) (by decide) (by decide) _ 2
      (FP K Kp) (fun t w h => h.update (by decide) w) step t m h.1 h.2.1
      (by rw [h.2.2]; exact hm)
    rwa [h.2.2] at this
  have innerM : ∀ t' m', (FP K Kp t' ∧ t' 25 = [] ∧ (t' 9).length = N) → LenLe M t' →
      t' 19 = t 19 → m' + N * 2 ≤ r.length →
      MaxLe M (cloop 25 9 (.seq (fmtReg 19) (fmtReg 19))) (fS Kp 19 r t' m') := by
    intro t' m' h hL' hO' hm'
    exact maxLe_cloop_fS r (C := 25) (U := 9) (by decide) (by decide) (by decide) (by decide) _ 2
      (FP K Kp) (fun t w h => h.update (by decide) w) step t' m' h.1 (by rw [h.2.2]; exact hm')
      hL' hX (by rw [hO']; exact hOM) (fun t'' m'' h' hL'' hO'' hm'' =>
        stepM t'' m'' h' hL'' (hO''.trans hO') hm'')
  have mid : ∀ t m, (FP K Kp t ∧ t 25 = [] ∧ (t 9).length = N) ∧ t 23 = [] ∧
      (t 13).length = b2 → m + b2 * (N * 2) ≤ r.length →
      run (cloop 23 13 (cloop 25 9 (.seq (fmtReg 19) (fmtReg 19)))) (fS Kp 19 r t m) =
        fS Kp 19 r t (m + b2 * (N * 2)) := by
    intro t m h hm
    have := run_cloop_fS r (C := 23) (U := 13) (by decide) (by decide) (by decide) (by decide) _
      (N * 2) (fun t => FP K Kp t ∧ t 25 = [] ∧ (t 9).length = N)
      (fun t w h => ⟨h.1.update (by decide) w, by simp [h.2.1], by simp [h.2.2]⟩) inner t m h.1
      h.2.1 (by rw [h.2.2]; exact hm)
    rwa [h.2.2] at this
  have midM : ∀ t' m', ((FP K Kp t' ∧ t' 25 = [] ∧ (t' 9).length = N) ∧ t' 23 = [] ∧
      (t' 13).length = b2) → LenLe M t' → t' 19 = t 19 → m' + b2 * (N * 2) ≤ r.length →
      MaxLe M (cloop 23 13 (cloop 25 9 (.seq (fmtReg 19) (fmtReg 19)))) (fS Kp 19 r t' m') := by
    intro t' m' h hL' hO' hm'
    exact maxLe_cloop_fS r (C := 23) (U := 13) (by decide) (by decide) (by decide) (by decide) _
      (N * 2) (fun t => FP K Kp t ∧ t 25 = [] ∧ (t 9).length = N)
      (fun t w h => ⟨h.1.update (by decide) w, by simp [h.2.1], by simp [h.2.2]⟩) inner t' m'
      h.1 (by rw [h.2.2]; exact hm') hL' hX (by rw [hO']; exact hOM)
      (fun t'' m'' h' hL'' hO'' hm'' => innerM t'' m'' h' hL'' (hO''.trans hO') hm'')
  exact maxLe_cloop_fS r (C := 22) (U := 10) (by decide) (by decide) (by decide) (by decide) _
    (b2 * (N * 2)) (fun t => (FP K Kp t ∧ t 25 = [] ∧ (t 9).length = N) ∧ t 23 = [] ∧
      (t 13).length = b2)
    (fun t w h => ⟨⟨h.1.1.update (by decide) w, by simp [h.1.2.1], by simp [h.1.2.2]⟩,
      by simp [h.2.1], by simp [h.2.2]⟩) mid t m ⟨⟨ht, h25, hN⟩, h23, hb⟩
    (by rw [hK]; exact hm) hL hX hOM
    (fun t' m' h hL' hO' hm' => midM t' m' h hL' hO' hm')

/-! ### Time of the formatting phases -/

theorem keepU_fmtReg16 : KeepU (fmtReg 16) := ⟨rfl, rfl⟩
theorem keepU_fmtReg17 : KeepU (fmtReg 17) := ⟨rfl, rfl⟩

theorem bnd_fmtO1 (M : ℕ) {N K Kp mk b2 : ℕ} (s : Store 27) (hs : UQ N K Kp mk b2 s) :
    Bnd M fmtO1 s (1 + mk * (1 + (1 + N * (1 + fe₁ K Kp))))
      (1 + (2 + mk * (1 + (1 + (2 + N * (1 + fe₂ K Kp)))))) :=
  bnd_cloop_uq 22 12 (by simp) (cloop 23 9 (fmtReg 16)) ⟨rfl, rfl⟩ (fun t ht =>
    bnd_cloop_uq 23 9 (by simp) _ keepU_fmtReg16 (fun t' ht' => bnd_fmtReg M 16 t' ht'.2.1 ht'.2.2.1) t ht ht.1) s hs hs.2.2.2.1

theorem bnd_fmtO2 (M : ℕ) {N K Kp mk b2 : ℕ} (s : Store 27) (hs : UQ N K Kp mk b2 s) :
    Bnd M fmtO2 s (1 + N * (1 + fe₁ K Kp)) (1 + (2 + N * (1 + fe₂ K Kp))) :=
  bnd_cloop_uq 23 9 (by simp) _ keepU_fmtReg17 (fun t' ht' => bnd_fmtReg M 17 t' ht'.2.1
    ht'.2.2.1) s hs hs.1

theorem bnd_fmtY (M : ℕ) {N K Kp mk b2 : ℕ} (s : Store 27) (hs : UQ N K Kp mk b2 s) :
    Bnd M fmtY s (1 + K * (1 + (1 + b2 * (1 + (1 + N * (1 + (fe₁ K Kp + fe₁ K Kp)))))))
      (1 + (2 + K * (1 + (1 + (2 + b2 * (1 + (1 + (2 + N * (1 + (fe₂ K Kp + fe₂ K Kp)))))))))) :=
  bnd_cloop_uq 22 10 (by simp) (cloop 23 13 (cloop 25 9 (.seq (fmtReg 19) (fmtReg 19))))
    ⟨rfl, rfl⟩ (fun t ht => bnd_cloop_uq 23 13 (by simp) (cloop 25 9 (.seq (fmtReg 19)
    (fmtReg 19))) ⟨rfl, rfl⟩ (fun t' ht' => bnd_cloop_uq 25 9 (by simp)
    (.seq (fmtReg 19) (fmtReg 19)) ⟨rfl, rfl⟩ (fun t'' ht'' =>
      (bnd_fmtReg M 19 t'' ht''.2.1 ht''.2.2.1).seq
        (bnd_fmtReg M 19 _ (ht''.run (p := fmtReg 19) ⟨rfl, rfl⟩).2.1
          (ht''.run (p := fmtReg 19) ⟨rfl, rfl⟩).2.2.1)) t' ht' ht'.1) t ht ht.2.2.2.2) s hs
    hs.2.1

end OutTM

end SigabaNeo.ComponentMachines.RingParser

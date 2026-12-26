import PE.ExpLUT.ReductionIR
import SigabaNeoStd.Machines.IRMachine.ExpLUTParse.SpecRing

/-!
# The meaning of `ParseInst` through the pure model of its machine

For dimensions `D` (arbitrary, kept abstract), with `R = m̄ + K + 1 + K · 2b + K · 2b`:

* `rows_circP` **(a)**: `(Bridge.circP D).rows = R`;
* `idx_B`, `idx_G`, `idx_d`, `idx_plain`, `idx_key`: the rows of the coordinates along `Bridge.ρ`
  (the columns of `B`, then `d`, the plain helper rows `(k, (1, i))` at
  `m̄ + K + 1 + i · 2b + j`, the key rows `(k, (0, i))` at `m̄ + K + 1 + K · 2b + i · 2b + j`,
  `j = 2 t + s` for `k = (t, s)`), as the layout of `portRegs` expects;
* `instCoefs_ofCoord`: the coefficients of an instance given on the rows are `portRegs` of its
  row-major coefficients;
* `instCoefs_decode` **(b)**: `instCoefs D (Bridge.decode D w)` is `portRegs` of the outputs of the
  two passes on the cell word of `w`, read as values when the check accepts, zeros otherwise.
-/

namespace AdvancedEncryption.ExpLUT.Red.ParseInstTM

open SigabaNeo SigabaNeo.Lattices SigabaNeo.IRMachines.ExpLUTParse Dim Arch Bridge

variable (D : Dims)

/-! ### The rows along `ρ` -/

theorem plainE_B (w : Fin D.mb) :
    plainE D (Fin.castAdd (D.K * (D.b * 2)) (Fin.castAdd 1 (Fin.castAdd D.K w))) =
      .inl (.inl w) := by
  unfold plainE
  erw [Equiv.trans_apply, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd]
  erw [Equiv.sumCongr_apply, Sum.map_inl, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd]
  erw [Equiv.sumCongr_apply, Sum.map_inl]
  unfold bcolE
  erw [finSumFinEquiv_symm_apply_castAdd]
  rfl

theorem plainE_G (t : Fin D.K) :
    plainE D (Fin.castAdd (D.K * (D.b * 2)) (Fin.castAdd 1 (Fin.natAdd D.mb t))) =
      .inl (.inr t) := by
  unfold plainE
  erw [Equiv.trans_apply, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd]
  erw [Equiv.sumCongr_apply, Sum.map_inl, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd]
  erw [Equiv.sumCongr_apply, Sum.map_inl]
  unfold bcolE
  erw [finSumFinEquiv_symm_apply_natAdd]
  rfl

theorem plainE_d :
    plainE D (Fin.castAdd (D.K * (D.b * 2)) (Fin.natAdd (D.mb + D.K) (0 : Fin 1))) =
      .inr (.inl ()) := by
  unfold plainE
  erw [Equiv.trans_apply, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd]
  erw [Equiv.sumCongr_apply, Sum.map_inl, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd]
  erw [Equiv.sumCongr_apply, Sum.map_inr]
  rfl

theorem plainE_H (i : Fin D.K) (j : Fin (D.b * 2)) :
    plainE D (Fin.natAdd (D.mb + D.K + 1) (finProdFinEquiv (i, j))) =
      .inr (.inr (jhE D j, i)) := by
  unfold plainE
  erw [Equiv.trans_apply, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd]
  erw [Equiv.sumCongr_apply, Sum.map_inr, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem keyE_apply (i : Fin D.K) (j : Fin (circP D).J.length) :
    keyE D (finProdFinEquiv (i, j)) = (i, helperE D j) := by
  unfold keyE
  erw [Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- **(a) The rows of an instance word.** -/
theorem rows_circP :
    (circP D).rows = D.mb + D.K + 1 + D.K * (D.b * 2) + D.K * (D.b * 2) := by
  show mCirc D + D.K * (jList D).length = _
  rw [length_jList]; rfl

/-- The row of a coordinate. -/
noncomputable def idx (x : Coord D) : ℕ := ((ρ D).symm x : ℕ)

theorem idx_lt (x : Coord D) : idx D x < (circP D).rows := ((ρ D).symm x).2

theorem idx_of {n : ℕ} (h : n < (circP D).rows) (x : Coord D) (hx : ρ D ⟨n, h⟩ = x) :
    idx D x = n := by
  rw [idx, ← hx, Equiv.symm_apply_apply]

theorem idx_B (w : Fin D.mb) : idx D (.inl (.inl w)) = w := by
  refine idx_of D (by rw [rows_circP]; omega) _ ?_
  have e : (⟨w, by rw [rows_circP]; omega⟩ : Fin (circP D).rows) =
      Fin.castAdd ((circP D).τ * (circP D).J.length)
        (Fin.castAdd (D.K * (D.b * 2)) (Fin.castAdd 1 (Fin.castAdd D.K w))) := rfl
  rw [e]; erw [ρ_castAdd, plainE_B]; rfl

theorem idx_G (t : Fin D.K) : idx D (.inl (.inr t)) = D.mb + t := by
  refine idx_of D (by rw [rows_circP]; omega) _ ?_
  have e : (⟨D.mb + t, by rw [rows_circP]; omega⟩ : Fin (circP D).rows) =
      Fin.castAdd ((circP D).τ * (circP D).J.length)
        (Fin.castAdd (D.K * (D.b * 2)) (Fin.castAdd 1 (Fin.natAdd D.mb t))) := rfl
  rw [e]; erw [ρ_castAdd, plainE_G]; rfl

theorem idx_d : idx D (.inr (.inl ())) = D.mb + D.K := by
  refine idx_of D (by rw [rows_circP]; omega) _ ?_
  have e : (⟨D.mb + D.K, by rw [rows_circP]; omega⟩ : Fin (circP D).rows) =
      Fin.castAdd ((circP D).τ * (circP D).J.length)
        (Fin.castAdd (D.K * (D.b * 2)) (Fin.natAdd (D.mb + D.K) (0 : Fin 1))) := rfl
  rw [e]; erw [ρ_castAdd, plainE_d]; rfl

theorem jhE_val (k : Jh D) : jhE D ⟨2 * k.1 + k.2, by have := k.1.2; have := k.2.2; omega⟩ = k := by
  apply Prod.ext <;> apply Fin.ext
  · show (2 * (k.1 : ℕ) + k.2) / 2 = k.1
    have := k.2.2; omega
  · show (2 * (k.1 : ℕ) + k.2) % 2 = k.2
    have := k.2.2; omega

theorem idx_plain (k : Jh D) (i : Fin D.K) :
    idx D (.inr (.inr (k, (1, i)))) = D.mb + D.K + 1 + i * (D.b * 2) + (2 * k.1 + k.2) := by
  have hj : 2 * (k.1 : ℕ) + k.2 < D.b * 2 := by have := k.1.2; have := k.2.2; omega
  have hi := i.2
  refine idx_of D (by rw [rows_circP]; nlinarith) _ ?_
  have e : (⟨D.mb + D.K + 1 + i * (D.b * 2) + (2 * k.1 + k.2), by rw [rows_circP]; nlinarith⟩ :
      Fin (circP D).rows) =
      Fin.castAdd ((circP D).τ * (circP D).J.length)
        (Fin.natAdd (D.mb + D.K + 1) (finProdFinEquiv (i, ⟨2 * k.1 + k.2, hj⟩))) := by
    apply Fin.ext
    simp [finProdFinEquiv]; ring
  rw [e]; erw [ρ_castAdd, plainE_H, jhE_val]; rfl

theorem idx_key (k : Jh D) (i : Fin D.K) :
    idx D (.inr (.inr (k, (0, i)))) =
      D.mb + D.K + 1 + D.K * (D.b * 2) + i * (D.b * 2) + (2 * k.1 + k.2) := by
  have hj : 2 * (k.1 : ℕ) + k.2 < D.b * 2 := by have := k.1.2; have := k.2.2; omega
  have hi := i.2
  have hJ : (circP D).J.length = D.b * 2 := length_jList D
  refine idx_of D (by rw [rows_circP]; nlinarith) _ ?_
  have e : (⟨D.mb + D.K + 1 + D.K * (D.b * 2) + i * (D.b * 2) + (2 * k.1 + k.2),
      by rw [rows_circP]; nlinarith⟩ : Fin (circP D).rows) =
      Fin.natAdd (circP D).base.m (finProdFinEquiv ((i : Fin (circP D).τ),
        (⟨2 * k.1 + k.2, by rw [hJ]; exact hj⟩ : Fin (circP D).J.length))) := by
    apply Fin.ext
    simp only [Fin.val_natAdd, finProdFinEquiv_apply_val, hJ]
    show _ = mCirc D + _
    unfold mCirc; ring
  rw [e]; erw [ρ_natAdd, keyE_apply]
  show Sum.inr (Sum.inr (jhE D ⟨2 * k.1 + k.2, hj⟩, (0, i))) = _
  rw [jhE_val]
  rfl

/-! ### The layout of the ports -/

section Generic

variable {α : Type}

/-- `rowAt`, for lists of any type. -/
def rowAtG (N : ℕ) (l : List α) (r : ℕ) : List α := (l.drop (r * N)).take N

/-- `hOrder`, for lists of any type. -/
def hOrderG (mb K b N : ℕ) (l : List α) : List α :=
  (List.range (2 * b)).flatMap fun j =>
    [mb + K + 1 + K * (2 * b), mb + K + 1].flatMap fun base =>
      (List.range K).flatMap fun i => rowAtG N l (base + i * (2 * b) + j)

/-- `portRegs`, for lists of any type. -/
def portRegsG (mb K b N : ℕ) (a v : List α) : List (List α) :=
  [a.take ((mb + K) * N), v.take ((mb + K) * N), rowAtG N a (mb + K), rowAtG N v (mb + K),
    hOrderG mb K b N a, hOrderG mb K b N v]

theorem portRegs_map (mb K b N : ℕ) (a v : List (List Bool)) (f : List Bool → α) :
    (portRegs mb K b N a v).map (List.map f) = portRegsG mb K b N (a.map f) (v.map f) := by
  simp [portRegs, portRegsG, hOrder, hOrderG, rowAt, rowAtG, List.map_take, List.map_drop,
    List.map_flatMap]

theorem take_mul_eq (L : List α) (N : ℕ) (n : ℕ) :
    L.take (n * N) = (List.range n).flatMap fun r => rowAtG N L r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, List.take_add, ih, List.range_succ, List.flatMap_append]
    simp [rowAtG]

theorem rowAtG_flatMap {β : Type} (l : List β) (f : β → List α) (N : ℕ)
    (hf : ∀ a ∈ l, (f a).length = N) (r : ℕ) (hr : r < l.length) :
    rowAtG N (l.flatMap f) r = f l[r] := by
  induction l generalizing r with
  | nil => simp at hr
  | cons a l ih =>
    have ha := hf a (by simp)
    rw [rowAtG, List.flatMap_cons]
    cases r with
    | zero =>
      simp only [Nat.zero_mul, List.drop_zero, List.getElem_cons_zero]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    | succ r =>
      rw [show (r + 1) * N = (f a).length + r * N by rw [ha]; ring, List.drop_append,
        List.getElem_cons_succ, List.drop_eq_nil_of_le (by omega), List.nil_append,
        Nat.add_sub_cancel_left]
      exact ih (fun b hb => hf b (by simp [hb])) r (by simp at hr; omega)

end Generic

/-- The coefficients of the rows of a family of ring elements, row-major. -/
noncomputable def cl (u : Fin (circP D).rows → Rg D) : List ℕ := (List.ofFn u).flatMap (coefsOf D)

theorem length_cl (u : Fin (circP D).rows → Rg D) : (cl D u).length = (circP D).rows * D.N := by
  rw [cl, length_flatMap_unif _ _ D.N (fun a _ => length_coefsOf D a)]; simp

theorem rowAtG_cl (u : Fin (circP D).rows → Rg D) (x : Coord D) :
    rowAtG D.N (cl D u) (idx D x) = coefsOf D (u ((ρ D).symm x)) := by
  rw [cl, rowAtG_flatMap _ _ D.N (fun a _ => length_coefsOf D a) _ (by simpa using idx_lt D x)]
  simp [idx]

theorem flatMap_coefs (u : Fin (circP D).rows → Rg D) (xs : List (Coord D)) :
    xs.flatMap (fun x => coefsOf D (u ((ρ D).symm x))) =
      (xs.map (idx D)).flatMap (rowAtG D.N (cl D u)) := by
  rw [List.flatMap_map]
  simp only [rowAtG_cl]

theorem bcols_idx : (bcols D).map (fun c => idx D (.inl c)) = List.range (D.mb + D.K) := by
  rw [List.range_add, bcols, bcolsOf, List.map_append, List.map_map, List.map_map]
  congr 1
  · simp only [Function.comp_def, idx_B]
    exact List.map_coe_finRange_eq_range
  · rw [← List.map_coe_finRange_eq_range, List.map_map]
    exact List.map_congr_left (fun t _ => idx_G D t)

theorem range_pairs (b : ℕ) :
    (List.range b).flatMap (fun t => [2 * t, 2 * t + 1]) = List.range (2 * b) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [List.range_succ, List.flatMap_append, ih, show 2 * (b + 1) = 2 * b + 1 + 1 by ring,
      List.range_succ, List.range_succ]
    simp

theorem jhs_idx : (jhs D).map (fun k => 2 * (k.1 : ℕ) + k.2) = List.range (2 * D.b) := by
  rw [← range_pairs, jhs, List.map_flatMap, ← List.map_coe_finRange_eq_range, List.flatMap_map]
  congr 1

theorem hcols_idx :
    (jhs D).flatMap (fun k => (cols (setting D).τ).map fun c => idx D (.inr (.inr (k, c)))) =
      (List.range (2 * D.b)).flatMap fun j =>
        [D.mb + D.K + 1 + D.K * (2 * D.b), D.mb + D.K + 1].flatMap fun base =>
          (List.range D.K).map fun i => base + i * (2 * D.b) + j := by
  rw [← jhs_idx, List.flatMap_map]
  congr 1
  funext k
  simp only [cols, setting_τ, List.map_flatMap, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map, Function.comp_def]
  rw [← List.map_coe_finRange_eq_range, List.map_map, List.map_map]
  congr 1
  · congr 1; funext i
    exact (idx_key D k i).trans (by simp only [Function.comp_apply]; ring)
  · congr 1; funext i
    exact (idx_plain D k i).trans (by simp only [Function.comp_apply]; ring)

theorem coefs_B (u : Fin (circP D).rows → Rg D) :
    (bcols D).flatMap (fun c => coefsOf D (u ((ρ D).symm (.inl c)))) =
      (cl D u).take ((D.mb + D.K) * D.N) := by
  have h := flatMap_coefs D u ((bcols D).map .inl)
  rw [List.flatMap_map, List.map_map] at h
  rw [h, take_mul_eq]
  congr 1
  exact bcols_idx D

theorem coefs_d (u : Fin (circP D).rows → Rg D) :
    coefsOf D (u ((ρ D).symm (.inr (.inl ())))) = rowAtG D.N (cl D u) (D.mb + D.K) := by
  rw [← idx_d D, rowAtG_cl]

theorem coefs_H (u : Fin (circP D).rows → Rg D) :
    (jhs D).flatMap (fun k => (cols (setting D).τ).flatMap fun c =>
        coefsOf D (u ((ρ D).symm (.inr (.inr (k, c)))))) =
      hOrderG D.mb D.K D.b D.N (cl D u) := by
  have h := flatMap_coefs D u
    ((jhs D).flatMap fun k => (cols (setting D).τ).map fun c => .inr (.inr (k, c)))
  rw [List.map_flatMap] at h
  simp only [List.map_map, Function.comp_def] at h
  rw [hcols_idx] at h
  rw [List.flatMap_assoc] at h
  simp only [List.flatMap_map] at h
  rw [h, hOrderG]
  simp [List.flatMap_assoc, List.flatMap_map]

/-- **The coefficients of an instance given on the rows**, in the layout of the ports. -/
theorem instCoefs_ofCoord (u1 u2 : Fin (circP D).rows → Rg D) :
    instCoefs D (ofCoord D (u1 ∘ (ρ D).symm) (u2 ∘ (ρ D).symm)) =
      portRegsG D.mb D.K D.b D.N (cl D u1) (cl D u2) := by
  rw [instCoefs, portRegsG, ← coefs_B, ← coefs_B, ← coefs_d, ← coefs_d, ← coefs_H, ← coefs_H]
  rfl

/-! ### The main theorem -/

theorem getElem_cl (u : Fin (circP D).rows → Rg D) (p : ℕ) (hp : p < (cl D u).length) :
    (cl D u)[p] = ((u ⟨p / D.N, by
        rw [length_cl] at hp; exact div_lt_of_lt_mul' hp⟩).coeffs
      ⟨p % D.N, Nat.mod_lt _ D.N_pos⟩).val := by
  have hp' : p < (circP D).rows * D.N := by rwa [length_cl] at hp
  rw [← List.getD_eq_getElem (d := 0)]
  conv_lhs => rw [← Nat.div_add_mod' p D.N]
  show ((List.ofFn u).flatMap (coefsOf D)).getD _ 0 = _
  rw [getD_flatMap_unif _ _ D.N (fun a _ => length_coefsOf D a) _ _
    (by simpa using div_lt_of_lt_mul' hp') (Nat.mod_lt _ D.N_pos) 0,
    List.getD_eq_getElem (List.ofFn u) 0 (by simpa using div_lt_of_lt_mul' hp'), List.getElem_ofFn]
  exact getD_coefsOf D _ ⟨p % D.N, Nat.mod_lt _ D.N_pos⟩

/-- The coefficients of the rows of the pair of registers `L`. -/
theorem cl_regs (L : List (List Bool)) (hL : L.length = (circP D).rows * D.N)
    (hv : ∀ x ∈ L, lsbVal x < 2 ^ D.K - 1) :
    cl D (fun i => Cslib.Negacyclic.ofCoeffs fun j =>
      ((lsbVal (L.getD (i * D.N + j) []) : ℕ) : ZMod (2 ^ D.K - 1))) = L.map lsbVal := by
  apply List.ext_getElem
  · rw [length_cl, List.length_map, hL]
  · intro p h1 h2
    rw [getElem_cl, List.getElem_map]
    show (((lsbVal (L.getD (p / D.N * D.N + p % D.N) []) : ℕ) : ZMod (2 ^ D.K - 1))).val = _
    have hp : p < L.length := by simpa using h2
    rw [Nat.div_add_mod', List.getD_eq_getElem _ _ hp]
    exact ZMod.val_cast_of_lt (hv _ (List.getElem_mem hp))

theorem cl_zero (L : List (List Bool)) (hL : L.length = (circP D).rows * D.N) :
    cl D 0 = L.map fun _ => 0 := by
  apply List.ext_getElem
  · rw [length_cl, List.length_map, hL]
  · intro p h1 h2
    rw [getElem_cl, List.getElem_map]
    simp

/-- **The meaning of `ParseInst` through the two passes**: the coefficients of the decoded instance
are the registers of the ports when the check accepts, and zeros otherwise. -/
theorem instCoefs_decode (w junk : List Bool) :
    let cells := cellsOf w junk
    let r := p1 (D.mb + D.K + 1 + D.K * (D.b * 2) + D.K * (D.b * 2)) D.N D.K cells
    let ok := checkOk D.N r.1 r.2 cells
    instCoefs D (Bridge.decode D w) =
      (portRegs D.mb D.K D.b D.N (aOut D.N r.1) (bOut r.2)).map
        (List.map fun x => if ok then lsbVal x else 0) := by
  dsimp only
  rw [← rows_circP D]
  obtain ⟨h1, h2, h3, h4, h5⟩ := shape_p1 (circP D).rows D.N D.K (cellsOf w junk)
  have hA := length_aOut (circP D).rows D.N _ h1
  have hB := length_bOut (circP D).rows D.N _ h4
  by_cases hok : checkOk D.N (p1 (circP D).rows D.N D.K (cellsOf w junk)).1
      (p1 (circP D).rows D.N D.K (cellsOf w junk)).2 (cellsOf w junk) = true
  · have hex : ∃ v : PairD D, encodeRing v = w :=
      (checkOk_p1_iff (m := (circP D).rows) (K := D.K) D.N_pos w junk).mp hok
    have henc := encodeRing_pairOf_of_checkOk (m := (circP D).rows) (N := D.N) (K := D.K) w junk hok
    have hch : hex.choose = pairOf (circP D).rows D.N D.K
        (p1 (circP D).rows D.N D.K (cellsOf w junk)).1
        (p1 (circP D).rows D.N D.K (cellsOf w junk)).2 :=
      encodeRing_injective (hex.choose_spec.trans henc.symm)
    unfold decode
    rw [dite_eq_left_of_eq_true (eq_true hex), hch, ofPair, instCoefs_ofCoord]
    simp only [hok, ite_true]
    rw [portRegs_map]
    unfold pairOf
    rw [cl_regs D _ hA (fun x hx => (aOut_reg D.N D.K _ h2 h3 x hx).2),
      cl_regs D _ hB (fun x hx => (bOut_reg D.K _ h5 x hx).2)]
  · have hex : ¬ ∃ v : PairD D, encodeRing v = w := fun h =>
      hok ((checkOk_p1_iff (m := (circP D).rows) (K := D.K) D.N_pos w junk).mpr h)
    unfold decode
    rw [dite_eq_right_of_eq_false (eq_false hex)]
    simp only [hok]
    rw [portRegs_map, show ofCoord D 0 0 = ofCoord D ((0 : Fin (circP D).rows → Rg D) ∘ (ρ D).symm)
      ((0 : Fin (circP D).rows → Rg D) ∘ (ρ D).symm) from rfl, instCoefs_ofCoord,
      cl_zero D _ hA]
    simp only [Bool.false_eq_true, ite_false]
    congr 1
    rw [List.map_const', List.map_const', hA, hB]

end AdvancedEncryption.ExpLUT.Red.ParseInstTM

import PE.ExpLUT.RunKeyGenDefs

/-!
# Part A of `keyGen`: indices of the buffers

The positions of the entries of matrices (`matF`), digit tensors (`adF`) and the public key
(`mpkF`) in the buffers, and the reindexing of sums over the gadget columns.
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch.KGA

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Matrix
open AdvancedCryptography.ExpLUT.Arch

/-! ### Lists -/

theorem getD_flatMap_const {α β : Type*} (d : β) (L : ℕ) :
    ∀ (l : List α) (g : α → List β), (∀ x, (g x).length = L) →
      ∀ i (hi : i < l.length) j, j < L → (l.flatMap g).getD (i * L + j) d = (g l[i]).getD j d
  | [], _, _, i, hi, _, _ => by simp at hi
  | x :: l, g, hg, 0, _, j, hj => by
    simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
    rw [List.getD_append _ _ _ _ (by rw [hg]; exact hj)]
  | x :: l, g, hg, i + 1, hi, j, hj => by
    simp only [List.flatMap_cons, List.getElem_cons_succ]
    rw [show (i + 1) * L + j = (g x).length + (i * L + j) by rw [hg]; ring,
      List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
    exact getD_flatMap_const d L l g hg i (by simpa using hi) j hj

theorem getD_finRange_flatMap {β : Type*} (d : β) {n L : ℕ} (g : Fin n → List β)
    (hg : ∀ x, (g x).length = L) (i : Fin n) {j : ℕ} (hj : j < L) :
    ((List.finRange n).flatMap g).getD (i * L + j) d = (g i).getD j d := by
  rw [getD_flatMap_const d L _ g hg i (by simp) j hj]
  simp

/-- The pairs `(r, i)` in the order `r B + i`. -/
theorem getD_pairs_flatMap {β : Type*} (d : β) {A B L : ℕ} (g : Fin A × Fin B → List β)
    (hg : ∀ x, (g x).length = L) (r : Fin A) (i : Fin B) {j : ℕ} (hj : j < L) :
    (((List.finRange A).flatMap fun r => (List.finRange B).map fun i => (r, i)).flatMap g).getD
      ((r * B + i) * L + j) d = (g (r, i)).getD j d := by
  rw [List.flatMap_assoc]
  simp only [List.flatMap_map]
  rw [show ((r : ℕ) * B + i) * L + j = r * (B * L) + (i * L + j) by ring]
  rw [getD_finRange_flatMap d (L := B * L) _ (fun x => by
      rw [List.length_flatMap]; simp [hg, List.sum_replicate]) r (by nlinarith [i.isLt])]
  exact getD_finRange_flatMap d _ (fun x => hg _) i hj

/-- The index of a gadget column. -/
def ci {K : ℕ} (x : Col K) : ℕ := x.1 * K + x.2

theorem ci_lt {K : ℕ} (x : Col K) : ci x < 2 * K := by
  unfold ci; have := x.1.isLt; have := x.2.isLt; nlinarith

theorem getD_cols_flatMap {β : Type*} (d : β) {K L : ℕ} (g : Col K → List β)
    (hg : ∀ x, (g x).length = L) (x : Col K) {j : ℕ} (hj : j < L) :
    ((cols K).flatMap g).getD (ci x * L + j) d = (g x).getD j d :=
  getD_pairs_flatMap d g hg x.1 x.2 hj

theorem getD_cols_map {β : Type*} (d : β) {K : ℕ} (v : Col K → β) (x : Col K) :
    ((cols K).map v).getD (ci x) d = v x := by
  have := getD_cols_flatMap d (L := 1) (fun x => [v x]) (fun _ => rfl) x (j := 0) (by omega)
  rw [List.map_eq_flatMap]
  simpa using this

/-! ### Sums -/

theorem sum_range_mul {M : Type*} [AddCommMonoid M] (h : ℕ → M) (n : ℕ) :
    ∀ m, ∑ c ∈ Finset.range (m * n), h c = ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range n, h (a * n + b)
  | 0 => by simp
  | m + 1 => by
    rw [Nat.succ_mul, Finset.sum_range_add, sum_range_mul h n m, Finset.sum_range_succ]

theorem sum_range_cols {M : Type*} [AddCommMonoid M] {K : ℕ} (h : ℕ → M) :
    ∑ c ∈ Finset.range (2 * K), h c = ∑ x : Col K, h (ci x) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, two_mul, Finset.sum_range_add]
  simp only [ci, Fin.val_zero, Fin.val_one, Nat.zero_mul, Nat.zero_add, Nat.one_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => h i), Fin.sum_univ_eq_sum_range (fun i => h (K + i))]

/-! ### Matrices and tensors in buffers -/

variable {D : Dims}

/-- A digit tensor, as a function. -/
noncomputable def adF (Ad : Dig (setting D).τ → Matrix (Fin 2) (Col (setting D).τ) (Rg D)) : ℕ → Rg D :=
  lget D (adL Ad)

theorem length_flatMap_const {α β : Type*} (l : List α) (g : α → List β) (L : ℕ)
    (hg : ∀ x, (g x).length = L) : (l.flatMap g).length = l.length * L := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.flatMap_cons, hg, ih]; ring

theorem getD_mid {α : Type*} (d : α) (l1 l2 l3 : List α) {n : ℕ} (h1 : l1.length = n) {q : ℕ}
    (hq : q < l2.length) : (l1 ++ l2 ++ l3).getD (n + q) d = l2.getD q d := by
  rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by omega)]
  congr 1; omega

theorem length_rowL' (v : Col (setting D).τ → Rg D) : (rowL v).length = 2 * D.K := by
  unfold rowL; exact (List.length_map _).trans (length_cols _)

theorem length_matL' (A : Matrix (Fin 2) (Col (setting D).τ) (Rg D)) : (matL A).length = 4 * D.K := by
  unfold matL
  exact (length_flatMap_const (fins 2) (fun a => rowL (A a)) _ (fun _ => length_rowL' _)).trans
    (by simp; ring)

theorem length_inner (Ad : Dig (setting D).τ → Matrix (Fin 2) (Col (setting D).τ) (Rg D))
    (a' : Fin 2) (j : Col (setting D).τ) :
    ((cols (setting D).τ).flatMap fun ri => (cols (setting D).τ).map
      fun c => Ad (ri.1, j, ri.2) a' c).length = 2 * D.K * (2 * D.K) :=
  (length_flatMap_const _ _ (2 * D.K) (fun ri => (List.length_map _).trans (length_cols _))).trans
    (by rw [length_cols]; rfl)

theorem length_mid (Ad : Dig (setting D).τ → Matrix (Fin 2) (Col (setting D).τ) (Rg D))
    (a' : Fin 2) :
    ((cols (setting D).τ).flatMap fun j => (cols (setting D).τ).flatMap fun ri =>
      (cols (setting D).τ).map fun c => Ad (ri.1, j, ri.2) a' c).length =
      2 * D.K * (2 * D.K * (2 * D.K)) :=
  (length_flatMap_const _ _ _ (fun j => length_inner Ad a' j)).trans (by rw [length_cols]; rfl)

theorem length_adL' (Ad : Dig (setting D).τ → Matrix (Fin 2) (Col (setting D).τ) (Rg D)) :
    (adL Ad).length = 16 * D.K ^ 3 := by
  unfold adL
  exact (length_flatMap_const _ _ _ (fun a' => length_mid Ad a')).trans (by simp; ring)

theorem matF_idx (A : Matrix (Fin 2) (Col (setting D).τ) (Rg D)) (a : Fin 2) (x : Col D.K) :
    matF D A (a * (2 * D.K) + ci x) = A a x := by
  unfold matF lget matL
  exact (getD_finRange_flatMap 0 (fun a => rowL (A a)) (fun _ => length_rowL' _) a (ci_lt x)).trans
    (getD_cols_map 0 (A a) x)

theorem adF_idx (Ad : Dig (setting D).τ → Matrix (Fin 2) (Col (setting D).τ) (Rg D)) (a : Fin 2)
    (j ri c : Col D.K) :
    adF Ad (((a * (2 * D.K) + ci j) * (2 * D.K) + ci ri) * (2 * D.K) + ci c) = Ad (ri.1, j, ri.2) a c := by
  unfold adF lget adL
  rw [show ((a * (2 * D.K) + ci j) * (2 * D.K) + ci ri) * (2 * D.K) + ci c =
      a * (2 * D.K * (2 * D.K * (2 * D.K))) + ((ci j * (2 * D.K) + ci ri) * (2 * D.K) + ci c) by ring]
  refine (getD_finRange_flatMap 0 _ (fun a' => length_mid Ad a') a
    (by have := ci_lt j; have := ci_lt ri; have := ci_lt c; nlinarith)).trans ?_
  rw [show (ci j * (2 * D.K) + ci ri) * (2 * D.K) + ci c =
      ci j * (2 * D.K * (2 * D.K)) + (ci ri * (2 * D.K) + ci c) by ring]
  refine (getD_cols_flatMap 0 _ (fun j => length_inner Ad a j) j
    (by have := ci_lt ri; have := ci_lt c; nlinarith)).trans ?_
  refine (getD_cols_flatMap 0 _ (fun _ => (List.length_map _).trans (length_cols _)) ri (ci_lt c)).trans ?_
  exact getD_cols_map 0 _ c

/-! ### The public key in the buffer -/

/-- The offset of `H` in the public key. -/
def oH' (D : Dims) : ℕ := 2 * (D.mb + D.K)
/-- The offset of `A₀`. -/
def oA0' (D : Dims) (κ : ℕ) : ℕ := oH' D + 2 * D.b * (4 * D.K) + κ * (2 * D.K)
/-- The offset of `A^in`. -/
def oAin' (D : Dims) (κ : ℕ) : ℕ := oA0' D κ + 4 * D.K
/-- The offset of `A^aut`. -/
def oAaut' (D : Dims) (κ : ℕ) : ℕ := oAin' D κ + κ * (16 * D.K ^ 3)

section MPK

variable {κ : ℕ} (m : MPKt D κ)

/-- The blocks of the public key. -/
noncomputable def P1 : List (Rg D) := (List.finRange 2).flatMap (fun a => (bcols D).map (m.B a))
noncomputable def P2 : List (Rg D) := (jhs D).flatMap (fun k => matL (m.H k))
noncomputable def P3 : List (Rg D) := (List.finRange κ).flatMap (fun t => rowL (m.a t))
noncomputable def P5 : List (Rg D) := (List.finRange κ).flatMap (fun t => adL (m.Ain t))
noncomputable def P6 : List (Rg D) := (List.finRange D.b).flatMap (fun t => adL (m.Aaut t))

theorem length_P1 : (P1 m).length = oH' D := by
  unfold P1
  rw [length_flatMap_const _ _ (D.mb + D.K) (fun _ => by
    simp only [List.length_map]; exact length_bcolsOf _ _)]; simp [oH']

theorem length_P2 : (P2 m).length = 2 * D.b * (4 * D.K) := by
  unfold P2; rw [length_flatMap_const _ _ _ (fun _ => length_matL' _)]; simp

theorem length_P3 : (P3 m).length = κ * (2 * D.K) := by
  unfold P3; rw [length_flatMap_const _ _ _ (fun _ => length_rowL' _)]; simp

theorem length_P5 : (P5 m).length = κ * (16 * D.K ^ 3) := by
  unfold P5; rw [length_flatMap_const _ _ _ (fun _ => length_adL' _)]; simp

theorem length_P6 : (P6 m).length = D.b * (16 * D.K ^ 3) := by
  unfold P6; exact (length_flatMap_const _ _ _ (fun _ => length_adL' _)).trans (by simp)

theorem mpkF_A0 {q : ℕ} (hq : q < 4 * D.K) : mpkF D m (oA0' D κ + q) = matF D m.A0 q := by
  have e : mpkList m = (P1 m ++ P2 m ++ P3 m) ++ matL m.A0 ++ (P5 m ++ P6 m ++ [m.d 0, m.d 1]) := by
    simp only [mpkList, P1, P2, P3, P5, P6, List.append_assoc]
  unfold mpkF lget matF lget
  rw [e, getD_mid 0 _ _ _ (by simp only [List.length_append, length_P1, length_P2, length_P3, oA0'])
    (by rw [length_matL']; exact hq)]

theorem mpkF_Ain (i : Fin κ) {q : ℕ} (hq : q < 16 * D.K ^ 3) :
    mpkF D m (oAin' D κ + i * (16 * D.K ^ 3) + q) = adF (m.Ain i) q := by
  have e : mpkList m = (P1 m ++ P2 m ++ P3 m ++ matL m.A0) ++ P5 m ++ (P6 m ++ [m.d 0, m.d 1]) := by
    simp only [mpkList, P1, P2, P3, P5, P6, List.append_assoc]
  unfold mpkF lget adF lget
  have hi := i.isLt
  rw [e, Nat.add_assoc, getD_mid 0 _ _ _ (by simp only [List.length_append, length_P1, length_P2,
    length_P3, length_matL', oAin', oA0']) (by rw [length_P5]; nlinarith)]
  exact getD_finRange_flatMap 0 _ (fun _ => length_adL' _) i hq

theorem mpkF_Aaut (t : Fin D.b) {q : ℕ} (hq : q < 16 * D.K ^ 3) :
    mpkF D m (oAaut' D κ + t * (16 * D.K ^ 3) + q) = adF (m.Aaut t) q := by
  have e : mpkList m = (P1 m ++ P2 m ++ P3 m ++ matL m.A0 ++ P5 m) ++ P6 m ++ [m.d 0, m.d 1] := by
    simp only [mpkList, P1, P2, P3, P5, P6, List.append_assoc]
  unfold mpkF lget adF lget
  have ht := t.isLt
  rw [e, Nat.add_assoc, getD_mid 0 _ _ _ (by simp only [List.length_append, length_P1, length_P2,
    length_P3, length_matL', length_P5, oAaut', oAin', oA0'])
    (by rw [length_P6]; nlinarith)]
  exact getD_finRange_flatMap 0 _ (fun _ => length_adL' _) t hq

theorem mpkF_H (t : Fin D.b) (s : Fin 2) {q : ℕ} (hq : q < 4 * D.K) :
    mpkF D m (oH' D + (2 * t + s) * (4 * D.K) + q) = matF D (m.H (t, s)) q := by
  have e : mpkList m = P1 m ++ P2 m ++ (P3 m ++ matL m.A0 ++ P5 m ++ P6 m ++ [m.d 0, m.d 1]) := by
    simp only [mpkList, P1, P2, P3, P5, P6, List.append_assoc]
  unfold mpkF lget matF lget
  have := t.isLt; have := s.isLt
  rw [e, Nat.add_assoc, getD_mid 0 _ _ _ (length_P1 m) (by rw [length_P2]; nlinarith)]
  unfold P2 jhs
  have := getD_pairs_flatMap (0 : Rg D) (A := D.b) (B := 2) (L := 4 * D.K) (fun k => matL (m.H k))
    (fun _ => length_matL' _) t s hq
  simpa [Nat.mul_comm 2 (t : ℕ)] using this

end MPK

end AdvancedCryptography.ExpLUT.Arch.KGA

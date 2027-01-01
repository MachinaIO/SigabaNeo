import PE.ExpLUT.RunLayout
import SigabaNeoStd.Encode.ListBlocks
import PE.ExpLUT.RunKeyGenDefs

/-!
# Part A of `keyGen`: indices of the buffers

The positions of the entries of matrices (`matF`), digit tensors (`adF`) and the public key
(`mpkF`) in the buffers, and the reindexing of sums over the gadget columns.
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch.KGA

open SigabaNeo.Encode
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Matrix
open AdvancedCryptography.ExpLUT.Arch

theorem getD_cols_flatMap {β : Type*} (d : β) {K L : ℕ} (g : Col K → List β)
    (hg : ∀ x, (g x).length = L) (x : Col K) {j : ℕ} (hj : j < L) :
    ((cols K).flatMap g).getD (colIdx x * L + j) d = (g x).getD j d :=
  getD_pairs_flatMap d g hg x.1 x.2 hj

theorem getD_cols_map {β : Type*} (d : β) {K : ℕ} (v : Col K → β) (x : Col K) :
    ((cols K).map v).getD (colIdx x) d = v x := by
  have := getD_cols_flatMap d (L := 1) (fun x => [v x]) (fun _ => rfl) x (j := 0) (by omega)
  rw [List.map_eq_flatMap]
  simpa using this

/-! ### Sums -/

theorem sum_range_cols {M : Type*} [AddCommMonoid M] {K : ℕ} (h : ℕ → M) :
    ∑ c ∈ Finset.range (2 * K), h c = ∑ x : Col K, h (colIdx x) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, two_mul, Finset.sum_range_add]
  simp only [colIdx, Fin.val_zero, Fin.val_one, Nat.zero_mul, Nat.zero_add, Nat.one_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => h i), Fin.sum_univ_eq_sum_range (fun i => h (K + i))]

/-! ### Matrices and tensors in buffers -/

variable {D : Dims}

/-- A digit tensor, as a function. -/
noncomputable def adF (Ad : Dig (setting D).τ → Matrix (Fin 2) (Col (setting D).τ) (Rg D)) : ℕ → Rg D :=
  lget D (adL Ad)

theorem length_inner (Ad : Dig (setting D).τ → Matrix (Fin 2) (Col (setting D).τ) (Rg D))
    (a' : Fin 2) (j : Col (setting D).τ) :
    ((cols (setting D).τ).flatMap fun ri => (cols (setting D).τ).map
      fun c => Ad (ri.1, j, ri.2) a' c).length = 2 * D.K * (2 * D.K) :=
  (length_flatMap_uniform _ (n := 2 * D.K) (fun ri => (List.length_map _).trans (length_cols _))).trans
    (by rw [length_cols]; rfl)

theorem length_mid (Ad : Dig (setting D).τ → Matrix (Fin 2) (Col (setting D).τ) (Rg D))
    (a' : Fin 2) :
    ((cols (setting D).τ).flatMap fun j => (cols (setting D).τ).flatMap fun ri =>
      (cols (setting D).τ).map fun c => Ad (ri.1, j, ri.2) a' c).length =
      2 * D.K * (2 * D.K * (2 * D.K)) :=
  (length_flatMap_uniform _ (fun j => length_inner Ad a' j)).trans (by rw [length_cols]; rfl)

theorem matF_idx (A : Matrix (Fin 2) (Col (setting D).τ) (Rg D)) (a : Fin 2) (x : Col D.K) :
    matF D A (a * (2 * D.K) + colIdx x) = A a x := by
  unfold matF lget matL
  exact (getD_fins_flatMap (f := fun a => rowL (A a)) (fun _ => length_rowL' _) 0 a (colIdx_lt x)).trans
    (getD_cols_map 0 (A a) x)

theorem adF_idx (Ad : Dig (setting D).τ → Matrix (Fin 2) (Col (setting D).τ) (Rg D)) (a : Fin 2)
    (j ri c : Col D.K) :
    adF Ad (((a * (2 * D.K) + colIdx j) * (2 * D.K) + colIdx ri) * (2 * D.K) + colIdx c) = Ad (ri.1, j, ri.2) a c := by
  unfold adF lget adL
  rw [show ((a * (2 * D.K) + colIdx j) * (2 * D.K) + colIdx ri) * (2 * D.K) + colIdx c =
      a * (2 * D.K * (2 * D.K * (2 * D.K))) + ((colIdx j * (2 * D.K) + colIdx ri) * (2 * D.K) + colIdx c) by ring]
  refine (getD_fins_flatMap (fun a' => length_mid Ad a') 0 a
    (by have := colIdx_lt j; have := colIdx_lt ri; have := colIdx_lt c; nlinarith)).trans ?_
  rw [show (colIdx j * (2 * D.K) + colIdx ri) * (2 * D.K) + colIdx c =
      colIdx j * (2 * D.K * (2 * D.K)) + (colIdx ri * (2 * D.K) + colIdx c) by ring]
  refine (getD_cols_flatMap 0 _ (fun j => length_inner Ad a j) j
    (by have := colIdx_lt ri; have := colIdx_lt c; nlinarith)).trans ?_
  refine (getD_cols_flatMap 0 _ (fun _ => (List.length_map _).trans (length_cols _)) ri (colIdx_lt c)).trans ?_
  exact getD_cols_map 0 _ c

/-! ### The public key in the buffer -/

section MPK

variable {κ : ℕ} (m : MPKt D κ)

theorem mpkF_A0 {q : ℕ} (hq : q < 4 * D.K) : mpkF D m (oA0 D κ + q) = matF D m.A0 q := by
  unfold mpkF lget matF lget
  rw [mpkList_eq, oA0, oa, oH]
  simp only [Nat.add_assoc]
  rw [getD_append_of (length_mpk_B m), getD_append_of (length_mpk_H m),
    getD_append_of (length_mpk_a m), List.getD_append _ _ _ _ (by rw [length_matL]; exact hq)]

theorem mpkF_Ain (i : Fin κ) {q : ℕ} (hq : q < 16 * D.K ^ 3) :
    mpkF D m (oAin D κ + i * (16 * D.K ^ 3) + q) = adF (m.Ain i) q := by
  unfold mpkF lget adF lget
  rw [mpkList_eq, oAin, oA0, oa, oH, ← AD_pow (D := D)]
  rw [← AD_pow (D := D)] at hq
  simp only [Nat.add_assoc]
  rw [getD_append_of (length_mpk_B m), getD_append_of (length_mpk_H m),
    getD_append_of (length_mpk_a m), getD_append_of (o := M4 D) (length_matL m.A0),
    List.getD_append _ _ _ _ (by rw [length_mpk_Ain]; exact mul_add_lt_mul i.isLt hq)]
  exact getD_fins_flatMap (f := fun t => adL (m.Ain t)) (fun _ => length_adL' _) 0 i hq

theorem mpkF_Aaut (t : Fin D.b) {q : ℕ} (hq : q < 16 * D.K ^ 3) :
    mpkF D m (oAaut D κ + t * (16 * D.K ^ 3) + q) = adF (m.Aaut t) q := by
  unfold mpkF lget adF lget
  rw [mpkList_eq, oAaut, oAin, oA0, oa, oH, ← AD_pow (D := D)]
  rw [← AD_pow (D := D)] at hq
  simp only [Nat.add_assoc]
  rw [getD_append_of (length_mpk_B m), getD_append_of (length_mpk_H m),
    getD_append_of (length_mpk_a m), getD_append_of (o := M4 D) (length_matL m.A0),
    getD_append_of (length_mpk_Ain m),
    List.getD_append _ _ _ _ (by rw [length_mpk_Aaut]; exact mul_add_lt_mul t.isLt hq)]
  exact getD_fins_flatMap (f := fun i => adL (m.Aaut i)) (fun _ => length_adL' _) 0 t hq

theorem mpkF_H (t : Fin D.b) (s : Fin 2) {q : ℕ} (hq : q < 4 * D.K) :
    mpkF D m (oH D + (2 * t + s) * (4 * D.K) + q) = matF D (m.H (t, s)) q := by
  unfold mpkF lget matF lget
  rw [mpkList_eq, oH, Nat.add_assoc, getD_append_of (length_mpk_B m), Nat.mul_comm 2 (t : ℕ),
    List.getD_append _ _ _ _ (by rw [length_mpk_H]; exact mul_add_lt_mul (jIdx_lt (D := D) (t, s)) hq)]
  exact getD_flatMap_jhs (f := fun k => matL (m.H k)) (fun _ => length_matL _) 0 (t, s) hq

end MPK

end AdvancedCryptography.ExpLUT.Arch.KGA

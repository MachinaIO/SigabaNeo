import SigabaNeoStd.Lattices.PKE.Regev.Reduction.Cost.Top
import SigabaNeoStd.Lattices.PKE.Regev.Reduction.Cost.Circuit

/-!
# The cost of the reduction

The reduction costs at most a polynomial in `κ` and the adversary's cost (`Red.costGoal`), of
degree `11` in the latter.

The proof bounds every constant of the reduction by one number `M`, linear in the adversary's
cost `T` with a coefficient polynomial in `κ` (`Red.bnd_consts`, `Red.M_le`). The work of the
reduction is the work of its setup, polynomial in `M` (`Red.work_setup`), and the work of the
transformed body of `A`, at most `P M` times the work of `A` (`Red.work_top`). Its description
is polynomial in `M` (`Red.descLen_rcircuit`).

The bounds read the machine of every operation only through `Impl.tight` and the requirement
`Ports.OpBound` on its declared cost expression (`Ports.ob_oConst` and the like, in
`SigabaNeoStd.Lattices.PKE.Regev.Reduction.Cost.Calls`).
-/

set_option linter.unusedSimpArgs false

namespace SigabaNeo.Lattices.PKE.Regev.Red

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.Ports SigabaNeo.Circuit.OracleXf SigabaNeo.Circuit.OracleXf.Cost

open SigabaNeo.Circuit SigabaNeo.Program
open Regev.Math (rows dim width matrixBits)

section Kappa

variable (κ : ℕ)

theorem width_le : width κ ≤ 26 * (κ + 1) := by
  have := size_le_self (κ + 1)
  simp only [width]; omega

theorem rows_le : rows κ ≤ 60 * (κ + 1) ^ 4 := by
  have hw := width_le κ
  have h1 : 1 ≤ (κ + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have h2 : (dim κ + 1) * width κ ≤ (2 * (κ + 1) ^ 3) * (26 * (κ + 1)) :=
    Nat.mul_le_mul (by simp only [dim]; omega) hw
  have h3 : (κ + 1) ≤ (κ + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
  have h4 : (2 * (κ + 1) ^ 3) * (26 * (κ + 1)) = 52 * (κ + 1) ^ 4 := by ring
  simp only [rows]; omega

/-- A power of `κ + 1` bounding every parameter of the scheme. -/
abbrev Y8 : ℕ := (κ + 1) ^ 8

theorem pow_le_Y8 {k : ℕ} (hk : k ≤ 8) : (κ + 1) ^ k ≤ Y8 κ :=
  Nat.pow_le_pow_right (by omega) hk

theorem mK_le : rows κ * width κ ≤ 1560 * Y8 κ := by
  have := Nat.mul_le_mul (rows_le κ) (width_le κ)
  have := pow_le_Y8 κ (k := 5) (by norm_num)
  have e : 60 * (κ + 1) ^ 4 * (26 * (κ + 1)) = 1560 * (κ + 1) ^ 5 := by ring
  omega

theorem nK_le : dim κ * width κ ≤ 26 * Y8 κ := by
  have := Nat.mul_le_mul (le_refl (dim κ)) (width_le κ)
  have := pow_le_Y8 κ (k := 4) (by norm_num)
  have e : dim κ * (26 * (κ + 1)) = 26 * (κ + 1) ^ 4 := by simp only [dim]; ring
  omega

theorem mn_le : rows κ * dim κ ≤ 60 * Y8 κ := by
  have := Nat.mul_le_mul (rows_le κ) (le_refl (dim κ))
  have := pow_le_Y8 κ (k := 7) (by norm_num)
  have e : 60 * (κ + 1) ^ 4 * dim κ = 60 * (κ + 1) ^ 7 := by simp only [dim]; ring
  omega

theorem V_le : matrixBits κ ≤ 1560 * Y8 κ := by
  have := Nat.mul_le_mul (Nat.mul_le_mul (rows_le κ) (le_refl (dim κ))) (width_le κ)
  have e : 60 * (κ + 1) ^ 4 * dim κ * (26 * (κ + 1)) = 1560 * (κ + 1) ^ 8 := by
    simp only [dim]; ring
  simp only [matrixBits, Y8]; omega

theorem Nx_le : instanceBound (rows κ) (dim κ) (width κ) ≤ 30000 * Y8 κ := by
  have h1 : rows κ + 1 ≤ 61 * (κ + 1) ^ 4 := by
    have := rows_le κ; have : 1 ≤ (κ + 1) ^ 4 := Nat.one_le_pow _ _ (by omega); omega
  have h2 : dim κ + 1 ≤ 2 * (κ + 1) ^ 3 := by
    have : 1 ≤ (κ + 1) ^ 3 := Nat.one_le_pow _ _ (by omega); simp only [dim]; omega
  have h3 : width κ + 2 ≤ 28 * (κ + 1) := by have := width_le κ; omega
  have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 8) h1) h2) h3
  have e : 8 * (61 * (κ + 1) ^ 4) * (2 * (κ + 1) ^ 3) * (28 * (κ + 1)) =
      27328 * (κ + 1) ^ 8 := by ring
  simp only [instanceBound, Y8]; omega

theorem kappa_le : κ + 1 ≤ Y8 κ := by
  have := pow_le_Y8 κ (k := 1) (by norm_num); simpa using this

end Kappa

section Consts

variable (κ : ℕ) (A : Program 5) (b : Bool)

/-- The bound on the constants of the reduction against `A`. -/
def Mb : ℕ :=
  let C := Red.consts κ A b
  C.W + C.Z + C.m * C.n + C.Nx + 2 * descLen A.circuit + 2

theorem descLen_le_cost : descLen A.circuit ≤ A.cost := by
  unfold Program.cost; omega

theorem bnd_consts : Bnd (Red.consts κ A b) (Mb κ A b) := by
  have := descLen_le_cost A
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp only [Mb, Red.consts, Consts.m, Consts.n, Consts.K, Consts.V, Consts.PK, Consts.CT,
    Consts.Lans, Consts.Nx, Consts.Z] <;> omega

theorem M_le : Mb κ A b + 1 ≤ 100000 * Y8 κ * (A.cost + 1) := by
  have := descLen_le_cost A
  have := mK_le κ; have := nK_le κ; have := mn_le κ; have := V_le κ; have := Nx_le κ
  have := kappa_le κ; have := rows_le κ; have := width_le κ
  have hm : rows κ ≤ 60 * Y8 κ := le_trans (rows_le κ) (by
    have := pow_le_Y8 κ (k := 4) (by norm_num); omega)
  have hn : dim κ ≤ Y8 κ := pow_le_Y8 κ (k := 3) (by norm_num)
  have hY : 1 ≤ Y8 κ := Nat.one_le_pow _ _ (by omega)
  have hT : A.cost ≤ Y8 κ * A.cost := Nat.le_mul_of_pos_left _ hY
  simp only [Mb, Red.consts, Consts.m, Consts.n, Consts.K, Consts.V, Consts.PK, Consts.CT,
    Consts.Lans, Consts.Nx, Consts.Z]
  generalize Y8 κ = Y at *
  generalize A.cost = T at *
  have e : 100000 * Y * (T + 1) = 100000 * (Y * T) + 100000 * Y := by ring
  rw [e]
  omega

end Consts

section Main

/-- The coefficient of the bound in `M` and the adversary's cost. -/
noncomputable def Kfin : ℕ := 300 * (Smax + 200) + 2048 * Cs + 1

theorem Kfin_eq : Kfin = 300 * (Smax + 200) + 2048 * Cs + 1 := rfl

theorem cost_rcircuit (κ : ℕ) (A : Program 5) (b : Bool) (a : Algorithm)
    (hA : A.circuit.algorithm? A.alg = some a) :
    (⟨rcircuit (Red.consts κ A b) A.circuit A.κ a, "main", A.κ⟩ : Program).cost ≤
      Kfin * ((Mb κ A b + 1) ^ 10 * (A.cost + 1)) := by
  have ha : a ∈ A.circuit.algorithms := List.mem_of_find?_eq_some hA
  have hcA := A.cost_eq hA
  have hwT := A.exactWork_le_cost hA
  have hM := bnd_consts κ A b
  have hDT := descLen_le_cost A
  have hD2 : 2 * descLen A.circuit + 2 ≤ Mb κ A b := by simp only [Mb]; omega
  have hTM : A.cost ≤ Mb κ A b := by
    simp only [Mb, Red.consts]; omega
  have hwM : exactWork A.circuit A.κ (A.circuit.body a) (A.circuit.sizeEnv A.κ) ≤ Mb κ A b := by
    omega
  have hins : a.inputs.length ≤ Mb κ A b := by
    have h1 := alT_le A.circuit a ha
    have h2 := strs_count (a.inputs ++ a.outputs)
    simp only [alT, List.length_append] at h1 h2; omega
  have halg : (rcircuit (Red.consts κ A b) A.circuit A.κ a).algorithm? "main" =
      some (mainAlg (Red.consts κ A b) A.circuit A.κ a) := by
    simp [Implementation.algorithm?, rcircuit, mainAlg]
  have hs : (rcircuit (Red.consts κ A b) A.circuit A.κ a).sizeEnv A.κ = A.circuit.sizeEnv A.κ := rfl
  have hS := work_setup (Red.consts κ A b) A.circuit A.κ a (Mb κ A b) (jv A.circuit) hM A.κ
    (A.circuit.sizeEnv A.κ) a.inputs hins
    (fun b' hb' => (Program.inputBits_bound A.circuit A.κ hb').trans (by omega))
  have hW := work_top (Red.consts κ A b) A.circuit A.κ a (Mb κ A b) (descLen A.circuit) hM
    (by omega) A.κ (A.circuit.body a) (A.circuit.sizeEnv A.κ) (inv_body A.circuit ha) hwM
  have hR := descLen_rcircuit (Red.consts κ A b) A.circuit A.κ a (Mb κ A b) hM hD2 ha
  have hIn : Program.inputBits (rcircuit (Red.consts κ A b) A.circuit A.κ a) A.κ
      (mainAlg (Red.consts κ A b) A.circuit A.κ a).inputs + 1 ≤ Mb κ A b := by
    let C := Red.consts κ A b
    change C.Nx * 1 + (1 * C.W + 0) + 1 ≤ Mb κ A b
    simp only [C, Mb, Nat.one_mul, Nat.mul_one]
    omega
  rw [Program.cost_eq _ halg]
  simp only [hs]
  rw [body_rcircuit _ _ _ _ ha, work_seq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  replace hW : exactWork (rcircuit (Red.consts κ A b) A.circuit A.κ a) A.κ
      (top A.circuit (handle (Red.consts κ A b) (jv A.circuit)) (A.circuit.body a))
      (A.circuit.sizeEnv A.κ) ≤ P (Mb κ A b) *
        exactWork A.circuit A.κ (A.circuit.body a) (A.circuit.sizeEnv A.κ) := hW
  generalize Program.inputBits (rcircuit _ _ _ _) _ _ = inBits at hIn ⊢
  generalize exactWork A.circuit A.κ (A.circuit.body a) (A.circuit.sizeEnv A.κ) = w at *
  generalize A.cost = T at *
  generalize Mb κ A b = M at *
  simp only [P] at hW
  generalize descLen (rcircuit _ _ _ _) = dR at hR ⊢
  generalize exactWork (rcircuit _ _ _ _) _ (setup _ _ _ _) _ = ws at hS ⊢
  generalize exactWork (rcircuit _ _ _ _) _ (top _ _ _) _ = wt at hW ⊢
  clear hM hA ha halg hs hcA hDT hD2 hins
  have hKe := Kfin_eq
  generalize Smax = S at hR hKe
  generalize Cs = c at hS hW hKe
  rw [hKe]
  have hX : 1 ≤ M + 1 := by omega
  have p35 : (M + 1) ^ 3 ≤ (M + 1) ^ 10 := Nat.pow_le_pow_right hX (by norm_num)
  have hZ : (M + 1) ^ 10 ≤ (M + 1) ^ 10 * (T + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h1 : M + 1 ≤ (M + 1) ^ 10 := Nat.le_self_pow (by decide) _
  have a1 : 300 * (S + 200) * (M + 1) ^ 3 ≤ 300 * (S + 200) * ((M + 1) ^ 10 * (T + 1)) :=
    Nat.mul_le_mul_left _ (le_trans p35 hZ)
  have a2 : (2 * M + 14) * (2 * (M + 1) * (c * (16 * (M + 1) ^ 8))) ≤
      448 * c * ((M + 1) ^ 10 * (T + 1)) := by
    have : (2 * M + 14) * (2 * (M + 1) * (c * (16 * (M + 1) ^ 8))) ≤
        (14 * (M + 1)) * (2 * (M + 1) * (c * (16 * (M + 1) ^ 8))) :=
      Nat.mul_le_mul_right _ (by omega)
    have e : (14 * (M + 1)) * (2 * (M + 1) * (c * (16 * (M + 1) ^ 8))) =
        448 * c * (M + 1) ^ 10 := by ring
    have := Nat.mul_le_mul_left (448 * c) hZ
    omega
  have a3 : 100 * ((M + 1) * (c * (16 * (M + 1) ^ 8))) * w ≤
      1600 * c * ((M + 1) ^ 10 * (T + 1)) := by
    have e : 100 * ((M + 1) * (c * (16 * (M + 1) ^ 8))) * w =
        1600 * c * ((M + 1) ^ 9 * w) := by ring
    have : (M + 1) ^ 9 * w ≤ (M + 1) ^ 10 * (T + 1) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right hX (by norm_num)) (by omega)
    rw [e]; exact Nat.mul_le_mul_left _ this
  have e : (300 * (S + 200) + 2048 * c + 1) * ((M + 1) ^ 10 * (T + 1)) =
      300 * (S + 200) * ((M + 1) ^ 10 * (T + 1)) + 448 * c * ((M + 1) ^ 10 * (T + 1)) +
      1600 * c * ((M + 1) ^ 10 * (T + 1)) + (M + 1) ^ 10 * (T + 1) := by ring
  rw [e]
  omega

/-- The empty program of the degenerate branches of `reduction` costs `1`. -/
theorem cost_empty : (⟨{ name := "empty", buffers := [], algorithms := [] }, "main", 0⟩ :
    Program).cost = 1 := by
  simp [Program.cost, descLen, Implementation.algorithm?]

theorem costGoal : CostGoal := by
  refine ⟨Kfin * 100000000000000000000000000000000000000000000000000, 80, 11, by norm_num, fun κ A b => ?_⟩
  have hK : 1 ≤ Kfin := Nat.le_add_left _ _
  have hpos : 1 ≤ Kfin * 100000000000000000000000000000000000000000000000000 * (κ + 1) ^ 80 * (A.cost + 1) ^ 11 := by
    have h40 := Nat.one_le_pow 80 (κ + 1) (by omega)
    have h6 := Nat.one_le_pow 11 (A.cost + 1) (by omega)
    have hc : 1 ≤ Kfin * 100000000000000000000000000000000000000000000000000 := Nat.mul_pos hK (by norm_num)
    calc 1 = 1 * 1 * 1 := rfl
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul hc h40) h6
  unfold reduction
  rcases hA : A.circuit.algorithm? A.alg with _ | a
  · simp only; rw [cost_empty]; exact hpos
  · simp only
    split_ifs
    · refine le_trans (cost_rcircuit κ A b a hA) ?_
      have hM := M_le κ A b
      have h5 : (Mb κ A b + 1) ^ 10 ≤ (100000 * Y8 κ * (A.cost + 1)) ^ 10 := Nat.pow_le_pow_left hM 10
      have e : (100000 * Y8 κ * (A.cost + 1)) ^ 10 * (A.cost + 1) =
          100000000000000000000000000000000000000000000000000 * (κ + 1) ^ 80 * (A.cost + 1) ^ 11 := by simp only [Y8]; ring
      calc Kfin * ((Mb κ A b + 1) ^ 10 * (A.cost + 1))
          ≤ Kfin * ((100000 * Y8 κ * (A.cost + 1)) ^ 10 * (A.cost + 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h5)
        _ = Kfin * 100000000000000000000000000000000000000000000000000 * (κ + 1) ^ 80 * (A.cost + 1) ^ 11 := by rw [e]; ring
    · rw [cost_empty]; exact hpos

end Main

end SigabaNeo.Lattices.PKE.Regev.Red

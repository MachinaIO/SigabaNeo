import SigabaNeoStd.Probability.Enumeration
import PE.ExpLUT.Spec
import SigabaNeoStd.Circuit.RingOps.Sampling

/-! # Sampling and enumeration of the ExpLUT ports -/

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo.Encode

open SigabaNeo.Probability SigabaNeo.Circuit.RingOps
open Cslib Cslib.Probability Dim SigabaNeo.Lattices

variable (D : Dims)

/-- **The elements `SampleU` writes**: the coefficients of `n` ring elements `unifRing`. -/
theorem sampleCoefs_unif (n : ℕ) (cs : List Bool) :
    sampleCoefs D.N D.K n D.K (uCoef D.K) cs =
      ((List.range n).map fun r => Samplers.unifRing D (Samplers.block (D.N * D.K) cs r)).flatMap
        (coefsOf D) :=
  (sampleCoefs_eq D.N D.K n D.K (uCoef D.K) cs).trans (rlist_eq D n _)

/-- **The law of `n` ring elements `unifRing`**, from `n N K` coins. -/
theorem coins_unifRings (n : ℕ) :
    (Samplers.coins (n * (D.N * D.K))).map
        (fun cs => (List.range n).map fun r => Samplers.unifRing D (Samplers.block (D.N * D.K) cs r)) =
      (PMF.pi fun _ : Fin n => Samplers.unifRingLaw D).map List.ofFn :=
  coins_map_list n _ (Samplers.unifRing D)

/-! ### Enumerations of the index types of a ciphertext -/

theorem cols_eq (τ : ℕ) : cols τ = fins 2 ×ˢ fins τ := by
  rw [cols, flatMap_product]
  simp

theorem jhs_eq : jhs D = fins D.b ×ˢ fins 2 := by
  rw [jhs, flatMap_product]
  simp

/-- The gadget columns. -/
abbrev enumCols (τ : ℕ) : Enum (Col τ) :=
  ⟨cols τ, by rw [cols_eq]; exact ((Enum.fin 2).prod (Enum.fin τ)).nodup,
    fun x => by rw [cols_eq]; exact ((Enum.fin 2).prod (Enum.fin τ)).complete x⟩

/-- The columns of `B`. -/
noncomputable abbrev enumBcols : Enum (BCol (Wb D) (setting D).τ) :=
  ⟨bcols D, ((Enum.fin D.mb).sum (Enum.fin (setting D).τ)).nodup,
    ((Enum.fin D.mb).sum (Enum.fin (setting D).τ)).complete⟩

/-- The helpers. -/
abbrev enumJhs : Enum (Jh D) :=
  ⟨jhs D, by rw [jhs_eq]; exact ((Enum.fin D.b).prod (Enum.fin 2)).nodup,
    fun x => by rw [jhs_eq]; exact ((Enum.fin D.b).prod (Enum.fin 2)).complete x⟩

/-- The digit indices `(r, j, i)`, in the order of `cdL`: `j` slowest, then `(r, i)`. -/
abbrev enumDig (τ : ℕ) : Enum (Dig τ) :=
  ((enumCols τ).prod (enumCols τ)).map (fun p => (p.2.1, p.1, p.2.2))
    (by rintro ⟨j, r, i⟩ ⟨j', r', i'⟩ h; simp_all)
    (by rintro ⟨r, j, i⟩; exact ⟨(j, r, i), rfl⟩)

theorem cdL_eq (cd : Dig (setting D).τ → Col (setting D).τ → Rg D) :
    cdL cd = ((enumDig (setting D).τ).list ×ˢ cols (setting D).τ).map fun p => cd p.1 p.2 := by
  rw [← flatMap_product]
  simp +instances only [cdL, enumDig, Enum.map, Enum.prod, enumCols]
  rw [List.flatMap_map, product_eq_flatMap, List.flatMap_assoc]
  simp only [List.flatMap_map]

end AdvancedCryptography.ExpLUT.Arch

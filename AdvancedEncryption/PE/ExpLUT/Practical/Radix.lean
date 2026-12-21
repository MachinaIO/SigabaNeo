import PE.ExpLUT.Practical.Schedule
import SigabaNeoStd.Lattices.Automorphism.Basis

/-! Radix paths in the order used by Compact.branch. -/
namespace AdvancedEncryption.ExpLUT.Practical.Radix
open SigabaNeo.Lattices

variable (p : Params)

abbrev Path := Fin p.r → Fin p.B

def exponent (d : Path p) := ∑ j, (d j).val * p.B ^ j.val

theorem length_switches :
    p.switchingExponents.length = (p.B - 1) * p.r := by
  simp [Params.switchingExponents, List.length_flatMap, Nat.mul_comm]

theorem switch_mem (d : Path p) (j : Fin p.r) (h : (d j).val ≠ 0) :
    (d j).val * p.B ^ j.val ∈ p.switchingExponents := by
  apply List.mem_flatMap.mpr
  refine ⟨j.val, List.mem_range.mpr j.isLt, List.mem_map.mpr ?_⟩
  exact ⟨(d j).val - 1, List.mem_range.mpr (by have := (d j).isLt; omega),
    by rw [Nat.sub_add_cancel (by omega)]⟩

def digits (h : p.W = p.B ^ p.r) (e : Fin p.W) : Path p :=
  finFunctionFinEquiv.symm (Fin.cast h e)

theorem digit_eq (h : p.W = p.B ^ p.r) (e : Fin p.W) (j : Fin p.r) :
    (digits p h e j).val = e.val / p.B ^ j.val % p.B := rfl

theorem unique_path (h : p.W = p.B ^ p.r) (e : Fin p.W) :
    ∃! d : Path p, exponent p d = e.val := by
  refine ⟨digits p h e, ?_, fun d hd ↦ ?_⟩
  · exact congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply (Fin.cast h e))
  · exact finFunctionFinEquiv.injective
      ((Fin.ext hd : finFunctionFinEquiv d = Fin.cast h e).trans
        (finFunctionFinEquiv.apply_symm_apply _).symm)

def composed (d : Path p) : ZMod (2*p.n) :=
  ∏ j, (p.generator : ZMod (2*p.n)) ^ ((d j).val * p.B ^ j.val)

theorem composed_eq (d : Path p) :
    composed p d = (p.generator : ZMod (2*p.n)) ^ exponent p d :=
  Finset.prod_pow_eq_pow_sum _ _ _

theorem order (ok : p.AlgOK) :
    orderOf (p.generator : ZMod (2*p.n)) = p.W := by
  obtain ⟨⟨a, ha⟩, _, _, _, _, _, _, _, _, _, _, _, _, _, hd, _⟩ := ok
  have hw : p.W ∣ 2^a := ha ▸ (dvd_mul_left p.W 2).trans hd
  obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hw
  unfold Params.generator
  rw [hb]
  exact orderOf_gGen (by rw [← hb]; exact hd) (by rw [ha]; positivity)

/-- Products of enabled switches enumerate the subgroup without collisions. -/
theorem unique_group_path (ok : p.AlgOK) (e : Fin p.W) :
    ∃! d : Path p, composed p d = (Compact.group p e : ZMod (2*p.n)) := by
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, hw, _⟩ := ok
  have he : (Compact.group p e : ZMod (2*p.n)) =
      (p.generator : ZMod (2*p.n)) ^ e.val := by
    simp [Compact.group]
  have iffPath (d : Path p) :
      composed p d = (Compact.group p e : ZMod (2*p.n)) ↔ exponent p d = e.val := by
    rw [he, composed_eq]
    refine ⟨fun h ↦ pow_injOn_Iio_orderOf ?_ ?_ h, fun h ↦ by rw [h]⟩
    · rw [Set.mem_Iio, order p ok, hw]
      exact (finFunctionFinEquiv d).isLt
    · rw [Set.mem_Iio, order p ok]
      exact e.isLt
  simp_rw [iffPath]
  exact unique_path p hw e

end AdvancedEncryption.ExpLUT.Practical.Radix

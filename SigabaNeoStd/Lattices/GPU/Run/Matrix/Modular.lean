import SigabaNeoStd.Lattices.GPU.Run.Table
import SigabaNeoStd.GPU.PTX.Words

/-! Mathematical values of the table instructions on canonical residues. -/
namespace SigabaNeo.Lattices.GPU.Matrix
open PtxSym

variable {x y q : UInt64}

theorem add_mod (hQ : 2*q.toNat ≤ 2^64) (hx : x.toNat < q.toNat) (hy : y.toNat < q.toNat) :
    (add q x y).toNat = (x.toNat+y.toNat) % q.toNat := by
  have h := modAddWord_eq hQ hx hy
  simp only [UInt64.ofNat_toNat] at h
  exact (congrArg UInt64.toNat h).trans (toNat_ofNat_lt ((Nat.mod_lt _ (by omega)).trans q.toNat_lt))

theorem sub_mod (hQ : 2*q.toNat ≤ 2^64) (hx : x.toNat < q.toNat) (hy : y.toNat < q.toNat) :
    (sub q x y).toNat = (x.toNat+q.toNat-y.toNat) % q.toNat := by
  have h := modSubWord_eq hQ hx hy
  simp only [UInt64.ofNat_toNat] at h
  exact (congrArg UInt64.toNat h).trans (toNat_ofNat_lt ((Nat.mod_lt _ (by omega)).trans q.toNat_lt))

theorem neg_mod (hx : x.toNat < q.toNat) :
    (neg q x).toNat = (q.toNat-x.toNat) % q.toNat := by
  by_cases hz : x = 0
  · simp [neg, hz]
  have : x.toNat ≠ 0 := fun e => hz (UInt64.toNat_inj.mp e)
  rw [neg, ite_eq_right hz, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hx.le),
    Nat.mod_eq_of_lt (by omega)]

end SigabaNeo.Lattices.GPU.Matrix

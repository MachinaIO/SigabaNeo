import SigabaNeoStd.GPU.CoinTape
import CslibFrontier.Probability.PMF.Uniform

namespace SigabaNeo.Hardware
open Fixed Cslib

/-- The low bits of a uniform tape stay uniform, even if the unused part
of the final byte has positive length. -/
theorem prefix_law {m n : ℕ} (le : m ≤ n) :
    Fixed.law n (fun r => ((BitVec.ofFin r).extractLsb' 0 m).toFin) =
      Probability.PMF.uniformOfFintype (Tape m) := by
  let e : (Tape (n-m) × Tape m) ≃ Tape n :=
    finProdFinEquiv.trans (finCongr (by rw [← pow_add,Nat.sub_add_cancel le]))
  rw [Fixed.law, ← Probability.PMF.uniformOfFintype_map_equiv e, PMF.map_comp]
  refine Eq.trans ?_ (Probability.PMF.uniformOfFintype_prod_map_snd (α := Tape (n-m)))
  apply congrArg (fun f => (Probability.PMF.uniformOfFintype (Tape (n-m) × Tape m)).map f)
  funext r
  apply Fin.ext
  change ((BitVec.ofFin (e r)).extractLsb' 0 m).toNat = r.2.val
  have h : (e r).val = r.2.val + 2^m*r.1.val := finProdFinEquiv_apply_val r
  rw [BitVec.extractLsb'_toNat,Nat.shiftRight_zero,BitVec.toNat_ofFin,h,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt r.2.isLt]

end SigabaNeo.Hardware

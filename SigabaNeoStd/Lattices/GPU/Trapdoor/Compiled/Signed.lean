import SigabaNeoStd.GPU.PTX.Block.Integer

/-!
# Lifting a signed 64-bit coefficient to a public CRT limb

This includes the minimum signed value, a modulus above the signed range
and a negative multiple of the modulus.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Signed

open PtxSym.Block.Scalar.IntOp Lachesis

def magnitude (x : ℕ) := if x < 2^63 then x else 2^64-x

def residue (p x : ℕ) :=
  let r := magnitude x % p
  if 2^63 ≤ x ∧ r ≠ 0 then p-r else r

def absolute (x : ℕ) :=
  let neg := ofInt 64 (-(x:ℤ))
  if Cmp.gt.on 64 true neg x then neg%2^64 else x%2^64

def correctSign (x p r : ℕ) :=
  let nz := bit (Cmp.ne.on 64 true r 0)
  let neg := bit (Cmp.lt.on 64 true x 0)
  if ((neg &&& nz)%2) = 0 then r else ofInt 64 ((p:ℤ)-r)

variable {x p : ℕ}

theorem magnitude_lt (hx : x < 2^64) : magnitude x < 2^64 := by
  unfold magnitude
  split <;> omega

theorem absolute_eq (hx : x < 2^64) : absolute x = magnitude x := by
  by_cases zero : x = 0
  · subst x; rfl
  have neg : ofInt 64 (-(x:ℤ)) = 2^64-x := by unfold ofInt; omega
  have hy : 2^64-x < 2^64 := by omega
  simp only [absolute,Cmp.on,ite_true,Cmp.test,decide_eq_true_eq,toInt,neg,
    Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy,magnitude]
  split <;> split <;> split <;> omega

theorem correctSign_eq (hx : x < 2^64) (hp : 0 < p) (hp' : p < 2^64) :
    correctSign x p (magnitude x%p) = residue p x := by
  generalize ha : magnitude x%p = r
  have hr : r < p := ha ▸ Nat.mod_lt _ hp
  have hn : Cmp.lt.on 64 true x 0 = true ↔ 2^63 ≤ x := by
    simp only [Cmp.on,ite_true,Cmp.test,decide_eq_true_eq,toInt,Nat.mod_eq_of_lt hx]
    split_ifs <;> omega
  have hz : Cmp.ne.on 64 true r 0 = true ↔ r ≠ 0 := by
    simp only [Cmp.on,ite_true,Cmp.test,bne_iff_ne,toInt,Nat.mod_eq_of_lt (hr.trans hp')]
    split_ifs <;> omega
  have sub : ofInt 64 ((p:ℤ)-r) = p-r := by unfold ofInt; omega
  by_cases neg : 2^63 ≤ x <;> by_cases nz : r = 0 <;>
    simp only [correctSign,bit,hn,hz,residue,ha,neg,ne_eq,nz,not_true_eq_false,not_false_eq_true,sub,ite_true,ite_false,
      and_self,false_and,true_and] <;> rfl

theorem residue_eq (hx : x < 2^64) (hp : 0 < p) :
    residue p x = (toInt 64 x % (p:ℤ)).toNat := by
  by_cases pos : x < 2^63
  · simp only [residue,magnitude,toInt,Nat.mod_eq_of_lt hx,show 64-1=63 by decide,
      pos,not_le.mpr pos,ite_true,ite_false,false_and,← Int.natCast_emod,Int.toNat_natCast]
  · simp only [residue,magnitude,toInt,Nat.mod_eq_of_lt hx,show 64-1=63 by decide,pos,ite_false]
    rw [show (x:ℤ)-2^64 = -↑((2:ℕ)^64-x) by omega,Int.neg_emod]
    let a := 2^64-x
    have eq : (p:ℤ) ∣ (a:ℤ) ↔ a%p = 0 := by rw [Int.natCast_dvd_natCast,Nat.dvd_iff_mod_eq_zero]
    have := Nat.mod_lt a hp
    change (if 2^63 ≤ x ∧ a%p ≠ 0 then p-a%p else a%p) =
      (if (p:ℤ) ∣ (a:ℤ) then (0:ℤ) else ↑(p:ℤ).natAbs - (a:ℤ)%(p:ℤ)).toNat
    simp only [eq,← Int.natCast_emod,Int.natAbs_natCast]
    split_ifs <;> omega

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Signed

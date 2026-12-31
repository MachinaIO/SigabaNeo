import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Descent

/-!
# Lifting one residual coefficient

The center numerator is the negative canonical residue. Its accepted
lift starts the ordinary descent, including when the core has one digit.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open SigabaNeo.Fixed.Unsigned (Context Word U64 Flag)
open PtxSym Transform SigabaNeo.Lattices.Trapdoor.MP12 Stream Geometric Lanes

variable {C : Context} {r : C.Input} {N b n i k m : ℕ} {u : Cursor} {α : Type}

def widenResidue (v : U64 C) := v.slice 0 128

theorem widenResidue_eq {v : U64 C} {x : ZMod 2013265921} (h : Holds r v x) :
    (widenResidue v).bits r = BitVec.ofInt 128 (x.val:ℤ) := by
  apply BitVec.eq_of_toNat_eq
  rw [widenResidue, slice_nat, h.bits, BitVec.toNat_ofNat, BitVec.ofInt_natCast,
    BitVec.toNat_ofNat, pow_zero, Nat.div_one, Nat.mod_eq_of_lt (x.val_lt.trans (by decide :
      2013265921 < 2^64))]

theorem Holds.transport {v : U64 C} {x : ZMod i} (h : Holds r v x)
    {D : Context} {s : D.Input} {y : U64 D} (hy : y.bits s = v.bits r) : Holds s y x :=
  (congrArg UInt64.ofBitVec hy).trans h

def liftNext (b n N : ℕ) (v : U64 C) (a : Word C (65*N)) : Result C (n+1) :=
  let t := (Word.constant 128 0).sub (widenResidue v)
  continueWith (seek (liftHalf b n) (liftShape b n) N t a) v fun x j w ↦
    let z := timesLow (.constant 128 2013265921) j (by decide)
    descend b N n ((widenResidue x).add z) w

variable (pr : Radix 2013265921 b n (Profile.G b) 0)

noncomputable def lifting (v : ZMod 2013265921) (f : ZV (n+1) → α) :
    Script (1/2^18) (columnStep b n) (liftPlan pr v f) :=
  .step (slot (Source.lift pr v) (lift_scale pr) (Double.PTX.lift_supported pr v)
    (le_max_right _ _)) fun j ↦ descendingScript pr n le_rfl (Radix.liftTarget v j) f

theorem liftNext_eq {v : U64 C} {x : ZMod 2013265921} {a : Word C (65*N)}
    (hv : Holds r v x) (ha : OnTape (a.bits r) u) (f : ZV (n+1) → α) :
    Stores r (liftNext b n N v a) f (u.run (lifting pr x f)) := by
  have ht : ((Word.constant 128 0).sub (widenResidue v)).bits r =
      BitVec.ofInt 128 (-(x.val:ℤ)) := by
    rw [Word.bits_sub, Word.bits_constant, widenResidue_eq hv, BitVec.ofInt_neg, BitVec.zero_sub]
  have h := seek_eq (lift_scale pr) (lift_ready pr x) (le_max_right _ _)
    (fun j ↦ descendingScript pr n le_rfl (Radix.liftTarget x j) f)
    ht ha N (ha.length rfl)
  apply h.resume
  intro D s y j w z c hy hj hw hz
  let p := lift_scale pr
  let := p.ne
  have hr := lift_range (b := b) (n := n) pr.g_pos x z
    ((proposal_support hz).trans (by gcongr; exact p.lower))
  refine descend_eq pr n le_rfl f hw ?_ hr
  rw [Word.bits_add, widenResidue_eq (hv.transport hy), timesLow_eq, Word.bits_constant,
    hj, Radix.liftTarget, BitVec.ofInt_add, BitVec.ofInt_mul, BitVec.ofInt_natCast,
    BitVec.ofInt_natCast]

end SigabaNeo.Lattices.GPU.Trapdoor.Gates

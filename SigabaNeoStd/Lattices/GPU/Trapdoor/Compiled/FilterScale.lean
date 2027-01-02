import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.FilterSite

/-! # Scaling and comparing the two floating bounds -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Screen

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Double SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX
open Lachesis.Float

set_option maxRecDepth 32000
set_option maxHeartbeats 6100000


variable {T : Type} {P : Machine T} {t : T} {a : Site} {p : PrefixBits}
  {l h b v z : ℕ} {M N : Mem}


theorem cvtPrefix (p : PrefixBits) : (toDouble 32).unspec [p.val] = none :=
  cvt_defined (cvt_eq (p.isLt.trans (by decide)) (p.isLt.trans (by decide)))

theorem cvtNext (p : PrefixBits) : (toDouble 32).unspec [next p.val] = none := by
  have small : next p.val < 2^32 := Nat.mod_lt _ (by decide)
  exact cvt_defined (cvt_eq small (small.trans (by decide)))

def rejected (l h b : ℕ) (p : PrefixBits) :=
  PTX.le (scaledAt b (sq l h 14).2) (cvt 32 p.val)

def detected (l h b : ℕ) (p : PrefixBits) :=
  PTX.gt (scaledAt b (sq l h 14).1) (cvt 32 (next p.val))

theorem decision (x y : ℕ) :
    AluOp.apply .selp [1,2,PTX.gt x y] =
      code (if PTX.gt x y = 1 then some true else none) := by
  by_cases e : PTX.gt x y = 1
  · rw [e];rfl
  · rw [show PTX.gt x y = 0 from fsetp_bit _ _ _ e];rfl

theorem zero : cvt 64 (factor 0) = 4724276009111650304 :=
  (congrArg (cvt 64) (factor_eq (by decide : 0 ≤ 16))).trans factorZero

theorem upperZero (d : Defined l h 0) :
    (PTX.alu .mul .rn).unspec [(sq l h 14).2,4724276009111650304] = none := by
  rw [← zero]; exact d.upper.defined

theorem jumpZero :
    taken (PTX.le ((PTX.alu .mul .rn).apply [(sq l h 14).2,4724276009111650304]) (cvt 32 p.val)) =
      decide (rejected l h 0 p = 1) := by
  rw [← zero]; exact flag_test ..

theorem lowerZero (d : Defined l h 0) :
    (PTX.alu .mul .rn).unspec [(sq l h 14).1,4724276009111650304] = none := by
  rw [← zero]; exact d.lower.defined

theorem decisionZero :
    AluOp.apply .selp [1,2,PTX.gt ((PTX.alu .mul .rn).apply
      [(sq l h 14).1,4724276009111650304]) (cvt 32 (next p.val))] =
      code (if detected l h 0 p = 1 then some true else none) := by
  rw [← zero]
  exact decision ..

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Screen

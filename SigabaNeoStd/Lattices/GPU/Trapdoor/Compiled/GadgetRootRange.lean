import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetStep

/-! # Signed 128-bit guard for the remaining root coefficient -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape DoubleWord TripleWord

set_option maxRecDepth 42000
set_option maxHeartbeats 5100000


namespace Root
variable {p : Plan} {u v : p.Id} {k i j n x y pos : ℕ} {a : Draw p} {b : Stage p}
  {heap : List Alloc} {tape : WordTape} {M N : Mem} {l : Loc} {R W : WriteSet}
  {s z : Thread}


def below (a b : DoubleWord.Pair) :=
  taken (flag (flags (ltU 64 a.1 b.1) (bit (Cmp.lt.on 64 true a.2 b.2)) (same a.2 b.2)))

private theorem flag_bits (lo hi e : Bool) :
    taken (flag (flags (bit lo) (bit hi) (bit e))) = if e then lo else hi := by
  cases lo <;> cases hi <;> cases e <;> rfl

private theorem signed_split (hx : x < 2^128) :
    Lachesis.toInt 128 x = Lachesis.toInt 64 (x/2^64)*2^64 + ↑(x%2^64:ℕ) := by
  have h : x/2^64 < 2^64 := hi_lt hx
  simp only [Lachesis.toInt,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt h]
  split_ifs <;> omega

private theorem lexicographic (a b : ℤ) (hx : x < 2^64) (hy : y < 2^64) :
    (if decide (a = b) then decide (x < y) else decide (a < b)) =
      decide (a*2^64+x < b*2^64+y) := by
  by_cases same : a = b
  · rw [decide_eq_true same,ite_eq_left rfl]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq];omega
  · rw [decide_eq_false same,ite_eq_right (by decide)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq];omega

theorem below_eq (hx : x < 2^128) (hy : y < 2^128) :
    below (limbs x) (limbs y) = decide (Lachesis.toInt 128 x < Lachesis.toInt 128 y) := by
  have eq : same (limbs x).2 (limbs y).2 =
      bit (decide (Lachesis.toInt 64 (x/2^64) = Lachesis.toInt 64 (y/2^64))) := by
    change bit (Lachesis.toInt 64 (x/2^64) == Lachesis.toInt 64 (y/2^64)) = _
    apply congrArg bit
    rw [Bool.eq_iff_iff];simp
  rw [below,ltU_eq (lo_lt _) (lo_lt _),eq,flag_bits,signed_split hx,signed_split hy]
  exact lexicographic _ _ (lo_lt _) (lo_lt _)

def radius (p : Plan) := (p.s.g <<< 6)%2^64

theorem radius_eq (h : p.Valid) : radius p = p.radius := by
  rw [radius,Nat.shiftLeft_eq,Nat.mul_comm]
  exact Nat.mod_eq_of_lt (h.radius_lt.trans (by decide : 2^42 < 2^64))

theorem under (h : p.Valid) (hx : x < 2^128) :
    below (limbs x) (diff (0,0) (radius p,0)) =
      decide (Lachesis.toInt 128 x < -(p.radius:ℤ)) := by
  have fit := h.radius_lt
  have z : ((0,0) : DoubleWord.Pair) = limbs 0 := rfl
  rw [z,radius_eq h,scalar_pair (fit.trans (by decide)),diff_wrap (by decide)
    (fit.trans (by decide)),below_eq (y:=(0+DoubleWord.base*DoubleWord.base-p.radius)%(DoubleWord.base*DoubleWord.base)) hx (Nat.mod_lt _ (by decide))]
  have n : Lachesis.toInt 128 ((0+DoubleWord.base*DoubleWord.base-p.radius)%
      (DoubleWord.base*DoubleWord.base)) = -(p.radius:ℤ) := by
    unfold Lachesis.toInt DoubleWord.base;split <;> omega
  rw [n]

theorem above (h : p.Valid) (hx : x < 2^128) :
    below (radius p,0) (limbs x) =
      decide ((p.radius:ℤ) < Lachesis.toInt 128 x) := by
  have fit := h.radius_lt
  rw [radius_eq h,scalar_pair (fit.trans (by decide)),below_eq (fit.trans (by decide)) hx]
  have n : Lachesis.toInt 128 p.radius = p.radius := by
    unfold Lachesis.toInt;split <;> omega
  rw [n]

end Root

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

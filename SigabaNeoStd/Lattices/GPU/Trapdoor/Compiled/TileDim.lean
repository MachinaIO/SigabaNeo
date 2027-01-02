import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TilePlan

/-! # Recovering the power-of-two tile dimensions from the PTX parameters -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform.Tile

set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Tiles} {a : b.Lane}
  {i j k r s g : ℕ} {κ : Bool} {v : ℕ → ℕ} {M N : Mem} {e : Env Reg Loc} {R W : Loc → Prop}


def logWord (n : ℕ) := AluOp.apply (.bfind 32 false true) [AluOp.apply (.brev 32) [n]]

theorem log_power (hs : s ≤ 12) : logWord (2^s) = s := by
  interval_cases s <;> decide +kernel

theorem log_eq (h : b.Tiled κ) : logWord b.n = b.n.log2 := by
  nth_rw 1 [h.powers]
  exact log_power h.high

theorem shr_one (h : b.Tiled κ) :
    AluOp.apply (.shr 32 false) [b.n,1] = b.n/2 := by
  simp only [AluOp.apply,Bool.false_eq_true,ite_false,Nat.mod_eq_of_lt h.n32,
    Nat.shiftRight_eq_div_pow]
  rfl

theorem threads (b : Plan) : b.n/4 = b.m := by simp [Plan.m]

theorem tid (t : b.Tiles) : t.2.val%(b.n/4) = t.2 := by
  rw [threads b,Nat.mod_eq_of_lt t.2.isLt]

theorem shr_two (h : b.Tiled κ) :
    AluOp.apply (.shr 32 false) [b.n,2] = b.m := by
  simp only [AluOp.apply,Bool.false_eq_true,ite_false,Nat.mod_eq_of_lt h.n32,
    Nat.shiftRight_eq_div_pow]
  exact threads b

theorem twice (h : b.Tiled κ) : b.n/2 = 2*b.m := by have := h.exact; omega

def idx (b : Plan) (a : b.Lane) (k : ℕ) := a.val+b.m*k

theorem idx_lt (h : b.Tiled κ) (a : b.Lane) (hk : k < 4) : idx b a k < b.n := by
  have le := Nat.mul_le_mul_left b.m hk
  rw [Nat.mul_succ] at le
  have := h.exact
  unfold idx
  omega

theorem idx_next (b : Plan) (a : b.Lane) (k : ℕ) :
    idx b a k+b.m = idx b a (k+1) := by rw [idx,idx,Nat.mul_succ,Nat.add_assoc]

theorem idx_mod (b : Plan) (a : b.Lane) (k : ℕ) : idx b a k % b.m = a := by
  rw [idx,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a.isLt]

theorem idx_owner (h : b.Tiled κ) (hi : i < b.n) :
    ∃ a : b.Lane, ∃ k < 4, idx b a k = i := by
  have pos : 0 < b.m := by have := h.m32; omega
  refine ⟨⟨_,Nat.mod_lt i pos⟩,i/b.m,(Nat.div_lt_iff_lt_mul pos).mpr (hi.trans_eq h.exact.symm),?_⟩
  change i%b.m+b.m*(i/b.m) = i
  rw [Nat.mod_add_div]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked

import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteBoot

/-! # Offsets and lane masks for the first white ballot -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Warp64

set_option maxRecDepth 24576
set_option maxHeartbeats 3200000


namespace Plan
variable {p : Plan} {k i : ℕ}

theorem need_eq (h : p.s.Valid) (act : k*128 < p.s.coords) :
    narrow (AluOp.apply (.min 64 false)
      [AluOp.apply (.sub 64) [p.s.coords,k*128],128]) = p.need k := by
  have hc := h.coords_range.2
  have sl : p.s.coords-k*128 < 2^64 := by omega
  have sub : ofInt 64 ((p.s.coords:ℤ)-↑(k*128:ℕ)) = p.s.coords-k*128 := by
    unfold ofInt; omega
  have e : AluOp.apply (.sub 64) [p.s.coords,k*128] = p.s.coords-k*128 := sub
  rw [e,AluOp.apply]
  have f : Cmp.lt.on 64 false 128 (p.s.coords-k*128) =
      decide (128 < p.s.coords-k*128) := by
    simp only [Cmp.on, Bool.false_eq_true, ite_false, Cmp.test,
      Nat.mod_eq_of_lt sl, Int.ofNat_lt, show (128:ℕ)%2^64 = 128 by decide]
  simp only [f,decide_eq_true_eq]
  unfold need narrow
  split <;> omega

theorem ballot_eq (hi : i < 32) :
    AluOp.apply (.not 32) [AluOp.apply (.shl 32) [4294967295,i]] = 2^i-1 := by
  exact (show ∀ j : Fin 32, AluOp.apply (.not 32)
    [AluOp.apply (.shl 32) [4294967295,j.val]] = 2^j.val-1 from by decide) ⟨i,hi⟩

theorem pace_lt (p : Plan) : p.s.proposalWords < 2^32 := by have := p.pace; omega

theorem reserve_eq (h : p.s.Valid) :
    (wide p.s.proposalWords p.s.sampling.whiteRounds <<< 5)%2^64 = p.reserve := by
  rw [wide_eq p.pace_lt (p.rounds h),Nat.shiftLeft_eq,
    show p.s.proposalWords*p.s.sampling.whiteRounds*2^5 = p.reserve by unfold reserve; ring,
    Nat.mod_eq_of_lt (by have := p.reserve_lt h; omega)]

theorem reserve_eq' (h : p.s.Valid) :
    (((p.s.sampling.whiteRounds * extend p.s.proposalWords)%2^64) <<< 5)%2^64 = p.reserve := by
  rw [extend_eq p.pace_lt,Nat.mul_comm, Nat.mod_eq_of_lt (show p.s.proposalWords*p.s.sampling.whiteRounds < 2^64 by
    have := Nat.mul_lt_mul_of_lt_of_lt p.pace_lt (p.rounds h); omega), ← wide_eq p.pace_lt (p.rounds h)]
  exact reserve_eq h

theorem start_lt (h : p.s.Valid) (act : k*128 < p.s.coords) :
    p.start k < 2^61 := by
  have := p.base_lt act
  have := p.tape_lt h
  omega

theorem start_eq (h : p.s.Valid) (act : k*128 < p.s.coords) :
    (((wide p.s.sampling.whiteTies 3+
      (wide p.s.proposalWords p.s.sampling.whiteRounds <<< 5)%2^64)%2^64)*k)%2^64 = p.start k := by
  have lt := p.stride_lt h
  have hs := start_lt h act
  rw [wide_eq (p.ties h) (by decide),reserve_eq h,Nat.mul_comm _ 3,Nat.add_comm,
    ← p.rowSize,Nat.mod_eq_of_lt (show p.s.warpWords < 2^64 by omega)]
  exact Nat.mod_eq_of_lt (show p.start k < 2^64 by omega)

theorem width_defined (h : p.s.Valid) :
    (Screen.toDouble 64).unspec [p.s.sigma] = none := by
  rw [p.sigma_eq]
  exact Screen.widthCast (by have := p.width h; omega)

theorem shifted (p : Plan) (i : ℕ) (hi : i < 2^32) :
    ((extend i * p.s.proposalWords % 2^64) <<< 5)%2^64 = p.s.proposalWords*32*i := by
  have hp := p.pace_lt
  have lt : p.s.proposalWords*32*i < 2^64 := by
    rcases p.pace with eq|eq <;> rw [eq] <;> omega
  rw [extend_eq hi,Nat.mod_eq_of_lt (show i*p.s.proposalWords < 2^64 by
    have := Nat.mul_lt_mul_of_lt_of_lt hi hp; omega),Nat.shiftLeft_eq,
      show i*p.s.proposalWords*2^5 = p.s.proposalWords*32*i by ring,Nat.mod_eq_of_lt lt]

end Plan


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White

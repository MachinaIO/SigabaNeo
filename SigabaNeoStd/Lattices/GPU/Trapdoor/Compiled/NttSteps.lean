import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttAddress

/-! # Entry, iteration and exit tests of the transform ladder -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform SigabaNeo.Lattices.NTT

set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Lanes}
  {i j k : ℕ} {M N : Mem} {e : Env Reg Loc} {R : Loc → Prop}


def twice (a : ℕ) := (a <<< 1)%2^32

theorem twice_eq (lt : 2*i < 2^32) : twice i = 2*i := by
  rw [twice,Nat.shiftLeft_eq,Nat.pow_one,Nat.mul_comm,Nat.mod_eq_of_lt lt]

theorem count_eq (h : b.Valid) : (b.n%2^32) >>> 1 = b.n/2 := by
  rw [Nat.mod_eq_of_lt h.n32,Nat.shiftRight_eq_div_pow,Nat.pow_one]

def Plan.gap (b : Plan) (j : ℕ) := half b.n b.inv (2^j)

theorem Plan.Valid.level (h : b.Valid) (hj : j < b.n.log2) : 2^j < b.n :=
  (pow_lt_pow_right₀ (by decide : (1:ℕ) < 2) hj).trans_eq h.powers.symm

theorem Plan.Valid.doubled (h : b.Valid) (hj : j < b.n.log2) : 2*2^j < 2^32 := by
  rw [← pow_succ']
  exact (Nat.pow_le_pow_right (by decide) hj).trans_lt (h.powers.symm.trans_lt h.n32)

theorem Plan.Valid.split (h : b.Valid) (hj : j < b.n.log2) : Pairing b.n (b.gap j) :=
  Pairing.pow h.powers _ hj

theorem Plan.Valid.gap32 (h : b.Valid) (hj : j < b.n.log2) : b.gap j < 2^32 := by
  have := Nat.le_of_dvd h.pos (h.split hj).exact
  have := h.n32
  omega

theorem enterSteps (u : Setup b d heap t.1) :
    Through (b.prog heap) t blank blank M (Frame.opened b d t) M (Frame.around b d t 1) := by
  have g := lt_branch u.valid.n32 (show 2 < 2^32 by decide)
  rw [Frame.around]
  split
  · rename_i lt
    refine through (C:=transform_kernel.body)
      (path:=.block 1 [] (.branch false (.block 6 [] .stop))) rfl ?_
    exact path%[1,congrArg some (g.trans (decide_eq_false (by omega))),6,rfl,rfl,
      congrArg some (count_eq u.valid),rfl,congrArg some (dst_eq u),kept% 16]
  · refine through (C:=transform_kernel.body)
      (path:=.block 1 [] (.branch true .stop)) rfl ?_
    exact path%[1,congrArg some (g.trans (decide_eq_true (by omega))),rfl,rfl,kept% 14]

theorem nextStep (h : b.Valid) (hj : j < b.n.log2) :
    Through (b.prog heap) t blank blank M (Frame.endStep b d t (2^j)) M
      (Frame.around b d t (2^(j+1))) := by
  have eq := (twice_eq (h.doubled hj)).trans (pow_succ' 2 j).symm
  have g := lt_branch (show twice (2^j) < 2^32 by rw [twice_eq (h.doubled hj)]; exact h.doubled hj)
    h.n32
  rw [eq] at g
  rw [Frame.around]
  split
  · rename_i lt
    refine through (C:=transform_kernel.body) (path:=.block 2 [] (.branch true .stop)) rfl ?_
    exact path%[2,congrArg some (by rw [eq]; exact g.trans (decide_eq_true lt) :
      taken (ltU 32 (twice (2^j)) b.n) = true),rfl,rfl,rfl,congrArg some eq,kept% 17]
  · rename_i ge
    refine through (C:=transform_kernel.body) (path:=.block 2 [] (.branch false .stop)) rfl ?_
    exact path%[2,congrArg some (by rw [eq]; exact g.trans (decide_eq_false ge) :
      taken (ltU 32 (twice (2^j)) b.n) = false),rfl,rfl,kept% 14]

def Frame.settled (b : Plan) (d : Job) (t : b.Lanes) (j : ℕ) :=
  if j < b.n.log2 then Frame.barrier b d t (2^j)
  else if b.inv then Frame.lastBarrier b d t else point 508 []

theorem settle (h : b.Valid) (hj : j ≤ b.n.log2) :
    Through (b.prog heap) t blank blank M (Frame.around b d t (2^j)) M (Frame.settled b d t j) := by
  rw [Frame.around,Frame.settled]
  by_cases lt : j < b.n.log2
  · rw [ite_eq_left lt,ite_eq_left (h.level lt)]
    exact fun _ a => ⟨_,Segment.refl,a⟩
  rw [ite_eq_right lt,show (2:ℕ)^j = b.n by rw [show j = b.n.log2 by omega,← h.powers],
    ite_eq_right (lt_irrefl _)]
  split
  · rename_i inv
    have g := (zero_inv b).trans (show (!b.inv) = false by simp [inv])
    refine through (C:=transform_kernel.body)
      (path:=.block 1 [] (.branch false .stop)) rfl ?_
    exact path%[1,congrArg some g,rfl,rfl,kept% 14]
  · rename_i fwd
    have g := (zero_inv b).trans (show (!b.inv) = true by simp [fwd])
    refine through (C:=transform_kernel.body)
      (path:=.block 1 [] (.branch true .exit)) rfl ?_
    exact path%[1,congrArg some g,rfl,rfl,rfl,True.intro]


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt

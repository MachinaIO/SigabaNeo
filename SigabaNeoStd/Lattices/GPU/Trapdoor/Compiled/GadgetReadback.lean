import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetBorders

/-! # Readback of a digit and the corresponding perturbation -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Stride

set_option maxRecDepth 58000
set_option maxHeartbeats 7600000


namespace Plan
variable {p : Plan} {u v : p.Id} {k i j n x y pos : ℕ} {a : Draw p} {b : Stage p}
  {heap : List Alloc} {tape : WordTape} {M N : Mem} {l : Loc} {R W : WriteSet}
  {s z : Thread}

def payloadAt (p : Plan) (k j : ℕ) : Bindings :=
  [(46,p.addr.out+8*p.index k j),(135,4*p.cell k j),(137,p.addr.draw+8*p.index k j),
    (139,j),(136,4*p.s.n),(138,8*p.s.n),(80,p.digits),(17,p.addr.work p.s),(25,262148)]

def outputAt (p : Plan) (k j : ℕ) :=
  if j < p.digits then point 144 (p.payloadAt k j) else done

def rowCode (k : ℕ) := extend (AluOp.apply (.shr 32 false)
  [AluOp.apply (.madLo 32) [k/8,64,k%8*8+0],3])

def firstCode (p : Plan) := extend ((p.digits*p.idx)%2^32)

def tempCode (p : Plan) (k : ℕ) :=
  (((rowCode k+(p.s.n*p.firstCode)%2^64)%2^64) <<< 2)%2^64

def propCode (p : Plan) (k : ℕ) :=
  let j := (p.firstCode+p.s.m)%2^64
  (p.addr.draw+(((((j*p.s.n)%2^64+rowCode k)%2^64) <<< 3)%2^64))%2^64

theorem row_eq (h : p.Valid) (hk : k < p.s.n) : rowCode k = k := by
  have := h.shape.n_le
  have t : k/8*64+(k%8*8+0) = k*8 := by omega
  simp only [rowCode,AluOp.apply,Bool.false_eq_true,ite_false,t]
  rw [show Nat.min (3%2^32) 32 = 3 by decide,
    Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega),
    Nat.shiftRight_eq_div_pow,extend_eq (by omega)]
  omega

theorem first_eq (h : p.Valid) : p.firstCode = p.first := by
  have l := h.first_fits
  have := h.shape.width_le
  have b : p.idx*p.digits < 2^32 := by unfold first at l;omega
  rw [firstCode,Nat.mul_comm,Nat.mod_eq_of_lt b,extend_eq b,first]

theorem temp_eq (h : p.Valid) (hk : k < p.s.n) : p.tempCode k = 4*p.cell k 0 := by
  have l := (h.tile hk h.digits.1).1.trans_le h.shape.cells_range.2
  simp only [cell,Nat.add_zero] at l ⊢
  rw [tempCode,row_eq h hk,first_eq h,Nat.mul_comm p.s.n,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega),Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]
  omega

theorem prop_eq (f : Source p heap tape M) (hk : k < p.s.n) :
    p.propCode k = p.addr.draw+8*p.index k 0 := by
  have h := f.valid
  have lt := f.regions.proposal.lt f.placed (by decide) (h.tile hk h.digits.1).2
  have lm : p.first+p.s.m < 2^64 := by
    have := h.shape.m_range
    have := h.first_fits
    have := h.shape.width_le
    omega
  simp only [Plan.index,Nat.add_zero] at lt ⊢
  unfold propCode
  rw [first_eq h,row_eq h hk,Nat.mod_eq_of_lt lm,Nat.add_comm _ p.s.m,
    Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega),Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem outputStart (f : Source p heap tape M) (u : p.Id) (hk : k < p.s.n) :
    Through (p.prog heap) u p.common blank M (p.accumulated k 119) M (p.outputAt k 0) := by
  have h := f.valid
  have args := arguments h f.placed f.regions u
  have allow : ∀ l, Word.Param l → p.common l := fun _ => Or.inl
  have step : AluOp.apply (.shl 64) [p.s.n,2] = 4*p.s.n := by
    change (p.s.n <<< 2)%2^64 = _
    have := h.shape.n_le
    rw [Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]
    omega
  rw [outputAt,ite_eq_left h.digits.1]
  refine through (C:=gadget_kernel.body)
    (path:=.block 1 [] (.branch false
        (.block 23 [.load p.s.digits,
          .load p.s.m,
          .load p.addr.draw] .stop))) rfl ?_
  exact path%[1,congrArg some (nonempty h),6,args.digits.transport allow f.args,2,args.m.transport allow f.args,4,
    args.draw.transport allow f.args,8,rfl,rfl,rfl,congrArg some (temp_eq h hk),congrArg some (prop_eq f hk),
    rfl,congrArg some step,congrArg some (step_eq h),kept% 3]

theorem increment (f : Source p heap tape M) (hc : Screen.At .gadget (p.prog heap) u)
    (hk : k < p.s.n) (hj : j < p.digits) :
    Through (p.prog heap) u blank blank M (point 193 (p.payloadAt k j)) M
      (p.outputAt k (j+1)) := by
  have test := repeatTest f.valid hj
  rw [outputAt]
  by_cases more : j+1 < p.digits
  · rw [ite_eq_left more]
    have yes := test.trans (decide_eq_true more)
    have step := countStep f.valid hj
    have out := nextOut f hk more
    have prop : (p.addr.draw+8*p.index k j+8*p.s.n)%2^64 =
        p.addr.draw+8*p.index k (j+1) := by
      have lt := f.regions.proposal.lt f.placed (by decide) (f.valid.tile hk more).2
      rw [index_step,Nat.succ_mul j p.s.n] at lt
      rw [index_step,index_step p k (j+1),Nat.succ_mul j p.s.n,Nat.mod_eq_of_lt (by omega)]
      omega
    have temp : (4*p.cell k j+4*p.s.n)%2^64 = 4*p.cell k (j+1) := by
      have lt := (f.valid.tile hk more).1.trans_le f.valid.shape.cells_range.2
      rw [cell_step,Nat.succ_mul j p.s.n] at lt
      rw [cell_step,cell_step p k (j+1),Nat.succ_mul j p.s.n,Nat.mod_eq_of_lt (by omega)]
      omega
    refine through (path:=.block 5 [] (.branch true .stop)) hc ?_
    exact path%[5,congrArg some yes,rfl,rfl,congrArg some out,congrArg some temp,congrArg some prop,congrArg some step,
      kept% 5]
  rw [ite_eq_right more]
  have no := test.trans (decide_eq_false more)
  refine through (path:=.block 5 [] (.branch false .stop)) hc ?_
  exact path%[5,congrArg some no,rfl,rfl,True.intro]

theorem loadDigit (f : Source p heap tape M) (u : p.Id) (hk : k < p.s.n) (hj : j < p.digits)
    (d : p.valueAt M k j x) :
    Load ((p.prog heap).env u) (access p.common (p.column k) j) M (.sp .global) 8
      (IntOp.disp (p.addr.out+8*p.index k j)) x := by
  have hi := (f.valid.tile hk hj).2
  have loc := f.regions.output.locate f.adm ordinary u.1 u.2 (by decide) hi
  rw [Nat.zero_add] at loc
  rw [disp_eq (f.regions.output.lt f.placed (by decide) hi)]
  exact Word.At.load d loc (fun _ => Or.inr)

theorem loadProposal (f : Source p heap tape M) (u : p.Id) (hk : k < p.s.n)
    (hj : j < p.digits) (d : Word.At M 3 (0+8*p.index k j) 8 y) :
    Load ((p.prog heap).env u) (access p.common (p.column k) j) M (.sp .global) 8
      (IntOp.disp (p.addr.draw+8*p.index k j)) y := by
  have hi := (f.valid.tile hk hj).2
  rw [disp_eq (f.regions.proposal.lt f.placed (by decide) hi)]
  refine d.load (f.regions.proposal.locate f.adm ordinary u.1 u.2 (by decide) hi) ?_
  rintro _ ⟨i,e,rfl⟩
  have le : 8*p.s.coords ≤ p.s.v := by unfold Shape.v;omega
  exact .inl (.inr (.inl ⟨8*p.index k j+i,by unfold drawBytes drawStatus;omega,by simp⟩))

end Plan

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

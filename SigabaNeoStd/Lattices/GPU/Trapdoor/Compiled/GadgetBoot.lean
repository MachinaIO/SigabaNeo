import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetArguments
import SigabaNeoStd.GPU.PTX.Block.Conditions

/-! # Grid coordinates and inactive octets -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape

set_option maxRecDepth 32768
set_option maxHeartbeats 5200000


namespace Plan
variable {p : Plan} {u v : p.Id} {k i j n x y pos : ℕ} {a : Draw p} {b : Stage p}
  {heap : List Alloc} {tape : WordTape} {M N : Mem} {l : Loc} {R W : WriteSet}
  {s z : Thread}

def header (p : Plan) (k i : ℕ) := point 21
  [(28,geU 32 k p.s.n),(27,p.s.n),(25,262148),(24,k),(22,k%8*8+i),
    (19,p.md.mu/2^64),(18,p.addr.out),(17,p.addr.work p.s),(16,p.addr.coins),
    (15,p.addr.target),(14,p.addr.draw),(13,p.s.norm p.md/2^64),
    (12,p.s.norm p.md%2^64),(11,p.s.liftHalf p.md),(10,p.s.power p.md),
    (9,p.length),(8,p.idx),(7,p.md.mu%2^64),(4,p.prime),(0,64),(1,k/8),(2,k%8*8+i)]

theorem boot (h : p.Valid) (hu : members k u) (allow : ∀ l, Word.Param l → R l)
    (args : Args p ((p.prog heap).env u) (p.prog heap).init) :
    let P := p.prog heap
    Through P u R W P.init (P.env u).start P.init (p.header k (lane u)) := by
  have hn : p.s.n < 2^32 := by have := h.shape.n_le;omega
  have bc : u.1.val < (p.s.n+7)/8 := by
    simpa only [blocks,Lachesis.PTX.vol,mul_one] using u.1.isLt
  have tc : u.2.val < 64 := u.2.isLt
  have row := (Nat.mod_eq_of_lt bc).trans (lane_eq hu).1
  have column := (Nat.mod_eq_of_lt tc).trans (lane_eq hu).2
  have index : AluOp.apply (.shr 32 false)
      [AluOp.apply (.madLo 32) [u.1.val%((p.s.n+7)/8),64,u.2.val%64],3] = k := by
    have ht : u.1.val*64+u.2.val < 2^32 := index_lt h u
    simp only [AluOp.apply,Bool.false_eq_true,ite_false]
    rw [show Nat.min (3%2^32) 32 = 3 by decide,
      Nat.mod_eq_of_lt bc,Nat.mod_eq_of_lt tc,Nat.mod_eq_of_lt ht,
      Nat.mod_eq_of_lt ht,Nat.shiftRight_eq_div_pow]
    exact hu
  have gate := congrArg (fun a => geU 32 a p.s.n) index
  refine through (C:=gadget_kernel.body)
    (path:=.block 21 [.vector [p.prime,p.md.psi],
          .vector [p.md.inv p.s.n,p.md.mu%2^64],
          .vector [p.idx,p.length],
          .vector [p.s.power p.md,p.s.liftHalf p.md],
          .vector [p.s.norm p.md%2^64,p.s.norm p.md/2^64],
          .load p.addr.draw,
          .load p.addr.target,
          .load p.addr.coins,
          .load ((p.addr.work p.s)),
          .load p.addr.out,
          .load ((p.md.mu/2^64)),
          .load p.s.n] .stop) rfl ?_
  exact path%[1,rfl,Word.vector_param args.modulus allow [],rfl,Word.vector_param args.recip allow [],
    rfl,Word.vector_param args.index allow [],rfl,Word.vector_param args.weight allow [],
    rfl,Word.vector_param args.norm allow [],Word.load_param args.draw allow [],
    Word.load_param args.target allow [],Word.load_param args.coins allow [],
    Word.load_param args.work allow [],Word.load_param args.out allow [],Word.load_param args.muHi allow [],6,
    Word.load_param args.n allow [],2,rfl,rfl,congrArg some gate,congrArg some (extend_eq hn),rfl,
    congrArg some index,congrArg some column,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,congrArg some row,
    congrArg some column,True.intro]

theorem gate (h : p.Valid) (hu : members k u) :
    taken (geU 32 k p.s.n) = decide (p.s.n ≤ k) := by
  have lt := index_lt h u
  unfold members coeff at hu
  rw [geU_eq (by omega) (by have := h.shape.n_le;omega),taken_bit]

theorem outside (h : p.Valid) (hu : members k u) (out : p.s.n ≤ k) :
    let P := p.prog heap
    Through P u R W P.init (p.header k (lane u)) P.init (point 199 []) := by
  have go := (gate h hu).trans (decide_eq_true out)
  refine through (C:=gadget_kernel.body) (path:=.branch true .stop) rfl ?_
  exact path%[congrArg some go,rfl,rfl,True.intro]

end Plan

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

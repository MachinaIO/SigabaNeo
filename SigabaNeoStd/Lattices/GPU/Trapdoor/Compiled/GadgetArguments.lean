import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetLayout
import SigabaNeoStd.GPU.PTX.Block.PairRead
import SigabaNeoStd.GPU.PTX.Block.PairWords

/-! # Decoding the positional tower, shape and pointers from the launch -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape

set_option maxRecDepth 65000
set_option maxHeartbeats 16000000


namespace Plan
variable {p : Plan} {u v : p.Id} {k i j n x y pos : ℕ} {a : Draw p} {b : Stage p}
  {heap : List Alloc} {tape : WordTape} {M N : Mem} {l : Loc} {R W : WriteSet}
  {s z : Thread}


set_option exponentiation.threshold 1536

structure Args (p : Plan) (e : Env Reg Loc) (M : Mem) : Prop where
  draw : Load e Word.Param M (.sp .param) 8 786432 p.addr.draw
  target : Load e Word.Param M (.sp .param) 8 1048576 p.addr.target
  coins : Load e Word.Param M (.sp .param) 8 1310720 p.addr.coins
  work : Load e Word.Param M (.sp .param) 8 1572864 (p.addr.work p.s)
  out : Load e Word.Param M (.sp .param) 8 1835008 p.addr.out
  baseN : VectorAt e Word.Param M (.sp .param) 4 262144 [p.s.base,p.s.n]
  n : Load e Word.Param M (.sp .param) 4 262148 p.s.n
  dimensions : VectorAt e Word.Param M (.sp .param) 4 262160 [p.s.width,p.s.dim]
  dim : Load e Word.Param M (.sp .param) 4 262164 p.s.dim
  shape : VectorAt e Word.Param M (.sp .param) 4 262152 [p.s.count,p.s.digits]
  digits : Load e Word.Param M (.sp .param) 4 262156 p.s.digits
  m : Load e Word.Param M (.sp .param) 4 262264 p.s.m
  budget : Load e Word.Param M (.sp .param) 8 262208 p.s.gadgetWords
  g : Load e Word.Param M (.sp .param) 8 262176 p.s.g
  half : Load e Word.Param M (.sp .param) 4 262204 p.s.digitHalf
  corrections : Load e Word.Param M (.sp .param) 4 262196 p.s.corrections
  stride : Load e Word.Param M (.sp .param) 8 262216 p.s.stride
  modulus : VectorAt e Word.Param M (.sp .param) 8 524288 [p.prime,p.md.psi]
  recip : VectorAt e Word.Param M (.sp .param) 8 524304 [p.md.inv p.s.n,p.md.mu%2^64]
  index : VectorAt e Word.Param M (.sp .param) 4 524328 [p.idx,p.length]
  weight : VectorAt e Word.Param M (.sp .param) 8 524336 [p.s.power p.md,p.s.liftHalf p.md]
  norm : VectorAt e Word.Param M (.sp .param) 8 524352 [p.s.norm p.md%2^64,p.s.norm p.md/2^64]
  muHi : Load e Word.Param M (.sp .param) 8 524320 (p.md.mu/2^64)

theorem arguments (h : p.Valid) (pl : Placed heap) (b : p.Regions heap) (u : p.Id) :
    Args p ((p.prog heap).env u) (p.prog heap).init := by
  have addr : ((p.prog heap).env u).locate (.sp .param) =
      (gadget_kernel.vars 0).locate u.1 u.2 .param := rfl
  have d : p.addr.draw < 2^64 := by have := b.drawFlag.end_le pl;omega
  have t : p.addr.target < 2^64 := by
    have := b.target.end_le pl
    have := Nat.mul_pos h.shape.towers.1 h.shape.n_pos
    omega
  have c : p.addr.coins < 2^64 := by
    have bound := b.tape.end_le pl
    have pos : 0 < p.s.gadgetWords := by
      have g := h.shape.sampling.gadgetTrials
      unfold gadgetWords stepWords
      split <;> omega
    have on : 0 < p.s.onlineWords :=
      Nat.mul_pos (Nat.mul_pos h.shape.n_pos h.shape.towers.1) pos
    omega
  have w : p.addr.work p.s < 2^64 := by
    have := (b.work 0 p.s.corrections_range.1).end_le pl
    have := h.shape.cells_range
    omega
  have o : p.addr.out < 2^64 := by have := b.status.end_le pl;omega
  have hn : p.s.n < 2^32 := by have := h.shape.n_le;omega
  have hw : p.s.width < 2^32 := by have := h.shape.width_le;omega
  have hc : p.s.count < 2^32 := by have := h.shape.towers;omega
  have hd : p.s.digits < 2^32 := by have := h.shape.digits;omega
  have hm : p.s.m < 2^32 := by have := h.shape.m_range;omega
  have hb : p.s.gadgetWords < 2^64 := h.shape.gadget_words_lt.trans (by decide)
  have hg : p.s.g < 2^64 := h.shape.g_bound.trans_lt (by decide)
  have ha : p.s.digitHalf < 2^32 := by unfold digitHalf;split <;> decide
  have hr : p.s.corrections < 2^32 := by have := p.s.corrections_range;omega
  have hp := (h.shape.power_lt h.member).trans h.modulus.2.1
  have hl := (h.shape.half_bound p.md).trans_lt (by decide : 2^35 < 2^64)
  have hu : p.s.norm p.md/2^64 < 2^64 := DoubleWord.hi_lt (h.shape.norm_lt h.member)
  let rest := [p.idx+2^32*p.s.length p.md,p.s.power p.md,p.s.liftHalf p.md,
    p.s.norm p.md,p.s.norm p.md/2^64]
  have first : p.s.tower p.idx p.md / 2^384 % 2^64 = p.s.power p.md := by
    rw [show 384 = 320+64*1 from rfl,pow_add,← Nat.div_div_eq_div_mul,TowerFields.suffix]
    exact (pack_get 64 rest 1).trans (Nat.mod_eq_of_lt hp)
  have second : p.s.tower p.idx p.md / 2^448 % 2^64 = p.s.liftHalf p.md := by
    rw [show 448 = 320+64*2 from rfl,pow_add,← Nat.div_div_eq_div_mul,TowerFields.suffix]
    exact (pack_get 64 rest 2).trans (Nat.mod_eq_of_lt hl)
  have third : p.s.tower p.idx p.md / 2^512 % 2^64 = p.s.norm p.md%2^64 := by
    rw [show 512 = 320+64*3 from rfl,pow_add,← Nat.div_div_eq_div_mul,TowerFields.suffix]
    exact pack_get 64 rest 3
  have fourth : p.s.tower p.idx p.md / 2^576 % 2^64 = p.s.norm p.md/2^64 := by
    rw [show 576 = 320+64*4 from rfl,pow_add,← Nat.div_div_eq_div_mul,TowerFields.suffix]
    exact (pack_get 64 rest 4).trans (Nat.mod_eq_of_lt hu)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact Word.param (name:=gadget_kernel.params[2].name) (o:=0) (q:=p.addr.draw)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      (by simpa using Nat.mod_eq_of_lt d)
  · exact Word.param (name:=gadget_kernel.params[3].name) (o:=0) (q:=p.addr.target)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      (by simpa using Nat.mod_eq_of_lt t)
  · exact Word.param (name:=gadget_kernel.params[4].name) (o:=0) (q:=p.addr.coins)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      (by simpa using Nat.mod_eq_of_lt c)
  · exact Word.param (name:=gadget_kernel.params[5].name) (o:=0) (q:=(p.addr.work p.s))
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      (by simpa using Nat.mod_eq_of_lt w)
  · exact Word.param (name:=gadget_kernel.params[6].name) (o:=0) (q:=p.addr.out)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      (by simpa using Nat.mod_eq_of_lt o)
  · exact Word.pair (name:=gadget_kernel.params[0].name) (o:=0) (q:=p.s.packed)
      (by decide) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      ((pack_get 32 p.s.fields 0).trans (Nat.mod_eq_of_lt h.shape.base.2))
      ((pack_get 32 p.s.fields 1).trans (Nat.mod_eq_of_lt hn))
  · exact Word.param (name:=gadget_kernel.params[0].name) (o:=4) (q:=p.s.packed)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      ((pack_get 32 p.s.fields 1).trans (Nat.mod_eq_of_lt hn))
  · exact Word.pair (name:=gadget_kernel.params[0].name) (o:=16) (q:=p.s.packed)
      (by decide) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      ((pack_get 32 p.s.fields 4).trans (Nat.mod_eq_of_lt hw))
      ((pack_get 32 p.s.fields 5).trans (Nat.mod_eq_of_lt h.shape.dim))
  · exact Word.param (name:=gadget_kernel.params[0].name) (o:=20) (q:=p.s.packed)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      ((pack_get 32 p.s.fields 5).trans (Nat.mod_eq_of_lt h.shape.dim))
  · exact Word.pair (name:=gadget_kernel.params[0].name) (o:=8) (q:=p.s.packed)
      (by decide) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      ((pack_get 32 p.s.fields 2).trans (Nat.mod_eq_of_lt hc))
      ((pack_get 32 p.s.fields 3).trans (Nat.mod_eq_of_lt hd))
  · exact Word.param (name:=gadget_kernel.params[0].name) (o:=12) (q:=p.s.packed)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      ((pack_get 32 p.s.fields 3).trans (Nat.mod_eq_of_lt hd))
  · exact Word.param (name:=gadget_kernel.params[0].name) (o:=120) (q:=p.s.packed)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      ((pack_get 32 p.s.fields 30).trans (Nat.mod_eq_of_lt hm))
  · exact Word.param (name:=gadget_kernel.params[0].name) (o:=64) (q:=p.s.packed)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      (field64 p.s.fields 16 p.s.gadgetWords rfl rfl (hb))
  · exact Word.param (name:=gadget_kernel.params[0].name) (o:=32) (q:=p.s.packed)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      (field64 p.s.fields 8 p.s.g rfl rfl (hg))
  · exact Word.param (name:=gadget_kernel.params[0].name) (o:=60) (q:=p.s.packed)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      ((pack_get 32 p.s.fields 15).trans (Nat.mod_eq_of_lt ha))
  · exact Word.param (name:=gadget_kernel.params[0].name) (o:=52) (q:=p.s.packed)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      ((pack_get 32 p.s.fields 13).trans (Nat.mod_eq_of_lt hr))
  · exact Word.param (name:=gadget_kernel.params[0].name) (o:=72) (q:=p.s.packed)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      (field64 p.s.fields 18 p.s.stride rfl rfl (ShapeFields.stride_fits h.shape))
  · exact Word.pair (name:=gadget_kernel.params[1].name) (o:=0) (q:=p.s.tower p.idx p.md)
      (by decide) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      (TowerFields.prime p.idx h.modulus)
      (TowerFields.psi p.idx h.modulus)
  · exact Word.pair (name:=gadget_kernel.params[1].name) (o:=16) (q:=p.s.tower p.idx p.md)
      (by decide) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      (TowerFields.inv p.s p.idx p.md h.modulus)
      (TowerFields.mu_low p.s p.idx p.md)
  · exact Word.pair (name:=gadget_kernel.params[1].name) (o:=40) (q:=p.s.tower p.idx p.md)
      (by decide) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      (TowerFields.index h.shape h.index p.md)
      (TowerFields.length h.shape h.index h.count.2)
  · exact Word.pair (name:=gadget_kernel.params[1].name) (o:=48) (q:=p.s.tower p.idx p.md)
      (by decide) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      (first)
      (second)
  · exact Word.pair (name:=gadget_kernel.params[1].name) (o:=64) (q:=p.s.tower p.idx p.md)
      (by decide) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      (third)
      (fourth)
  · exact Word.param (name:=gadget_kernel.params[1].name) (o:=32) (q:=p.s.tower p.idx p.md)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      (TowerFields.mu_high p.s p.idx p.md)
end Plan

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionLayout
import SigabaNeoStd.GPU.PTX.Block.PairRead

/-! # Shape fields and pointer arguments used by the decision entries -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Digits

set_option maxRecDepth 40960
set_option maxHeartbeats 15000000


namespace Plan


set_option exponentiation.threshold 1536

def paramName (m : Mode) (k : ℕ) :=
  ((m.kernel.params[k]?).map (·.name)).getD ""

structure Args (p : Plan) (e : Env Reg Loc) (M : Mem) : Prop where
  key : Load e Word.Param M (.sp .param) 8 524288 p.addr.key
  draw : Load e Word.Param M (.sp .param) 8 786432 p.addr.draw
  work : Load e Word.Param M (.sp .param) 8 1048576 p.work
  coin : Load e Word.Param M (.sp .param) 8 1310720 p.coin
  round : Load e Word.Param M (.sp .param) 4 1572864 p.round
  n : Load e Word.Param M (.sp .param) 4 262148 p.s.n
  shape : VectorAt e Word.Param M (.sp .param) 4 262152 [p.s.count,p.s.digits]
  count : Load e Word.Param M (.sp .param) 4 262152 p.s.count
  dimensions : VectorAt e Word.Param M (.sp .param) 4 262160 [p.s.width,p.s.dim]
  width : Load e Word.Param M (.sp .param) 4 262160 p.s.width
  dim : Load e Word.Param M (.sp .param) 4 262164 p.s.dim
  exponents : VectorAt e Word.Param M (.sp .param) 4 262168 [p.s.scale,p.s.gap]
  scale : Load e Word.Param M (.sp .param) 4 262168 p.s.scale
  components : Load e Word.Param M (.sp .param) 4 262192 p.s.components
  stride : Load e Word.Param M (.sp .param) 8 262216 p.s.stride
  tiles : Load e Word.Param M (.sp .param) 8 262224 p.s.tiles
  limit : Load e Word.Param M (.sp .param) 4 262284 p.s.sampling.refinements

variable {p : Plan} {d : Data} {heap : List Alloc} {t : Id} {M N : Mem}
  {R W : WriteSet} {i j k x : ℕ} {l : Loc}

theorem Layout.work_lt (b : p.Layout heap) (pl : Placed heap) : p.work < 2^64 := by
  have := b.sum.end_le pl
  omega

theorem Valid.round_lt (h : p.Valid) : p.round < 2^32 := h.round.trans_lt h.shape.rounds_lt

theorem arguments (h : p.Valid) (pl : Placed heap) (b : p.Layout heap) (t : Id) :
    Args p ((p.prog heap).env t) (p.prog heap).init := by
  have addr : ((p.prog heap).env t).locate (.sp .param) =
      (p.mode.kernel.vars 0).locate t.1 t.2 .param := rfl
  have key : p.addr.key < 2^64 := by have := b.keyFlag.end_le pl; omega
  have draw : p.addr.draw < 2^64 := by have := b.drawFlag.end_le pl; omega
  have work := b.work_lt pl
  have coin : p.coin < 2^64 := by have := b.coin.end_le pl; omega
  have round := h.round_lt
  have hn := Norm.n32 h.shape
  have hw := Norm.w32 h.shape
  have hc : p.s.count < 2^32 := by have := h.shape.towers;omega
  have hd : p.s.digits < 2^32 := by have := h.shape.digits;omega
  have hs : p.s.scale < 2^32 := by have := h.shape.gap_le;omega
  have hg : p.s.gap < 2^32 := by have := h.shape.gap_le;omega
  have hp : p.s.components < 2^32 := by have := p.s.components_range;omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact Word.param (name:=paramName p.mode 1) (o:=0) (q:=p.addr.key)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; cases p.mode <;> rfl)
      (by rcases p with ⟨m,_,_,_⟩; cases m <;> exact fun _ => rfl)
      (by simpa using Nat.mod_eq_of_lt key)
  · exact Word.param (name:=paramName p.mode 2) (o:=0) (q:=p.addr.draw)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; cases p.mode <;> rfl)
      (by rcases p with ⟨m,_,_,_⟩; cases m <;> exact fun _ => rfl)
      (by simpa using Nat.mod_eq_of_lt draw)
  · exact Word.param (name:=paramName p.mode 3) (o:=0) (q:=p.work)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; cases p.mode <;> rfl)
      (by rcases p with ⟨m,_,_,_⟩; cases m <;> exact fun _ => rfl)
      (by simpa using Nat.mod_eq_of_lt work)
  · exact Word.param (name:=paramName p.mode 4) (o:=0) (q:=p.coin)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; cases p.mode <;> rfl)
      (by rcases p with ⟨m,_,_,_⟩; cases m <;> exact fun _ => rfl)
      (by simpa using Nat.mod_eq_of_lt coin)
  · exact Word.param (name:=paramName p.mode 5) (o:=0) (q:=p.round)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; cases p.mode <;> rfl)
      (by rcases p with ⟨m,_,_,_⟩; cases m <;> exact fun _ => rfl)
      (by simpa using Nat.mod_eq_of_lt round)
  · exact Word.param (name:=paramName p.mode 0) (o:=4) (q:=p.s.packed)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; cases p.mode <;> rfl)
      (by rcases p with ⟨m,_,_,_⟩; cases m <;> exact fun _ => rfl)
      ((pack_get 32 p.s.fields 1).trans (Nat.mod_eq_of_lt hn))
  · exact Word.pair (name:=paramName p.mode 0) (o:=8) (q:=p.s.packed)
      (by decide) (by unfold Env.elems; rw [addr]; cases p.mode <;> rfl)
      (by rcases p with ⟨m,_,_,_⟩; cases m <;> exact fun _ => rfl)
      ((pack_get 32 p.s.fields 2).trans (Nat.mod_eq_of_lt hc))
      ((pack_get 32 p.s.fields 3).trans (Nat.mod_eq_of_lt hd))
  · exact Word.param (name:=paramName p.mode 0) (o:=8) (q:=p.s.packed)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; cases p.mode <;> rfl)
      (by rcases p with ⟨m,_,_,_⟩; cases m <;> exact fun _ => rfl)
      ((pack_get 32 p.s.fields 2).trans (Nat.mod_eq_of_lt hc))
  · exact Word.pair (name:=paramName p.mode 0) (o:=16) (q:=p.s.packed)
      (by decide) (by unfold Env.elems; rw [addr]; cases p.mode <;> rfl)
      (by rcases p with ⟨m,_,_,_⟩; cases m <;> exact fun _ => rfl)
      ((pack_get 32 p.s.fields 4).trans (Nat.mod_eq_of_lt hw))
      ((pack_get 32 p.s.fields 5).trans (Nat.mod_eq_of_lt h.shape.dim))
  · exact Word.param (name:=paramName p.mode 0) (o:=16) (q:=p.s.packed)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; cases p.mode <;> rfl)
      (by rcases p with ⟨m,_,_,_⟩; cases m <;> exact fun _ => rfl)
      ((pack_get 32 p.s.fields 4).trans (Nat.mod_eq_of_lt hw))
  · exact Word.param (name:=paramName p.mode 0) (o:=20) (q:=p.s.packed)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; cases p.mode <;> rfl)
      (by rcases p with ⟨m,_,_,_⟩; cases m <;> exact fun _ => rfl)
      ((pack_get 32 p.s.fields 5).trans (Nat.mod_eq_of_lt h.shape.dim))
  · exact Word.pair (name:=paramName p.mode 0) (o:=24) (q:=p.s.packed)
      (by decide) (by unfold Env.elems; rw [addr]; cases p.mode <;> rfl)
      (by rcases p with ⟨m,_,_,_⟩; cases m <;> exact fun _ => rfl)
      ((pack_get 32 p.s.fields 6).trans (Nat.mod_eq_of_lt hs))
      ((pack_get 32 p.s.fields 7).trans (Nat.mod_eq_of_lt hg))
  · exact Word.param (name:=paramName p.mode 0) (o:=24) (q:=p.s.packed)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; cases p.mode <;> rfl)
      (by rcases p with ⟨m,_,_,_⟩; cases m <;> exact fun _ => rfl)
      ((pack_get 32 p.s.fields 6).trans (Nat.mod_eq_of_lt hs))
  · exact Word.param (name:=paramName p.mode 0) (o:=48) (q:=p.s.packed)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; cases p.mode <;> rfl)
      (by rcases p with ⟨m,_,_,_⟩; cases m <;> exact fun _ => rfl)
      ((pack_get 32 p.s.fields 12).trans (Nat.mod_eq_of_lt hp))
  · exact Word.param (name:=paramName p.mode 0) (o:=72) (q:=p.s.packed)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; cases p.mode <;> rfl)
      (by rcases p with ⟨m,_,_,_⟩; cases m <;> exact fun _ => rfl)
      (field64 p.s.fields 18 p.s.stride rfl rfl (ShapeFields.stride_fits h.shape))
  · exact Word.param (name:=paramName p.mode 0) (o:=80) (q:=p.s.packed)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; cases p.mode <;> rfl)
      (by rcases p with ⟨m,_,_,_⟩; cases m <;> exact fun _ => rfl)
      (field64 p.s.fields 20 p.s.tiles rfl rfl (by have := h.shape.tiles_range; omega))
  · exact Word.param (name:=paramName p.mode 0) (o:=140) (q:=p.s.packed)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; cases p.mode <;> rfl)
      (by rcases p with ⟨m,_,_,_⟩; cases m <;> exact fun _ => rfl)
      ((pack_get 32 p.s.fields 35).trans (Nat.mod_eq_of_lt h.shape.rounds_lt))

end Plan


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

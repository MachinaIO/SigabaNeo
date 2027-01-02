import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteLayout
import SigabaNeoStd.GPU.PTX.Block.PairRead
import SigabaNeoStd.GPU.PTX.Block.PairWords

/-! # Parameter and global reads of the white sampler -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Shape Warp64

set_option maxRecDepth 24576
set_option maxHeartbeats 2400000


set_option exponentiation.threshold 1536

namespace Plan

structure Parameters (p : Plan) (e : Env Reg Loc) (M : Mem) : Prop where
  coins : Load e Word.Param M (.sp .param) 8 524288 p.coins
  draw : Load e Word.Param M (.sp .param) 8 786432 p.draw
  rounds : Load e Word.Param M (.sp .param) 4 262288 p.s.sampling.whiteRounds
  dim : Load e Word.Param M (.sp .param) 4 262164 p.s.dim
  n : Load e Word.Param M (.sp .param) 4 262148 p.s.n
  pace : Load e Word.Param M (.sp .param) 4 262200 p.s.proposalWords
  limits : VectorAt e Word.Param M (.sp .param) 4 262288 [p.s.sampling.whiteRounds,p.s.sampling.whiteTies]
  sigma : Load e Word.Param M (.sp .param) 8 262184 p.s.sigma
  ties : Load e Word.Param M (.sp .param) 4 262292 p.s.sampling.whiteTies
  dimensions : VectorAt e Word.Param M (.sp .param) 4 262160 [p.s.width,p.s.dim]
  shape : VectorAt e Word.Param M (.sp .param) 4 262152 [p.s.count,p.s.digits]

variable {p : Plan} {heap : List Alloc} {M : Mem} {R : WriteSet} {tape : WordTape}

theorem ordinary : Ordinary white_kernel := ⟨fun _ => rfl,rfl,rfl⟩

theorem arguments (h : p.s.Valid) (placed : Placed heap) (r : p.Regions heap) (u : p.Id) :
    let P := p.prog heap
    Parameters p (P.env u) P.init := by
  let P := p.prog heap
  have addr : (P.env u).locate (.sp .param) =
      (white_kernel.vars 0).locate u.1 u.2 .param := rfl
  have coins := r.tape.lt placed (by decide) p.s.perturb_pos
  have coins : p.coins < 2^64 := by omega
  have draw := r.output.lt placed (by decide) h.coords_range.1
  have draw : p.draw < 2^64 := by omega
  have hn : p.s.n < 2^32 := by have := h.n_le; omega
  have hc : p.s.count < 2^32 := by have := h.towers; omega
  have hd : p.s.digits < 2^32 := by have := h.digits; omega
  have hw : p.s.width < 2^32 := by have := h.width_le; omega
  have pace : p.s.proposalWords < 2^32 := by have := p.pace; omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact Word.param (name:=white_kernel.params[1].name) (o:=0) (q:=p.coins)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      (by simpa using Nat.mod_eq_of_lt coins)
  · exact Word.param (name:=white_kernel.params[2].name) (o:=0) (q:=p.draw)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      (by simpa using Nat.mod_eq_of_lt draw)
  · exact Word.param (name:=white_kernel.params[0].name) (o:=144) (q:=p.s.packed)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      ((pack_get 32 p.s.fields 36).trans (Nat.mod_eq_of_lt (p.rounds h)))
  · exact Word.param (name:=white_kernel.params[0].name) (o:=20) (q:=p.s.packed)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      ((pack_get 32 p.s.fields 5).trans (Nat.mod_eq_of_lt h.dim))
  · exact Word.param (name:=white_kernel.params[0].name) (o:=4) (q:=p.s.packed)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      ((pack_get 32 p.s.fields 1).trans (Nat.mod_eq_of_lt hn))
  · exact Word.param (name:=white_kernel.params[0].name) (o:=56) (q:=p.s.packed)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      ((pack_get 32 p.s.fields 14).trans (Nat.mod_eq_of_lt pace))
  · exact Word.pair (name:=white_kernel.params[0].name) (o:=144) (q:=p.s.packed)
      (by decide) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      ((pack_get 32 p.s.fields 36).trans (Nat.mod_eq_of_lt (p.rounds h)))
      ((pack_get 32 p.s.fields 37).trans (Nat.mod_eq_of_lt (p.ties h)))
  · exact Word.param (name:=white_kernel.params[0].name) (o:=40) (q:=p.s.packed)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      (field64 p.s.fields 10 p.s.sigma rfl rfl (p.sigma_lt h))
  · exact Word.param (name:=white_kernel.params[0].name) (o:=148) (q:=p.s.packed)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      ((pack_get 32 p.s.fields 37).trans (Nat.mod_eq_of_lt (p.ties h)))
  · exact Word.pair (name:=white_kernel.params[0].name) (o:=16) (q:=p.s.packed)
      (by decide) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      ((pack_get 32 p.s.fields 4).trans (Nat.mod_eq_of_lt hw))
      ((pack_get 32 p.s.fields 5).trans (Nat.mod_eq_of_lt h.dim))
  · exact Word.pair (name:=white_kernel.params[0].name) (o:=8) (q:=p.s.packed)
      (by decide) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      ((pack_get 32 p.s.fields 2).trans (Nat.mod_eq_of_lt hc))
      ((pack_get 32 p.s.fields 3).trans (Nat.mod_eq_of_lt hd))

theorem Regions.target (r : p.Regions heap) (placed : Placed heap)
    (adm : (p.call heap).Admits white_kernel) (u : p.Id) :
    ((p.prog heap).env u).bytes .generic 4 4 (p.draw+p.s.drawStatus) = some p.status.locs ∧
    p.draw+p.s.drawStatus < 2^64 := by
  have loc := r.status.generic placed adm ordinary rfl u.1 u.2 (by decide) (show 0 < 1 by decide)
  rw [Nat.mul_zero,Nat.add_zero,Nat.add_zero] at loc
  exact ⟨Word.single_bytes loc,by have := r.status.end_le placed; omega⟩

theorem Regions.load (r : p.Regions heap) (adm : (p.call heap).Admits white_kernel)
    (u : p.Id) (allow : ∀ l, p.common l → R l)
    (words : ArrayAt M 4 0 8 p.s.perturbWords (fun j => (tape j).val))
    {i : ℕ} (hi : i < p.s.whiteWords) :
    Load ((p.prog heap).env u) R M (.sp .global) 8 (p.coins+8*i) (tape i).val := by
  have lt : i < p.s.perturbWords := by unfold perturbWords; omega
  refine (words _ lt).load (r.tape.locate adm ordinary u.1 u.2 (by decide) lt) ?_
  rintro _ ⟨j,hj,rfl⟩
  exact allow _ (.inr ⟨8*i+j,by omega,by simp⟩)

end Plan


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White

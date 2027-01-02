import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.UniformAddress
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TowerFields
import SigabaNeoStd.GPU.PTX.Block.PairRead

/-! # The uniform kernel's by-value parameters and global regions -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform.Args

open SigabaNeo.Lattices.GPU.Trapdoor.Uniform
open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 32768
set_option maxHeartbeats 6500000
set_option exponentiation.threshold 1536

structure Parameters (q : Args) (e : Env Reg Loc) (M : Mem) : Prop where
  tag : VectorAt e Word.Param M (.sp .param) 4 524328 [q.tower,q.s.length q.m]
  modulus : VectorAt e Word.Param M (.sp .param) 8 524288 [q.m.p,q.m.psi]
  key : Load e Word.Param M (.sp .param) 8 786432 q.key
  coins : Load e Word.Param M (.sp .param) 8 1048576 q.coins
  temp : Load e Word.Param M (.sp .param) 8 1310720 q.temp
  opts : VectorAt e Word.Param M (.sp .param) 4 262264 [q.s.m,q.s.sampling.radius]
  trials : VectorAt e Word.Param M (.sp .param) 4 262272 [q.s.sampling.publicTrials,q.s.sampling.secretTrials]
  n : Load e Word.Param M (.sp .param) 4 262148 q.s.n
  shape : VectorAt e Word.Param M (.sp .param) 4 262152 [q.s.count,q.s.digits]
  count : Load e Word.Param M (.sp .param) 4 262152 q.s.count
  dimensions : VectorAt e Word.Param M (.sp .param) 4 262160 [q.s.width,q.s.dim]
  dim : Load e Word.Param M (.sp .param) 4 262164 q.s.dim
  width : Load e Word.Param M (.sp .param) 4 262160 q.s.width
  columns : Load e Word.Param M (.sp .param) 4 262264 q.s.m

variable {q : Args} {heap : List Alloc}

theorem arguments (h : q.Valid) (placed : Placed heap) (r : q.Regions heap)
    (u : Linear.Threads q.count) :
    let P := q.prog heap
    Parameters q (P.env u) P.init := by
  let P := q.prog heap
  have addr : (P.env u).locate (.sp .param) =
      (uniform_kernel.vars 0).locate u.1 u.2 .param := rfl
  have key := r.status.end_le placed
  have key : q.key < 2^64 := by omega
  have coins := r.tape.lt placed (by decide) h.shape.key_pos
  have coins : q.coins < 2^64 := by omega
  have temp := r.tmp.lt placed (by decide) h.shape.temp_range.1
  have temp : q.temp < 2^64 := by omega
  have hd : q.s.digits < 2^32 := by have := h.shape.digits; omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact Word.pair (name:=uniform_kernel.params[1].name) (o:=40) (q:=q.s.tower q.tower q.m)
      (by decide) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      (TowerFields.index h.shape h.tower q.m) (TowerFields.length h.shape h.tower h.digits)
  · exact Word.pair (name:=uniform_kernel.params[1].name) (o:=0) (q:=q.s.tower q.tower q.m)
      (by decide) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      (TowerFields.prime q.tower h.modulus) (TowerFields.psi q.tower h.modulus)
  · exact Word.param (name:=uniform_kernel.params[2].name) (o:=0) (q:=q.key)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      (by simpa using Nat.mod_eq_of_lt key)
  · exact Word.param (name:=uniform_kernel.params[3].name) (o:=0) (q:=q.coins)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      (by simpa using Nat.mod_eq_of_lt coins)
  · exact Word.param (name:=uniform_kernel.params[4].name) (o:=0) (q:=q.temp)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      (by simpa using Nat.mod_eq_of_lt temp)
  · exact Word.pair (name:=uniform_kernel.params[0].name) (o:=120) (q:=q.s.packed)
      (by decide) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      ((pack_get 32 q.s.fields 30).trans (Nat.mod_eq_of_lt h.shape.m_range.2)) ((pack_get 32 q.s.fields 31).trans (Nat.mod_eq_of_lt h.r32))
  · exact Word.pair (name:=uniform_kernel.params[0].name) (o:=128) (q:=q.s.packed)
      (by decide) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      ((pack_get 32 q.s.fields 32).trans (Nat.mod_eq_of_lt h.ta32)) ((pack_get 32 q.s.fields 33).trans (Nat.mod_eq_of_lt h.tt32))
  · exact Word.param (name:=uniform_kernel.params[0].name) (o:=4) (q:=q.s.packed)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      ((pack_get 32 q.s.fields 1).trans (Nat.mod_eq_of_lt h.n32))
  · exact Word.pair (name:=uniform_kernel.params[0].name) (o:=8) (q:=q.s.packed)
      (by decide) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      ((pack_get 32 q.s.fields 2).trans (Nat.mod_eq_of_lt h.c32)) ((pack_get 32 q.s.fields 3).trans (Nat.mod_eq_of_lt hd))
  · exact Word.param (name:=uniform_kernel.params[0].name) (o:=8) (q:=q.s.packed)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      ((pack_get 32 q.s.fields 2).trans (Nat.mod_eq_of_lt h.c32))
  · exact Word.pair (name:=uniform_kernel.params[0].name) (o:=16) (q:=q.s.packed)
      (by decide) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      ((pack_get 32 q.s.fields 4).trans (Nat.mod_eq_of_lt h.w32)) ((pack_get 32 q.s.fields 5).trans (Nat.mod_eq_of_lt h.shape.dim))
  · exact Word.param (name:=uniform_kernel.params[0].name) (o:=20) (q:=q.s.packed)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      ((pack_get 32 q.s.fields 5).trans (Nat.mod_eq_of_lt h.shape.dim))
  · exact Word.param (name:=uniform_kernel.params[0].name) (o:=16) (q:=q.s.packed)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      ((pack_get 32 q.s.fields 4).trans (Nat.mod_eq_of_lt h.w32))
  · exact Word.param (name:=uniform_kernel.params[0].name) (o:=120) (q:=q.s.packed)
      (fun _ h => h) (by unfold Env.elems; rw [addr]; rfl) (fun _ => rfl)
      ((pack_get 32 q.s.fields 30).trans (Nat.mod_eq_of_lt h.shape.m_range.2))

theorem ordinary : Ordinary uniform_kernel := ⟨fun _ => rfl,rfl,rfl⟩

variable {u : Linear.Threads q.count} {tape : WordTape} {M : Mem} {R : Loc → Prop}

theorem Regions.target (r : q.Regions heap) (placed : Placed heap)
    (adm : (q.call heap).Admits uniform_kernel) (u : Linear.Threads q.count) :
    ((q.prog heap).env u).bytes .generic 4 4 (q.key+q.s.keyStatus) = some q.status.locs ∧
    q.key+q.s.keyStatus < 2^64 := by
  have loc := r.status.generic placed adm ordinary rfl u.1 u.2 (by decide) (show 0 < 1 by decide)
  rw [Nat.mul_zero,Nat.add_zero,Nat.add_zero] at loc
  exact ⟨Word.single_bytes loc,by have := r.status.end_le placed; omega⟩

theorem Regions.scan {p start trials : ℕ}
    (r : q.Regions heap) (placed : Placed heap) (adm : (q.call heap).Admits uniform_kernel)
    (u : Linear.Threads q.count) (allow : ∀ l, q.extra l → R l)
    (words : ArrayAt M 4 0 8 q.s.keyWords (fun j => (tape j).val))
    (limit : start+trials ≤ q.s.keyWords) (pos : 0 < trials) (fit : trials < 2^32)
    (hp : 1 < p) (lim : p < 2^64) (odd : Odd p) :
    Scan ((q.prog heap).env u) R M tape q.coins start trials p := by
  refine ⟨pos,fit,hp,lim,odd,fun j hj => ?_⟩
  have lt : start+j < q.s.keyWords := by omega
  rw [wordAddress_eq (hj.trans fit) (r.tape.lt placed (by decide) lt)]
  refine (words _ lt).load (r.tape.locate adm ordinary u.1 u.2 (by decide) lt) ?_
  rintro _ ⟨k,hk,rfl⟩
  exact allow _ (.inr (.inl ⟨8*(start+j)+k,by omega,by simp⟩))

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform.Args

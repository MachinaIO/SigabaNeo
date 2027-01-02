import SigabaNeoStd.Lattices.GPU.Runtime.Arena

namespace SigabaNeo.Lattices.GPU.Runtime
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

/-! Read-only inputs survive any number of private writes. Memory facts
refer to the actual addresses, and conversions to generic space require a
heap bound. -/

variable {a : ℕ} {p : Invocation a} {L : PtxHeapLayout a 1} {e : Env Reg Loc}
  {A M N : Mem} {R W : Loc → Prop} {sp : Win} {w i j n x : ℕ}

structure Accesses (A M : Mem) (R : Loc → Prop) : Prop where
  reads : ∀ l, ro 1 l → R l
  eq : ∀ l, ro 1 l → A l = M l

theorem Accesses.get (u : Accesses A M R) (h : Load e (ro 1) A sp w n x) :
    Load e R M sp w n x := h.transport u.reads u.eq

theorem Accesses.put (u : Accesses A M R) {k : ℕ} (hw : isWritableAllocIdx 1 k = true)
    (o w v : ℕ) : Accesses A (Word.put M k o w v) R := by
  refine ⟨u.reads,fun l h => (u.eq l h).trans (Word.frame _ ?_)⟩
  rintro ⟨j,hj,rfl⟩
  exact Bool.false_ne_true ((show isWritableAllocIdx 1 k = false from h).symm.trans hw)

namespace Arena

variable (d : Arena p L e A)
include d

theorem params : Load e (ro 1) A (.sp .param) 8 262144 L.paramsAddr := by
  have := d.ok.params_bounds.2.1
  exact (toNat_ofNat_lt (show L.paramsAddr < 2^64 by omega)) ▸ d.view.p0

theorem inputs : Load e (ro 1) A (.sp .param) 8 524288 L.inViewsDescAddr := by
  have := d.ok.inDesc_bounds.2.1
  exact (toNat_ofNat_lt (show L.inViewsDescAddr < 2^64 by omega)) ▸ d.view.p1

theorem outputs : Load e (ro 1) A (.sp .param) 8 786432 L.outViewsDescAddr := by
  have := d.ok.outDesc_bounds.2.1
  exact (toNat_ofNat_lt (show L.outViewsDescAddr < 2^64 by omega)) ▸ d.view.p2

theorem status : Load e (ro 1) A (.sp .param) 8 1572864 L.statusAddr := by
  have := d.ok.status_bounds.2.1
  exact (toNat_ofNat_lt (show L.statusAddr < 2^64 by omega)) ▸ d.view.p5

omit d in
theorem address {n o : ℕ} (h : n+o < 2^64) : (u n + u o).toNat = n+o := by
  rw [← UInt64.ofNat_add,toNat_ofNat_lt h]

theorem scalar {j : ℕ} (h : j < p.params.length) :
    Load e (ro 1) A (.sp .global) 8 (L.paramsAddr+8*j) (p.params[j]'h).toNat := by
  have := d.ok.params_bounds.2.1
  have v := d.view.scalar j h
  rw [off_eq,address (by omega)] at v
  exact v

theorem input (i : Fin a) :
    Load e (ro 1) A (.sp .global) 8 (L.inViewsDescAddr+16*i.val) (L.inAddrs i) := by
  have := d.ok.inDesc_bounds.2.1
  have inb := (d.ok.in_bounds i).2.1
  have v := d.view.input i
  rw [off_eq,address (by omega),toNat_ofNat_lt (by omega)] at v
  exact v

theorem output : Load e (ro 1) A (.sp .global) 8 L.outViewsDescAddr (L.outAddrs 0) := by
  have := d.ok.outDesc_bounds.2.1
  have outb := (d.ok.out_bounds 0).2.1
  have v := d.view.output 0
  rw [off_eq,address (by simp;omega),toNat_ofNat_lt (by omega)] at v
  exact v

theorem read (k : Fin a) (hi : i < (p.inputs k).count)
    (hw : (p.inputs k).width = 1 ∨ (p.inputs k).width = 2 ∨
      (p.inputs k).width = 4 ∨ (p.inputs k).width = 8) :
    Load e (ro 1) A (.sp .global) (p.inputs k).width
      (L.inAddrs k + (p.inputs k).width*i) ((p.inputs k).get i) := by
  let v := p.inputs k
  have b : v.width*i+v.width ≤ v.encode.size := by
    rw [Buffer.size_encode,Buffer.size,← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hi
  have c : L.inAddrs k + v.encode.size < 2^48 := (d.ok.in_bounds k).2.1
  have q := d.view.readAligned k v.width (v.width*i) hw (Nat.mul_mod_right ..) b
    (v.get i) (v.fits _) (fun _ hj => Buffer.byte hi hj)
  rw [addPtr,address (by omega)] at q
  exact q

theorem dest (hw : p.width = 4 ∨ p.width = 8) (hi : i < p.count) :
    e.elems (.sp .global) p.width 1 (L.outAddrs 0 + p.width*i) =
      some [(List.range p.width).map fun j => .heap 6 (p.width*i+j)] := by
  have b : p.width*i+p.width ≤ p.width*p.count := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
  have c : L.outAddrs 0 + p.width*p.count < 2^48 := (d.ok.out_bounds 0).2.1
  have q := d.view.write 0 p.width (p.width*i) hw (Nat.mul_mod_right ..) b
  rw [addPtr,address (by omega)] at q
  exact q

theorem store (hw : p.width = 4 ∨ p.width = 8) (hi : i < p.count)
    (own : ∀ l, bytes 6 (p.width*i) p.width l → W l)
    (space : sp = .generic ∨ sp = .sp .global) (M : Mem) (v : ℕ) :
    let N := Word.put M 6 (p.width*i) p.width v
    Written W M N (Store e N sp p.width (L.outAddrs 0 + p.width*i) v) := by
  apply Word.store M v _ own
  rcases space with rfl|rfl
  · rw [d.unified _ ((d.ok.out_bounds 0).1.trans (Nat.le_add_right ..))]
    exact d.dest hw hi
  · exact d.dest hw hi

end Arena
end SigabaNeo.Lattices.GPU.Runtime

import SigabaNeoStd.Lattices.GPU.Runtime.Shape
import SigabaNeoStd.Lattices.GPU.Runtime.Collect
import SigabaNeoStd.GPU.PTX.Block.Stride

namespace SigabaNeo.Lattices.GPU.Runtime
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

/-! Common register computations for the grid-stride kernels. -/
namespace Regs
open DoubleWord
local notation "B" => (2^64 : ℕ)

variable {a : ℕ} {p : Invocation a} {s : Shape} {i j x n w : ℕ} {t : p.Id}
  {e : Env Reg Loc} {L : PtxHeapLayout a 1} {M A : Mem} {R W : Loc → Prop}
  {sp : Win} {args : List ℕ}

def offset (ptr bytes : ℕ) := ofInt 64 ((ptr : ℤ) + (bytes : ℤ))
theorem offset_eq (ptr bytes : ℕ) : offset ptr bytes = (ptr+bytes)%B := by
  rw [offset,← Int.natCast_add,IntOp.asNat]

theorem index (t : p.Id) :
    plus (IntOp.wide t.1 256) (IntOp.extend t.2) = p.index t := by
  have hc := t.1.isLt
  have := p.grid.toNat_lt
  have ht : t.2.val < 256 := t.2.isLt
  rw [plus_eq, IntOp.wide_eq (by omega) (by decide), IntOp.extend_eq (by omega)]
  exact Nat.mod_eq_of_lt ((p.index_lt t).trans (p.step_lt.trans (by decide : 2^39 < B)))

theorem step (p : Invocation a) : low (IntOp.extend p.blocks) 256 = p.step := by
  rw [IntOp.extend_eq (by have := p.blocks_lt;omega),low_eq]
  exact Nat.mod_eq_of_lt (p.step_lt.trans (by decide : 2^39 < B))

theorem count (h : s.Valid) :
    low (low (low s.cols s.rows) s.limbs) s.degree = s.count := by
  simp only [low_eq,Nat.mod_mul_mod]
  have eq : s.cols*s.rows*s.limbs*s.degree = s.count := by
    unfold Shape.count Shape.polys Shape.stride;ring
  rw [eq,Nat.mod_eq_of_lt (h.bound.trans (by decide : 2^62 < B))]

theorem succ (hi : i < p.work) (limit : p.work < 2^62) : plus i p.step = i+p.step := by
  rw [plus_eq,Nat.mod_eq_of_lt (by have := p.step_lt;unfold base;omega)]

theorem limb (h : s.Valid) (hi : i < B) :
    Reduction.modWord (Reduction.divWord i s.degree (Reduction.inverse s.degree))
      s.limbs (Reduction.inverse s.limbs) = s.limb i := by
  rw [Reduction.div_eq hi h.degree h.small.2.2.1,
    Reduction.mod_eq ((Nat.div_le_self ..).trans_lt hi) h.limbs h.small.2.2.2.1]
  rfl

theorem move {n' : ℕ} (v : Load e R M sp w n x) (q : n' = n) :
    Load e R M sp w n' x := q.symm ▸ v

theorem equals {x' : ℕ} (v : Load e R M sp w n x) (q : x = x') :
    Load e R M sp w n x' := q ▸ v

structure Source (p : Invocation a) (L : PtxHeapLayout a 1)
    (e : Env Reg Loc) (M : Mem) (R : Loc → Prop) : Prop where
  ready : ∃ A, Arena p L e A ∧ Accesses A M R

theorem source (d : Arena p L e A) (r : Accesses A M R) : Source p L e M R :=
  ⟨A,d,r⟩

namespace Source
variable (u : Source p L e M R)
include u

theorem scalar (eq : p.params = s.params args) (v : s.Has args j x) :
    Load e R M (.sp .global) 8 (offset L.paramsAddr (8*j)) x := by
  obtain ⟨A,d,r⟩ := u.ready
  obtain ⟨h,hv⟩ := v
  have hi : j < p.params.length := by rw [eq];exact h
  have k := r.get (d.scalar hi)
  have := d.ok.params_bounds.2.1
  rw [offset_eq,Nat.mod_eq_of_lt (by omega)]
  exact equals k (by simp only [eq,hv])

theorem header (eq : p.params = s.params args)
    (v : s.header[j]? = some x) (lim : x < B) :
    Load e R M (.sp .global) 8 (offset L.paramsAddr (8*j)) x :=
  u.scalar eq (s.has_header args v lim)

theorem arg (eq : p.params = s.params args)
    (v : args[j]? = some x) (lim : x < B) :
    Load e R M (.sp .global) 8 (offset L.paramsAddr (8*(9+3*s.limbs+j))) x := by
  have l := u.scalar eq (s.has_arg v)
  rwa [Nat.mod_eq_of_lt lim] at l

theorem input (k : Fin a) :
    Load e R M (.sp .global) 8 (offset L.inViewsDescAddr (16*k.val)) (L.inAddrs k) := by
  obtain ⟨A,d,r⟩ := u.ready
  have := d.ok.inDesc_bounds.2.1
  exact move (r.get (d.input k)) ((offset_eq ..).trans (Nat.mod_eq_of_lt (by omega)))

theorem output :
    Load e R M (.sp .global) 8 (offset L.outViewsDescAddr 0) (L.outAddrs 0) := by
  obtain ⟨A,d,r⟩ := u.ready
  have := d.ok.outDesc_bounds.2.1
  exact move (r.get d.output) ((offset_eq ..).trans (Nat.mod_eq_of_lt (by omega)))

theorem read (k : Fin a) {v : Buffer} (b : p.inputs k = v) (hi : i < v.count)
    (hw : v.width = 1 ∨ v.width = 2 ∨ v.width = 4 ∨ v.width = 8) :
    Load e R M (.sp .global) v.width ((L.inAddrs k + v.width*i)%B) (v.get i) := by
  subst v
  obtain ⟨A,d,r⟩ := u.ready
  have lim := (d.ok.in_bounds k).2.1
  rw [Buffer.size_encode,Buffer.size] at lim
  have := Nat.mul_le_mul_left (p.inputs k).width hi.le
  exact move (r.get (d.read k hi hw)) (Nat.mod_eq_of_lt (by omega))

theorem readAt (k : Fin a) {v : Buffer} (b : p.inputs k = v)
    (hi : i < v.count) (hw : v.width = 2^j) (small : j ≤ 3) :
    Load e R M (.sp .global) (2^j) (IntOp.ptr (L.inAddrs k) i j) (v.get i) := by
  have w : v.width = 1 ∨ v.width = 2 ∨ v.width = 4 ∨ v.width = 8 := by
    rw [hw];interval_cases j <;> decide
  have k' := u.read k b hi w
  rw [hw] at k'
  exact move k' (by
    rw [IntOp.ptr,IntOp.disp,add_zero,IntOp.asNat,Nat.mod_mod,Nat.shiftLeft_eq,
      Nat.mul_comm i,Nat.add_mod_mod])

end Source

theorem storeAt (d : Arena p L e A) (hi : i < p.count)
    (hw : p.width = 2^j) (small : j = 2 ∨ j = 3)
    (own : ∀ l, bytes 6 (p.width*i) p.width l → W l)
    (space : sp = .generic ∨ sp = .sp .global) (M : Mem) (v : ℕ) :
    let N := Word.put M 6 (p.width*i) p.width v
    Written W M N (Store e N sp (2^j) (IntOp.ptr (L.outAddrs 0) i j) v) := by
  have lim : L.outAddrs 0 + p.width*p.count < 2^48 := (d.ok.out_bounds 0).2.1
  have := Nat.mul_le_mul_left p.width hi.le
  have w : p.width = 4 ∨ p.width = 8 := by rw [hw];rcases small with rfl|rfl <;> decide
  have k := d.store w hi own space M v
  rw [IntOp.ptr_eq (by rw [← hw];omega),← hw]
  exact k

def scaled (n : ℕ) (b : ℕ) := AluOp.apply (.shl 64) [n,b]

theorem scaled_eq {b : ℕ} (h : b ≤ 64) (n : ℕ) : scaled n b = n*2^b%B := by
  simp only [scaled,AluOp.apply,Nat.mod_eq_of_lt (by omega : b < 2^32),
    Nat.min_eq_left h,Nat.shiftLeft_eq]

def inverseAddr (param limbs k : ℕ) :=
  offset (plus param (scaled (plus (plus limbs 10) (scaled k 1)) 3)) 0

def qAddr (param k : ℕ) := offset (plus param (scaled k 3)) 72

theorem inverseAddr_eq (param limbs k : ℕ) :
    inverseAddr param limbs k = offset param (8*(9+limbs+(2*k+1))) := by
  simp only [inverseAddr,offset_eq,plus_eq,scaled_eq (by decide : 1 ≤ 64),
    scaled_eq (by decide : 3 ≤ 64),Nat.add_zero,Nat.mod_mod,base,Nat.mod_add_mod,
    Nat.add_mod_mod,Nat.mod_mul_mod]
  congr 1; ring

theorem qAddr_eq (param k : ℕ) : qAddr param k = offset param (8*(9+k)) := by
  simp only [qAddr,offset_eq,plus_eq,scaled_eq (by decide : 3 ≤ 64),
    base,Nat.mod_add_mod,Nat.add_mod_mod]
  congr 1;ring

end Regs
end SigabaNeo.Lattices.GPU.Runtime

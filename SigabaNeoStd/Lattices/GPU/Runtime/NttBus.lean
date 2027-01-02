import SigabaNeoStd.Lattices.GPU.Runtime.NttState

namespace SigabaNeo.Lattices.GPU.Runtime.Ntt
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 7500000

open Regs Reduction DoubleWord BitOps SigabaNeo.Lattices.NTT
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
variable {p j k m n a y : ℕ} {N : Mem} {s z : Thread}

open IntOp
variable {c : v.BlockId}

/-! Address arithmetic and reads from the in-place buffer. The input
descriptor continues to point to a separate, read-only allocation. -/
variable {f : ℕ → ℕ} {sp : Win}

theorem available (r : Accesses P.init M (ro 1)) (W : Loc → Prop) :
    Accesses P.init M (access W) := ⟨fun _ => Or.inl,r.eq⟩

theorem placed (h : Valid v) (hp : p < v.rows) (hi : i < v.n) :
    plus i (p*v.n) = v.index p i := by
  rw [plus_eq,add_comm]
  exact Nat.mod_eq_of_lt ((h.index hp hi).trans (h.shape.bound.trans (by decide)))

theorem readOutput (h : Valid v) (d : Device v.call P L code true)
    (hp : p < v.rows) (hi : i < v.n) (hw : v.s.width = 2^j)
    (row : v.holdsRow M p f) (own : ∀ l, v.cell p i l → R l)
    (space : sp = .generic ∨ sp = .sp .global) :
    Load (P.env t) R M sp (2^j) (IntOp.ptr (L.outAddrs 0) (v.index p i) j) (f i) := by
  have a := d.io t
  have bound : L.outAddrs 0 + v.s.width*v.s.count < 2^48 := (a.ok.out_bounds 0).2.1
  have ix := h.index hp hi
  have := Nat.mul_le_mul_left v.s.width ix.le
  rw [IntOp.ptr_eq (by rw [← hw];omega),← hw]
  refine (row i hi).load ?_ own
  rcases space with rfl|rfl
  · rw [a.unified _ ((a.ok.out_bounds 0).1.trans (Nat.le_add_right ..))]
    exact a.dest h.shape.width ix
  · exact a.dest h.shape.width ix

theorem write_agree (row : v.holdsRow N p f) (hi : i < v.n) (M : Mem) :
    ∀ l, v.cell p i l → v.put M p i (f i) l = N l :=
  Word.eq_on (Word.stored ..) (row i hi) (Nat.mod_eq_of_lt (row i hi).1)

theorem reload (h : Valid v) (u : Source v.call L (P.env t) M R) (p : ℕ) :
    Load (P.env t) R M (.sp .global) 8
      (offset (plus (pairAddr L.paramsAddr v.s.limbs (v.field p)) 72) 8) (Wide.mu (v.q p)).2 ∧
    Load (P.env t) R M (.sp .global) 8
      (offset (plus (plus L.paramsAddr (scaled (v.field p) 3)) 72) 0) (v.q p%B) := by
  have args : v.call.params = v.s.params v.args := rfl
  refine ⟨move (u.pair args (h.field p) rfl).2 ?_,move (u.field args (h.field p) rfl) ?_⟩
  · rw [offset_eq,plus_eq,offset_eq,base,Nat.mod_add_mod,Nat.add_assoc]
  · rw [qAddr,offset_eq,plus_eq,offset_eq,base,add_zero,Nat.mod_mod]


end SigabaNeo.Lattices.GPU.Runtime.Ntt

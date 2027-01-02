import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixAccumulate
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixBegin

/-! # An arbitrary number of batches per thread row -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform DoubleWord

set_option maxRecDepth 16384
set_option maxHeartbeats 3600000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Lanes}
  {i j k p : ℕ} {M N : Mem} {e : Env Reg Loc} {R : Loc → Prop}

variable {s w n f : ℕ}

def Job.loop (d : Job) (b : Plan) (i : ℕ) (f j s w n : ℕ) :=
  Dot.flush d.p (Dot.batch d.p) (Dot.loop d.p (Dot.batch d.p)
    (Dot.gather (d.lhs b i)) (Dot.gather (d.rhs b i)) b.inner f j s w n)

theorem complete (u : Setup b d heap t.1) (hs : s < base) (hw : w < base*base) :
    let P := b.prog heap
    let r := Dot.flush d.p (Dot.batch d.p) (s,w)
    r < base ∧ Through P t (d.input b t.1) blank P.init (Frame.flush b d t s w)
      P.init (Frame.sum b d t r) := by
  refine ⟨?_,flush u hw⟩
  simp only [Dot.flush]
  split
  · exact Nat.mod_lt _ (by decide)
  · exact hs

theorem loop (u : Setup b d heap t.1) (hi : xLane t.2 < b.extent t.1)
    (limit : b.inner ≤ j+4*f) (hs : s < base) (hw : w < base*base)
    (hn : Dot.batch d.p ≠ 0 → n < Dot.batch d.p) :
    let P := b.prog heap
    let r := d.loop b (xLane t.2) f j s w n
    r < base ∧ Through P t (d.input b t.1) blank P.init (Frame.test b d t j s w n)
      P.init (Frame.sum b d t r) := by
  induction f generalizing j s w n with
  | zero =>
    rw [Frame.test,ite_eq_right (by omega)]
    exact complete u hs hw
  | succ f ih =>
    rw [Frame.test,Job.loop,Dot.loop]
    by_cases hj : j < b.inner
    · simp only [hj,ite_true,Dot.gather,dite_true,Job.lhs,Job.rhs]
      have first := multiply (s:=s) (w:=w) (n:=n) u hi hj
      have ha := u.term_lt hi hj
      have more : b.inner ≤ j+4+4*f := by omega
      by_cases zero : Dot.batch d.p = 0
      · rw [ite_eq_left zero]
        have step := first.chain (direct u zero ha hs)
        have next := step.chain (increment u.valid hj)
        obtain ⟨lt,rest⟩ := ih more (Ntt.sum64_lt s (Barrett.reduce (d.term (xLane t.2) j) d.p) d.p)
          hw hn
        exact ⟨lt,next.chain rest⟩
      rw [ite_eq_right zero]
      have add := first.chain (addWide zero ha hw)
      have bound : (w+d.term (xLane t.2) j)%2^128 < base*base := Nat.mod_lt _ (by decide)
      by_cases full : n+1 = Dot.batch d.p
      · rw [ite_eq_left full]
        have step := add.chain (reduceBatch u bound (hn zero) full)
        have next := step.chain (increment u.valid hj)
        have lt : Dot.wideMod ((w+d.term (xLane t.2) j)%2^128) d.p < base*base := by
          rw [Dot.wideMod_eq u.layout.pos bound]
          exact (Nat.mod_lt _ u.layout.pos).trans (u.bound.trans (by decide))
        obtain ⟨le,rest⟩ := ih more hs lt (fun nz => Nat.pos_of_ne_zero nz)
        exact ⟨le,next.chain rest⟩
      · rw [ite_eq_right full]
        have step := add.chain (continueBatch (hn zero) full)
        have next := step.chain (increment u.valid hj)
        obtain ⟨le,rest⟩ := ih more hs bound (n:=n+1) (fun nz => lt_of_le_of_ne (hn nz) full)
        exact ⟨le,next.chain rest⟩
    · rw [ite_eq_right hj,ite_eq_right hj]
      exact complete u hs hw

def Job.part (d : Job) (b : Plan) (c i : ℕ) :=
  if localX i < b.extent c then d.partialSum b (localX i) (localY i) else 0

theorem slice (u : Setup b d heap t.1) :
    let P := b.prog heap
    let r := d.part b t.1 t.2
    r < base ∧ Through P t (d.input b t.1) blank P.init (P.env t).start
      P.init (Frame.sum b d t r) := by
  simp only [Job.part,← show xLane t.2 = localX t.2 from rfl]
  by_cases hi : xLane t.2 < b.extent t.1
  · rw [ite_eq_left hi]
    obtain ⟨lt,done⟩ := loop (f:=b.inner) (j:=yLane t.2) (s:=0) (w:=0) (n:=0) u hi
      (by omega) (by decide) (by decide) (fun nz => Nat.pos_of_ne_zero nz)
    exact ⟨lt,((gate u).chain (firstTest u hi)).chain done⟩
  · rw [ite_eq_right hi]
    exact ⟨by decide,(gate u).chain (inactive hi)⟩


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product

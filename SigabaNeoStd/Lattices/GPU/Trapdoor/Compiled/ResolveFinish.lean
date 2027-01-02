import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ResolveStore
import SigabaNeoStd.GPU.PTX.Block.Finite

/-! # Six-limb comparison and return flag -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Resolve

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient

set_option maxRecDepth 32000
set_option maxHeartbeats 7100000

variable {n m : ℕ} {a : Site} {t : Threads n m} {P : Machine (Threads n m)}
  {x y q i j k l : ℕ} {M N : Mem} {s z : Thread} {R W : Loc → Prop}

set_option exponentiation.threshold 1024


open Choice (FiniteLane Path)
variable {c : Test} {r v w : ℕ}

structure Compared (a : Site) (flag : Bool) (s z : Thread) : Prop where
  safe : z.fault = false
  pc : z.pc = a.stop 2592
  result : z.regs (a.r 2353) = some flag.toNat
  frame : ∀ i < a.r 227, a.call.cc ≠ some i → ∀ x, s.regs i = some x → z.regs i = some x

def area (a : Site) (t : Threads n m) (l : Loc) := inputs a t l ∨ pair a t l

theorem localArea (l : Loc) : area a t l ↔ Depot.whole a.frame t l := by
  constructor
  · rintro ((h | h | h) | h | h) <;> exact Depot.region.whole h (by cases a <;> decide)
  · rintro ⟨j,hj,h⟩
    change j < 44 at hj
    by_cases h₀ : j < 12
    · exact .inl (.inl ⟨j,h₀,h⟩)
    by_cases h₁ : j < 18
    · exact .inr (.inr ⟨j-12,by omega,by rw [show 12+(j-12) = 0+j by omega]; exact h⟩)
    by_cases h₂ : j < 30
    · exact .inl (.inr (.inl ⟨j-18,by omega,by rw [show 18+(j-18) = 0+j by omega]; exact h⟩))
    by_cases h₃ : j < 38
    · exact .inl (.inr (.inr ⟨j-30,by omega,by rw [show 30+(j-30) = 0+j by omega]; exact h⟩))
    exact .inr (.inl ⟨j-38,by omega,by rw [show 38+(j-38) = 0+j by omega]; exact h⟩)

theorem finishCompare (u : Ready a P t) (h : c.Valid)
    (hr : r < 2^64) (hv : v < 2^64) (hw : w < 2^64)
    (out : has a t 38 6 c.threshold N) (dst : has a t 12 6 (c.draw r v w) N)
    (live : Live s (returned a c r v w)) :
    ∃ z, Lane P t (pair a t) M N s z (pair a t) ∧ Compared a (c.accept r v w) s z := by
  have size : a.coin.size = 6 := by cases a <;> rfl
  have arrays : Lex.Arrays a.coin (P.env t) (pair a t) N
      (c.draw r v w) c.threshold (atWord a 12) (atWord a 38) := by
    refine Depot.arrays a.coin u.mem ?_ ?_ ?_ ?_ ?_
    · rw [size]; exact dst
    · rw [size]; exact out
    · rw [size]; exact (by decide : 12+6 ≤ 44)
    · rw [size]; exact (by decide : 38+6 ≤ 44)
    · rw [size]
      exact fun _ e => e.symm
  obtain ⟨b,go,g,keep⟩ := publish (M:=M) u hr hv hw out dst _ live
  obtain ⟨z,back,frame,result⟩ := a.coin_code.run (N:=N) u.code arrays
    (by rw [size]; exact Coin.value_lt h.high hr hv hw)
    (by rw [size]; exact Cutoff.cutoff_lt ..) g.safe
    (g.pc.trans (by cases a <;> rfl)) (g.reg _ _ (by cases a <;> rfl))
    (g.reg _ _ (by cases a <;> rfl))
  have steps := Spec.seq go back.path (fun _ e n => (n e).elim) (fun _ _ _ => rfl)
  simp only [blank,false_or,or_false] at steps
  refine ⟨z,steps,back.safe,back.line.trans (by cases a <;> rfl),?_,?_⟩
  · rw [show a.r 2353 = a.coin.base+3 by cases a <;> rfl,result,Lex.order_bit]
    simp [Test.accept,Bool.toNat]
  · intro i hi _ x hx
    rw [frame.frame _ (hi.trans (by cases a <;> decide))]
    exact keep _ (hi.trans (by cases a <;> decide)) _ hx

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Resolve

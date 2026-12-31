import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttArithmetic
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttAddress
import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Passes

/-!
# Register pairs of the compiled radix-four transforms
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 680000

open Transform
noncomputable section

variable {p : ℕ} [Fact p.Prime] {s l g k c i : ℕ}

def value (x : ℕ → ZMod p) (i : ℕ) : UInt64 := u (x i).val

def factor (t : Table p) (f : Bool) (j : ℕ) :=
  u (t.entry f (Ownership.staged j))

def quotient (t : Table p) (f : Bool) (j : ℕ) :=
  u (shoupWord (shoup64 (t.entry f (Ownership.staged j)) p))

/-- The arithmetic in the two listings adds the upper word first. -/
theorem reverse_plus (t : Table p) (a b : ZMod p) :
    plus (u b.val) (u a.val) (u p) = u (Table.add a b).val := by
  rw [plus_table t, t.add_eq, add_comm,t.add_eq]

theorem forward_pair (t : Table p) (hs : Ownership.Pass s) (hl : l = 0 ∨ l = 1)
    (hg : g < 256) (hk : k < 4) (h : Ownership.Lower l k) (x : ℕ → ZMod p) :
    let i := Ownership.position s g k
    let j := Ownership.position s g (k + Ownership.laneHalf l)
    let e := Ownership.twiddle s l i
    let y := t.layer true (s+l) x
    plus (value x j) (value x i) (u p) = value y i ∧
    times (minus (value x i) (value x j) (u p)) (factor t true e) (quotient t true e) (u p) =
      value y j := by
  have eq := t.registers hs hl hg hk h true x
  have bound := t.entry_lt true (Ownership.staged_lt (twiddle_lt (g := g) hs hl hk h))
  simp only [Table.butterfly,↓reduceIte,Prod.mk.injEq] at eq
  dsimp only [value,factor,quotient]
  rw [reverse_plus t,minus_table t,times_table t _ bound,eq.1,eq.2]
  exact ⟨rfl,rfl⟩

theorem inverse_pair (t : Table p) (hs : Ownership.Pass s) (hl : l = 0 ∨ l = 1)
    (hg : g < 256) (hk : k < 4) (h : Ownership.Lower l k) (x : ℕ → ZMod p) :
    let i := Ownership.position s g k
    let j := Ownership.position s g (k + Ownership.laneHalf l)
    let e := Ownership.twiddle s l i
    let y := t.layer false (s+l) x
    let v := timesRev (value x j) (factor t false e) (quotient t false e) (u p)
    plus v (value x i) (u p) = value y i ∧
      minusRev (value x i) v (u p) = value y j := by
  have eq := t.registers hs hl hg hk h false x
  have bound := t.entry_lt false (Ownership.staged_lt (twiddle_lt (g := g) hs hl hk h))
  simp only [Table.butterfly,Bool.false_eq_true,↓reduceIte,Prod.mk.injEq] at eq
  dsimp only [value,factor,quotient]
  rw [timesRev_table t _ bound,reverse_plus t,minusRev_table t,eq.1,eq.2]
  exact ⟨rfl,rfl⟩

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt

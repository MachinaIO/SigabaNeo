import ExpLUT.InitRingRound

namespace ExpLUT.InitPTX.Ring
open Lachesis Lachesis.Front Verify
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

namespace Fourier
variable {l m t i k : Nat} {w : Words} {r : Raw} {a : Tables}

def trapPoly (q : Nat) (r : Raw) (i k : Nat) : Vec (ZMod q) :=
  memo 0 fun j => (r.trap i k j : ZMod q)

def inner (a : Tables) (r : Raw) (t k i j : Nat) : ZMod (a.q t) :=
  schoolbook (liftVec (a.q t) (r.left i t)) (trapPoly (a.q t) r i k) j

def trapColumn (a : Tables) (r : Raw) (m i t j : Nat) : ZMod (a.q t) :=
  if i < m then (r.left i t j : ZMod (a.q t)) else
    (if (i-m)/3 = t ∧ j = 0 then 2^(10*((i-m)%3)) else 0) -
      ∑ k ∈ Finset.range m, inner a r t (i-m) k j

theorem trap_cast (r : Raw) (a : Tables) (l i k t : Nat) (hp : 0 < a.q t) :
    liftVec (a.q t) ((r.data l a).trap i k t) = trapPoly (a.q t) r i k := by
  unfold liftVec trapPoly
  congr 1;funext j
  simp only [Raw.data,memo_eq]
  have nonneg : 0 ≤ r.trap i k j % a.q t := Int.emod_nonneg _ (by omega)
  rw [← Int.cast_natCast, Int.toNat_of_nonneg nonneg, ZMod.intCast_mod]

theorem inner_cast (ok : Valid a l) (h : Inputs l m w a r) (ht : t < l)
    (hi : i < m) (k j : Nat) (hj : j < 16) :
    let x := r.left i t
    let y := (r.data l a).trap i k t
    (a.modular.mul t x y j : ZMod (a.q t)) = inner a r t k i j := by
  have hp := (h.size t (by omega)).1
  have left : Canonical a t (r.left i t) := fun u hu => (h.left i hi t ht u hu).2
  have trap : Canonical a t ((r.data l a).trap i k t) := by
    intro u hu
    simp only [Raw.data,memo_eq]
    have := Int.emod_lt_of_pos (r.trap i k u) (show (0 : Int) < a.q t by omega)
    omega
  have eq := (multiply ok (by omega) left trap j hj).2
  rw [trap_cast _ _ _ _ _ _ hp] at eq
  exact eq

theorem acc_cast (ok : Valid a l) (h : Inputs l m w a r) (ht : t < l)
    {n : Nat} (hn : n ≤ m) (k j : Nat) (hj : j < 16) :
    let u := (r.data l a).acc a.modular n k t j
    u < a.q t ∧ (u : ZMod (a.q t)) = ∑ i ∈ Finset.range n, inner a r t k i j := by
  have hp := (h.size t (by omega)).1
  induction n with
  | zero => simp [SetupData.acc,Tables.modular,hp]
  | succ n ih =>
    simp only [SetupData.acc,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,
      Ops.mac,memo_eq,Finset.sum_range_succ]
    let p := a.modular.mul t (r.left n t) ((r.data l a).trap n k t) j
    let u := (r.data l a).acc a.modular n k t j
    change (p+u)%a.q t < a.q t ∧ (((p+u)%a.q t : Nat) : ZMod (a.q t)) = _
    refine ⟨Nat.mod_lt _ hp,?_⟩
    rw [ZMod.natCast_mod,Nat.cast_add,add_comm]
    exact congrArg₂ (·+·) (ih (by omega)).2 (inner_cast ok h ht (by omega) k j hj)

theorem column_cast (ok : Valid a l) (h : Inputs l m w a r) (ht : t < l)
    (i j : Nat) (hj : j < 16) :
    ((r.data l a).column a.modular m i t j : ZMod (a.q t)) = trapColumn a r m i t j := by
  unfold trapColumn SetupData.column
  split
  · rfl
  simp only [memo_eq]
  have acc := acc_cast ok h ht (Nat.le_refl m) (i-m) j hj
  let u := (r.data l a).acc a.modular m (i-m) t j
  have small : u < a.q t := acc.1
  change (((gadget (i-m) t j+a.q t-u)%a.q t : Nat) : ZMod (a.q t)) = _
  rw [ZMod.natCast_mod,Nat.cast_sub (by omega),Nat.cast_add,ZMod.natCast_self,add_zero,acc.2]
  simp only [gadget,memo_eq]
  split <;> simp

end Fourier
end ExpLUT.InitPTX.Ring

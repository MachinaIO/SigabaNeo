import ExpLUT.FlowFactorClose

/-! Aligned byte intervals for the input, the roots and both slotted matrices. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

structure Span (f : Factor) (a size : Nat) (rw : Bool) : Prop where
  bound : a + size ≤ 2^64
  align : a % 8 = 0
  sub : ∀ x n, a ≤ x → x+n ≤ a+size →
    f.own x n ∨ (rw = false ∧ f.input x n)

variable {f : Factor} {x a z size k n w : Nat} {rw : Bool}

theorem Span.read (s : Span f a size rw) (off : Nat)
    (addr : x = a + off) (le : off + k*n ≤ size) (dvd : k*n ∣ 8) (al : k*n ∣ off) :
    f.port.read w (.sp .global) k n x := by
  subst x
  refine ⟨dvd.trans (by decide),Nat.mod_eq_zero_of_dvd (Nat.dvd_add (dvd.trans (Nat.dvd_of_mod_eq_zero s.align)) al),?_⟩
  exact (s.sub _ _ (by omega) (by omega)).elim Or.inr (fun r => Or.inl r.2)

theorem Span.write (s : Span f a size true) (off : Nat)
    (addr : x = a + off) (le : off + k*n ≤ size) (dvd : k*n ∣ 8) (al : k*n ∣ off) :
    f.port.write w (.sp .global) k n x w := by
  subst x
  refine ⟨dvd.trans (by decide),Nat.mod_eq_zero_of_dvd (Nat.dvd_add (dvd.trans (Nat.dvd_of_mod_eq_zero s.align)) al),?_,rfl⟩
  exact (s.sub _ _ (by omega) (by omega)).resolve_right (by simp)

def Factor.trap (f : Factor) (j : Nat) :=
  f.base + ftraps f.wide + 48 * (f.slot * frect f.wide + j)

def Factor.cell (f : Factor) (j : Nat) :=
  f.base + flower f.wide + 48 * (f.slot * fsquare f.wide + j)

theorem Factor.trap_span (f : Factor) (j : Nat) (hj : j < frect f.wide) :
    Span f (f.trap j) 48 true := by
  have hb := f.room
  have ha := f.align
  have hi := f.active
  refine ⟨?_,?_,?_⟩
  · cases hw : f.wide <;> simp [Factor.trap,hw,ftraps,frect,fstatus] at * <;> omega
  · cases hw : f.wide <;> simp [Factor.trap,hw,ftraps,frect] at * <;> omega
  · intro x n lo hi'
    left; left
    cases hw : f.wide <;> simp [Factor.trap,hw,ftraps,frect,inside] at * <;> omega

theorem Factor.cell_span (f : Factor) (j : Nat) (hj : j < fsquare f.wide) :
    Span f (f.cell j) 48 true := by
  have hb := f.room
  have ha := f.align
  have hi := f.active
  refine ⟨?_,?_,?_⟩
  · cases hw : f.wide <;> simp [Factor.cell,hw,flower,fsquare,fstatus] at * <;> omega
  · cases hw : f.wide <;> simp [Factor.cell,hw,flower,fsquare] at * <;> omega
  · intro x n lo hi'
    left; right; left
    cases hw : f.wide <;> simp [Factor.cell,hw,flower,fsquare,inside] at * <;> omega

theorem Factor.root_span (f : Factor) (j : Nat) (hj : j < 32) :
    Span f (f.base + froots f.wide + j * 48) 48 false := by
  have hb := f.room
  have ha := f.align
  refine ⟨?_,?_,?_⟩
  · cases hw : f.wide <;> simp [hw,froots,fstatus] at * <;> omega
  · cases hw : f.wide <;> simp [hw,froots] at * <;> omega
  · intro x n lo hi
    right; refine ⟨rfl,Or.inl ?_⟩
    cases hw : f.wide <;> simp [hw,froots,ftraps] at * <;> omega

theorem Factor.input_span (f : Factor) (j : Nat) (hj : j < frect f.wide) :
    Span f (f.base + finput f.wide + j*128) 128 false := by
  have hb := f.room
  have ha := f.align
  refine ⟨?_,?_,?_⟩
  · cases hw : f.wide <;> simp [hw,finput,frect,fstatus] at * <;> omega
  · cases hw : f.wide <;> simp [hw,finput] at * <;> omega
  · intro x n lo hi
    right; refine ⟨rfl,Or.inl ?_⟩
    cases hw : f.wide <;> simp [hw,finput,frect,ftraps] at * <;> omega

theorem Factor.scale_span (f : Factor) : Span f (f.base + fscale f.wide) 48 false := by
  have hb := f.room
  have ha := f.align
  refine ⟨?_,?_,?_⟩
  · cases hw : f.wide <;> simp [hw,fscale,fstatus] at * <;> omega
  · cases hw : f.wide <;> simp [hw,fscale] at * <;> omega
  · intro x n lo hi
    right; refine ⟨rfl,Or.inr ?_⟩
    cases hw : f.wide <;> simp [hw,fscale,fstatus] at * <;> omega

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.Span.read
#print axioms Flow.Span.write
#print axioms Flow.Factor.trap_span
#print axioms Flow.Factor.cell_span
#print axioms Flow.Factor.root_span
#print axioms Flow.Factor.input_span
#print axioms Flow.Factor.scale_span
end ExpLUT

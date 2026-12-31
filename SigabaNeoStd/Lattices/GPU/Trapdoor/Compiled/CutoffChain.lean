import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CutoffIncrement

/-!
# Coverage of every path through both increment chains
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Cutoff
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 3800000

open PtxSym.Block.Straight
open Mac (Site)

set_option exponentiation.threshold 1024

namespace Increment

set_option maxHeartbeats 16000000
set_option maxRecDepth 52000

def last (m : Bool) : ℕ := if m then 7 else 6

def finish (m : Bool) : ℕ := if m then 458 else 95

def count (m : Bool) : ℕ → ℕ
  | 0 => if m then 4 else 3
  | i+1 => 5+i

def offset (m : Bool) : ℕ → ℕ
  | 0 => if m then 391 else 40
  | i+1 => offset m i + count m i + 1

variable {m : Bool} {p : ℕ → ℕ} {k : ℕ} {C : List PInstr} {c : Site}

theorem instruction (code : Regions c C) (hk : k < last m) :
    Gate c C (offset m k) (count m k) (flag m k+1) (finish m) := by
  cases m
  · change k < 6 at hk
    interval_cases k
    · exact code.arg0
    · exact code.arg1
    · exact code.arg2
    · exact code.arg3
    · exact code.arg4
    · exact code.arg5
  · change k < 7 at hk
    interval_cases k
    · exact code.mul0
    · exact code.mul1
    · exact code.mul2
    · exact code.mul3
    · exact code.mul4
    · exact code.mul5
    · exact code.mul6

theorem evaluation (p : ℕ → ℕ) (hk : k < last m) :
    Segment (offset m k) (count m k) (before m p k)
      ((flag m k+1,stop p k)::live m p k) := by
  cases m
  · change k < 6 at hk
    interval_cases k
    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · change k < 7 at hk
    interval_cases k
    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem tail_code (m : Bool) (code : Regions c C) : Slice c C (offset m (last m)) 11 := by
  cases m
  · exact code.arg6
  · exact code.mul7

theorem tail_value (m : Bool) (p : ℕ → ℕ) :
    Segment (offset m (last m)) 11 (before m p (last m)) (tailRegs m p) := by
  cases m
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem} {s : Thread}

theorem chain (code : Regions c C) (hc : (P.env t).code = C)
    (hp : ∀ i < 8, p i < 2^32)
    (h : Ready c s (offset m 0) (before m p 0)) :
    ∃ z, Lane P t R M N s z blank ∧ Ready c z (finish m) (completed m p) ∧ Keep c s z := by
  suffices step : ∀ n i, i+n = last m → ∀ a, Ready c a (offset m i) (before m p i) →
      ∃ z, Lane P t R M N a z blank ∧ Ready c z (finish m) (completed m p) ∧ Keep c a z from
    step (last m) 0 (Nat.zero_add _) s h
  intro n
  induction n with
  | zero =>
    intro i he a start
    rw [Nat.add_zero] at he
    subst i
    obtain ⟨z,path,⟨safe,pc,regs⟩,keep⟩ := (tail_code m code).run (R := R) (M := M) (N := N)
      hc (tail_value m p) start
    have eq : offset m (last m)+11 = finish m := by cases m <;> rfl
    rw [eq] at pc
    exact ⟨z,path,⟨safe,pc,full hp regs⟩,keep⟩
  | succ n ih =>
    intro i he a start
    have hi : i < last m := by omega
    have hl : last m ≤ 7 := by cases m <;> decide
    obtain ⟨z,path,⟨safe,pc,regs⟩,keep⟩ :=
      (instruction code hi).run (R := R) (M := M) (N := N) hc (evaluation p hi) start
    have branch := stop_zero hp (i := i) (by omega)
    by_cases h0 : carry p i = 0
    · rw [ite_eq_right (mt branch.mp (not_not_intro h0))] at pc
      exact ⟨z,path,⟨safe,pc,early (by omega) hp regs h0⟩,keep⟩
    · rw [ite_eq_left (branch.mpr h0)] at pc
      obtain ⟨b,rest,out,g⟩ := ih (i+1) (by omega) z ⟨safe,pc,regs⟩
      exact ⟨b,path.before rest,out,keep.trans g⟩

end Increment

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Cutoff

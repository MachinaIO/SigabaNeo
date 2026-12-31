import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CutoffEnter
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CutoffStart

/-!
# The two compiled increments, including their carry predicates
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

/-- The second increment retains the carry as a full extra word. -/
abbrev extended (m : Bool) (v : ℕ) : Straight.File ℕ := if m then [(425,v)] else []

def source (m : Bool) (i : ℕ) : Reg :=
  if m then (⟨0,0⟩ : Site).piWord i else inputReg i

def target (m : Bool) (i : ℕ) : Reg :=
  if m then scaledReg i else (⟨0,0⟩ : Site).qWord i

def flag (m : Bool) (i : ℕ) : Reg :=
  if m then (if i = 0 then 423 else 424+4*i) else 100+4*i

def saved (m : Bool) (j : ℕ) : Reg := (if m then 427 else 103)+4*j

/-- The first add tests for a zero sum. Subsequent adds compare the sum
with the original unsigned word. -/
def device (p : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 =>
    let y := (AluOp.add 32).apply [p 0,1]
    (y,(AluOp.setp .eq 32 true).apply [y,0])
  | i+1 =>
    let y := (AluOp.add 32).apply [p (i+1),AluOp.selp.apply [1,0,(device p i).2]]
    (y,(AluOp.setp .lt 32 false).apply [y,p (i+1)])

def stop (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => (AluOp.setp .ne 32 true).apply [(device p 0).1,0]
  | i+1 => (AluOp.setp .ge 32 false).apply [(device p (i+1)).1,p (i+1)]

private theorem signedZero (x : ℕ) (hx : x < 2^32) : Lachesis.toInt 32 x = 0 ↔ x = 0 := by
  unfold Lachesis.toInt
  split <;> omega

theorem device_eq {p : ℕ → ℕ} (hp : ∀ i < 8, p i < 2^32) {i : ℕ} (hi : i < 8) :
    device p i = (sum p i,carry p i) := by
  induction i with
  | zero =>
    rw [device,carry_zero]
    change (sum p 0, if Cmp.eq.on 32 true (sum p 0) 0 then 1 else 0) = _
    have hz : Lachesis.toInt 32 0 = 0 := by decide
    simp only [Cmp.on,Cmp.test,ite_true,beq_iff_eq,hz,signedZero _ (sum_lt _ _)]
  | succ i ih =>
    have hc := carry_le p i
    have sel : AluOp.selp.apply [1,0,(device p i).2] = carry p i := by
      rw [ih (by omega)]
      change (if carry p i = 0 then 0 else 1) = _
      split <;> omega
    rw [device,sel,carry_succ]
    change (sum p (i+1), if Cmp.lt.on 32 false (sum p (i+1)) (p (i+1)) then 1 else 0) = _
    simp only [Cmp.on,Cmp.test,Bool.false_eq_true,ite_false,Nat.mod_eq_of_lt (sum_lt _ _),
      Nat.mod_eq_of_lt (hp _ hi),decide_eq_true_eq,Int.ofNat_lt]

theorem stop_zero {p : ℕ → ℕ} (hp : ∀ i < 8, p i < 2^32) {i : ℕ} (hi : i < 8) :
    stop p i = 0 ↔ carry p i ≠ 0 := by
  cases i with
  | zero =>
    rw [stop,device_eq hp hi,carry_zero]
    change (if Cmp.ne.on 32 true (sum p 0) 0 then 1 else 0) = 0 ↔ _
    have hz : Lachesis.toInt 32 0 = 0 := by decide
    simp [Cmp.on,Cmp.test,hz,signedZero _ (sum_lt _ _)]
  | succ i =>
    rw [stop,device_eq hp hi,carry_succ]
    change (if Cmp.ge.on 32 false (sum p (i+1)) (p (i+1)) then 1 else 0) = 0 ↔ _
    have hx := hp _ hi
    have hy := sum_lt p (i+1)
    simp [Cmp.on,Cmp.test]
    omega

def partialWords (p : ℕ → ℕ) (k i : ℕ) :=
  if i ≤ k then (device p i).1 else p i

/-- Registers live after word `k`. The compiler recopies all saved sums
before each branch out of the chain. -/
def live (m : Bool) (p : ℕ → ℕ) (k : ℕ) :=
  (flag m k,(device p k).2) ::
    (cells k (saved m) (fun j => (device p (j+1)).1) ++
      (extended m 0 ++ cells 8 (target m) (partialWords p k)))

def before (m : Bool) (p : ℕ → ℕ) : ℕ → Straight.File ℕ
  | 0 => cells 8 (source m) p
  | k+1 => live m p k

def tailRegs (m : Bool) (p : ℕ → ℕ) :=
  extended m (AluOp.selp.apply [2^64-1,0,(device p 7).2]) ++
    cells 8 (target m) (fun i => (device p i).1)

def completed (m : Bool) (p : ℕ → ℕ) :=
  extended m (top p) ++ cells 8 (target m) (sum p)

variable {c : Site} {m : Bool} {s : Thread} {p : ℕ → ℕ}

theorem full (hp : ∀ i < 8, p i < 2^32) (h : Known s c.base (tailRegs m p)) :
    Known s c.base (completed m p) := by
  have e : AluOp.selp.apply [2^64-1,0,(device p 7).2] = top p := by
    rw [device_eq hp (by decide),top]
    change (if carry p 7 = 0 then 0 else 2^64-1) = _
    have := carry_le p 7
    split <;> split <;> omega
  rw [tailRegs,known_append,e,known_cells] at h
  rw [completed,known_append,known_cells]
  exact ⟨h.1,fun i hi => by simpa only [device_eq hp hi] using h.2 i hi⟩

theorem early {k : ℕ} (hk : k < 7) (hp : ∀ i < 8, p i < 2^32)
    (h : Known s c.base (live m p k)) (hc : carry p k = 0) :
    Known s c.base (completed m p) := by
  have e := carry_stable hc (7-k) (fun i _ hi => hp i (by omega))
  rw [show k + (7-k) = 7 by omega] at e
  rw [live,Known,known_append,known_append,known_cells,known_cells] at h
  rw [completed,known_append,known_cells,top,e.1]
  refine ⟨h.2.2.1,?_⟩
  intro i hi
  rw [h.2.2.2 i hi,partialWords]
  split
  · rw [device_eq hp hi]
  next h => rw [e.2 i (by omega) (by omega)]

theorem sum_word (r : ℕ) {i : ℕ} (hi : i < 8) :
    sum (Fixed.word r) i = Fixed.word (Fixed.add 8 r 1) i := by
  have h := inc_pack (p := Fixed.word r) 7 (fun _ _ => Fixed.word_lt _ _)
  have h0 : Limbs.pack (Fixed.word r) 8 = r % 2^(32*8) := by
    have hl : Limbs.pack (Fixed.word r) 8 = Fixed.slice r 0 8 :=
      Limbs.pack_congr (fun j _ => by simp)
    rw [hl,Fixed.slice_eq];simp
  rw [h0] at h
  have hx : Limbs.pack (sum (Fixed.word r)) 8 < 2^(32*8) :=
    Limbs.pack_lt fun _ _ => sum_lt _ _
  have he : Limbs.pack (sum (Fixed.word r)) 8 = Fixed.add 8 r 1 := by
    unfold Fixed.add
    have ht := congrArg (· % 2^(32*8)) h
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx,Nat.mod_add_mod] at ht
    exact ht
  rw [← he,Limbs.word_pack (fun _ _ => sum_lt _ _) hi]

end Increment

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Cutoff

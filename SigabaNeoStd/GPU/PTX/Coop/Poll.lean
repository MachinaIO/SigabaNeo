import SigabaNeoStd.GPU.PTX.Coop.Atomic

namespace PtxSym.Block.Coop
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192


/-! The two signed polling predicates recognized by the decoder.
The spin is disabled until the sense bit changes, regardless of the
number of arrivals that have occurred since the last release. -/
variable {ptrReg : Reg}
variable {h old : Bool} {v addr : ℕ} {e : Env Reg Loc} {s : Thread}
  {dst pred : Reg} {m m' : Mem} {x y : Val}

def test (old : Bool) : Cmp := if old then .lt else .gt
def bound (old : Bool) : ℕ := if old then 0 else 4294967295
def guardFor (old : Bool) := Cond.cmp (test old) 32 true (bound old) true

def spinInstr (ptrReg : Reg) (old : Bool) (dst pred : Reg) : Instr Reg :=
  .spin (.strong .acquire .gpu) .generic 4 dst (counterAddr ptrReg) (test old) true (.imm (bound old)) pred true

def pollEvent (old : Bool) (x y : Val) : StepOut Loc :=
  ⟨[[.acc ⟨locations,.read (.strong .acquire .gpu) .ret x⟩],
    [.acc ⟨locations,.read (.strong .acquire .gpu) (.wait (guardFor old)) y⟩]],[]⟩

def afterPoll (s : Thread) (old : Bool) (dst pred : Reg) (v : ℕ) :=
  ((s.set dst v).set pred (AluOp.apply (.setp (test old) 32 true) [v,bound old])).adv

theorem positive_test (hv : Sense h v) : Cmp.gt.on 32 true v 4294967295 = !h := by
  rw [Cmp.on,ite_eq_left rfl,Cmp.test,show toInt 32 4294967295 = -1 by decide]
  rw [toInt,Nat.mod_eq_of_lt hv.1]
  have hx := hv.2
  have hh := hv.1
  cases h <;> simp at hx <;> split <;> simp <;> omega

theorem negative_test (hv : Sense h v) : Cmp.lt.on 32 true v 0 = h := by
  rw [Cmp.on,ite_eq_left rfl,Cmp.test,show toInt 32 0 = 0 by decide]
  rw [toInt,Nat.mod_eq_of_lt hv.1]
  have hx := hv.2
  have hh := hv.1
  cases h <;> simp at hx <;> split <;> simp <;> omega

theorem guard_ok (hv : Sense h v) :
    (guardFor old).eval (.num v) = some true ↔ old ≠ h := by
  cases old
  · change some ((Cmp.gt.on 32 true v 4294967295) != true) = some true ↔ _
    rw [positive_test hv]
    cases h <;> decide
  · change some ((Cmp.lt.on 32 true v 0) != true) = some true ↔ _
    rw [negative_test hv]
    cases h <;> decide

theorem spin_fits (old : Bool) (x y : Val) :
    fits (fun _ => True) blank (pollEvent old x y) := by
  simp [fits,pollEvent,within]

theorem spin_transfer (hv : Sense h v) (a : Has m v) (ne : old ≠ h) :
    Transfer m (pollEvent old (.num v) (.num v)) m :=
  .poll32 rfl hv.1 a.read ((guard_ok hv).mpr ne)

theorem spin_unique (hv : Sense h v) (a : Has m v) (tr : Transfer m (pollEvent old x y) m') :
    x = .num v ∧ y = .num v ∧ m' = m ∧ old ≠ h := by
  cases tr with
  | poll32 _ b read ready =>
    have eq := a.identify hv.1 b read
    rw [eq] at ready ⊢
    exact ⟨rfl,rfl,rfl,(guard_ok hv).mp ready⟩

theorem spin_step (hf : s.fault = false) (ha : s.val e (counterAddr ptrReg) = some addr)
    (ptr : e.bytes .generic 4 4 addr = some locations) (old : Bool)
    (dst pred : Reg) (x y : Val) (a : ℕ) :
    step e s none (spinInstr ptrReg old dst pred) (x,y,a) =
      if Loaded 4 y a then some (pollEvent old x y,afterPoll s old dst pred a) else none := by
  unfold spinInstr step Instr.step
  by_cases l : Loaded 4 y a <;>
    simp [hf,Guard.eval,ha,ptr,pollEvent,l,guardFor,afterPoll]

theorem spin_ok (hf : s.fault = false) (hc : e.code[s.pc]? = some (none,spinInstr ptrReg old dst pred))
    (ha : s.val e (counterAddr ptrReg) = some addr) (ptr : e.bytes .generic 4 4 addr = some locations)
    (hv : Sense h v) (a : Has m v) :
    Valid e s (pollEvent old (.num v) (.num v)) (afterPoll s old dst pred v) ∧
    ∀ r z m', Valid e s r z → Transfer m r m' →
      r = pollEvent old (.num v) (.num v) ∧ z = afterPoll s old dst pred v ∧ m' = m ∧ old ≠ h := by
  unfold Valid
  rw [hc]
  constructor
  · refine ⟨(.num v,.num v,v),?_⟩
    rw [spin_step hf ha ptr,ite_eq_left (show Loaded 4 (.num v) v from (Nat.mod_eq_of_lt hv.1).symm)]
  · rintro r z m' ⟨⟨x,y,w⟩,ok⟩ tr
    rw [spin_step hf ha ptr] at ok
    split at ok
    · rename_i ld
      cases ok
      obtain ⟨rfl,rfl,rfl,ne⟩ := spin_unique hv a tr
      have ev : w = v := ld.trans (Nat.mod_eq_of_lt hv.1)
      rw [ev]
      exact ⟨rfl,rfl,rfl,ne⟩
    · contradiction

end PtxSym.Block.Coop

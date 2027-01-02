import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CutoffPack
import SigabaNeoStd.Lattices.GPU.Trapdoor.Wide
import SigabaNeoStd.GPU.PTX.Block.Prefix

/-!
# Most-significant-word first scans of two local arrays
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Lex
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 2250000

/-- The variants that return a numeric ordering initialize it to
zero on each pass. The others branch directly on equality. -/
structure Site where
  pc : ℕ
  base : ℕ
  size : ℕ
  clear : Bool
  equal : ℕ
  left : ℕ
  right : ℕ

def Site.stop (c : Site) := c.pc+3+c.clear.toNat
def Site.temp (c : Site) := c.base+3+c.clear.toNat

structure Code (c : Site) (C : List PInstr) : Prop where
  small : c.size ≤ 12
  left : c.left < c.base
  right : c.right < c.base
  start : C[c.pc]? = some (none,.alu .mov c.base [.imm c.size])
  dec : C[c.pc+1]? = some (none,.alu (.add 32) (c.base+1) [.reg c.base,.imm 4294967295])
  test : C[c.pc+2]? = some (none,.alu (.setp .eq 32 true) (c.base+2) [.reg c.base,.imm 0])
  init : c.clear = true → C[c.pc+3]? = some (none,.alu .mov (c.base+3) [.imm 0])
  done : C[c.stop]? = some (some (c.base+2,true),.bra c.equal)
  mul : C[c.stop+1]? = some (none,.alu (.mulWide 32 true) c.temp [.reg (c.base+1),.imm 4])
  addrL : C[c.stop+2]? =
    some (none,.alu (.add 64) (c.temp+1) [.reg c.left,.reg c.temp])
  addrR : C[c.stop+3]? =
    some (none,.alu (.add 64) (c.temp+2) [.reg c.right,.reg c.temp])
  loadR : C[c.stop+4]? =
    some (none,.ld .weak (.sp .local) 4 [c.temp+3] (.disp (c.temp+2) 64 0))
  loadL : C[c.stop+5]? =
    some (none,.ld .weak (.sp .local) 4 [c.temp+4] (.disp (c.temp+1) 64 0))
  cmp : C[c.stop+6]? = some (none,.alu (.setp .eq 32 true) (c.temp+5)
    [.reg (c.temp+4),.reg (c.temp+3)])
  update : C[c.stop+7]? = some (none,.alu .mov c.base [.reg (c.base+1)])
  back : C[c.stop+8]? = some (some (c.temp+5,true),.bra (c.pc+1))

/-- Both address calculations fit before truncation. -/
structure Arrays (c : Site) (e : Env Reg Loc) (R : Loc → Prop) (M : Mem) (x y l r : ℕ) : Prop where
  lo : l+4*c.size < 2^64
  hi : r+4*c.size < 2^64
  left : ∀ i < c.size, Load e R M (.sp .local) 4 (l+4*i) (Fixed.word x i)
  right : ∀ i < c.size, Load e R M (.sp .local) 4 (r+4*i) (Fixed.word y i)

def Frame (c : Site) (s z : Thread) : Prop := ∀ a < c.base, z.regs a = s.regs a

def Start (c : Site) (s : Thread) (i l r : ℕ) :=
  s.fault = false ∧ s.pc = c.pc+1 ∧ s.regs c.base = some i ∧
    s.regs c.left = some l ∧ s.regs c.right = some r

/-- `same` is possible only when no unequal pair was found. In that
case the decrement wraps at zero without accessing index −1. -/
inductive Result (c : Site) (z : Thread) : Bool → Bool → Prop
  | same (pc : z.pc = c.equal) (cleared : c.clear = true → z.regs (c.base+3) = some 0) :
    Result c z true true
  | diff {a b : ℕ} (pc : z.pc = c.stop+9) (ha : a < 2^32) (hb : b < 2^32)
      (hl : z.regs (c.temp+4) = some a) (hr : z.regs (c.temp+3) = some b) (ne : a ≠ b) :
    Result c z (decide (b < a)) (decide (a < b))

variable {T : Type} {P : Machine T} {t : T} {R : Loc → Prop} {M N : Mem}
  {s : Thread} {c : Site} {C : List PInstr} {x y l r i a k : ℕ}

theorem Frame.trans {u z : Thread} (a : Frame c s u) (b : Frame c u z) : Frame c s z :=
  fun _ hr => (b _ hr).trans (a _ hr)

/-- The registers outside the range from `base` to `temp+6`. -/
def Free (c : Site) (a : ℕ) : Prop := a < c.base ∨ c.temp+6 < a

/-- Every register outside the range of the loop keeps its value. -/
def Outside (c : Site) (s z : Thread) : Prop := ∀ a, Free c a → z.regs a = s.regs a

theorem Outside.trans {u z : Thread} (p : Outside c s u) (q : Outside c u z) :
    Outside c s z :=
  fun _ hr => (q _ hr).trans (p _ hr)

theorem Outside.frame {z : Thread} (p : Outside c s z) : Frame c s z :=
  fun _ hr => p _ (.inl hr)

/-- A free register is none of the first registers of the loop. -/
theorem Free.base (h : Free c a) (hk : k ≤ 3) : a ≠ c.base+k := by
  unfold Free Site.temp at h
  omega

/-- A free register is none of the seven temporaries. -/
theorem Free.temp (h : Free c a) (hk : k ≤ 6) : a ≠ c.temp+k := by
  unfold Free at h
  have : c.base ≤ c.temp := by unfold Site.temp;omega
  omega

theorem Free.counter (h : Free c a) : a ≠ c.base := h.base (k := 0) (by decide)

theorem Free.first (h : Free c a) : a ≠ c.temp := h.temp (k := 0) (by decide)

theorem equal32 {a b : ℕ} (ha : a < 2^32) (hb : b < 2^32) :
    (AluOp.setp .eq 32 true).apply [a,b] = if a = b then 1 else 0 := by
  change (if Cmp.eq.on 32 true a b then 1 else 0) = _
  have h : Lachesis.toInt 32 a = Lachesis.toInt 32 b ↔ a = b := by
    unfold Lachesis.toInt
    split_ifs <;> omega
  simp only [Cmp.on,Cmp.test,ite_true,beq_iff_eq,h]

theorem times4 (hi : i < 12) : (AluOp.mulWide 32 true).apply [i,4] = 4*i := by
  interval_cases i <;> rfl

theorem displacement {a : ℕ} (ha : a < 2^64) : Lachesis.ofInt 64 ((a : ℤ) + 0) = a := by
  unfold Lachesis.ofInt
  omega

theorem countdown (code : Code c C) (hc : (P.env t).code = C)
    (hi : i ≤ c.size) (h : Start c s i l r) :
    ∃ z, Prefix P t R M N C s c.stop z ∧ Outside c s z ∧
      z.regs (c.base+1) = some ((i+4294967295)%2^32) ∧
      z.regs (c.base+2) = some (if i = 0 then 1 else 0) ∧
      (c.clear = true → z.regs (c.base+3) = some 0) := by
  obtain ⟨safe,pc,cnt,_,_⟩ := h
  have h₀ := Prefix.start (R := R) (M := M) (N := N) hc safe pc
  have h₁ := h₀.alu code.dec [i,4294967295] ((i+4294967295)%2^32)
    rfl (by simp [TState.val,cnt]) rfl rfl
  have small := code.small
  have h₂ := h₁.alu code.test [i,0] (if i = 0 then 1 else 0)
    rfl (by simp [TState.val,TState.set,TState.adv,cnt]) rfl
    (equal32 (by omega) (by decide))
  by_cases h : c.clear = true
  · have next := h₂.mov (code.init h) 0 rfl
    rw [Site.stop,h]
    refine ⟨_,next,?_,?_,?_,?_⟩
    · intro a ha
      simp [TState.set,TState.adv,ha.base (k := 3) (by decide),ha.base (k := 2) (by decide),
        ha.base (k := 1) (by decide)]
    all_goals simp [TState.set,TState.adv]
  · rw [Site.stop,Bool.eq_false_iff.mpr h]
    refine ⟨_,h₂,?_,?_,?_,by simp⟩
    · intro a ha
      simp [TState.set,TState.adv,ha.base (k := 2) (by decide),ha.base (k := 1) (by decide)]
    all_goals simp [TState.set,TState.adv]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Lex

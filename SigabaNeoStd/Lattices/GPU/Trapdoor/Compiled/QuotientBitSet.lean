import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientBitWords

/-!
# Setting one bit of a local 256-bit quotient

The compiled site has two entries. The first twelve instructions set the
bit. The last three decrement the bit index and close the loop, and are
also reached directly when the trial subtraction is skipped.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Bit
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 2250000

/-- `cur` holds the bit index, `next` receives its predecessor and `base`
points at the least significant quotient word. The twelve registers from
`temp` are scratch. -/
structure Site where
  pc : ℕ
  cur : ℕ
  next : ℕ
  base : ℕ
  temp : ℕ
  back : ℕ

def Site.join (c : Site) := c.pc+12
def Site.exit (c : Site) := c.pc+15
def Site.flag (c : Site) := c.temp+11

structure Code (c : Site) (C : List PInstr) : Prop where
  cur : c.cur < c.temp
  next : c.next < c.temp
  base : c.base < c.temp
  distinct : c.cur ≠ c.next
  low : C[c.pc]? = some (none,.alu (.and 32) c.temp [.reg c.cur,.imm 31])
  one : C[c.pc+1]? = some (none,.alu .mov (c.temp+1) [.imm 1])
  mask : C[c.pc+2]? = some (none,.alu (.shl 32) (c.temp+2) [.reg (c.temp+1),.reg c.temp])
  sign : C[c.pc+3]? = some (none,.alu (.shr 32 true) (c.temp+3) [.reg c.cur,.imm 31])
  bias : C[c.pc+4]? = some (none,.alu (.shr 32 false) (c.temp+4) [.reg (c.temp+3),.imm 27])
  sum : C[c.pc+5]? = some (none,.alu (.add 32) (c.temp+5) [.reg c.cur,.reg (c.temp+4)])
  slot : C[c.pc+6]? = some (none,.alu (.shr 32 true) (c.temp+6) [.reg (c.temp+5),.imm 5])
  scale : C[c.pc+7]? = some (none,.alu (.mulWide 32 true) (c.temp+7) [.reg (c.temp+6),.imm 4])
  addr : C[c.pc+8]? = some (none,.alu (.add 64) (c.temp+8) [.reg c.base,.reg (c.temp+7)])
  load : C[c.pc+9]? =
    some (none,.ld .weak (.sp .local) 4 [c.temp+9] (.disp (c.temp+8) 64 0))
  merge : C[c.pc+10]? = some (none,.alu (.or 32) (c.temp+10) [.reg (c.temp+9),.reg (c.temp+2)])
  store : C[c.pc+11]? =
    some (none,.st .weak (.sp .local) 4 (.disp (c.temp+8) 64 0) [.reg (c.temp+10)])
  dec : C[c.join]? = some (none,.alu (.add 32) c.next [.reg c.cur,.imm 4294967295])
  test : C[c.join+1]? = some (none,.alu (.setp .gt 32 true) c.flag [.reg c.cur,.imm 0])
  branch : C[c.join+2]? = some (some (c.flag,true),.bra c.back)

/-- Registers outside the eleven temporaries of the update. -/
def Kept (c : Site) (s z : Thread) : Prop :=
  ∀ r, r < c.temp ∨ c.temp+10 < r → z.regs r = s.regs r

variable {T : Type} {P : Machine T} {t : T} {R W : Loc → Prop} {M N : Mem}
  {s : Thread} {c : Site} {C : List PInstr} {q i b : ℕ}

/-- The word containing bit `i` is read, combined with the bit and
written back. `b` is the address of the least significant word. -/
theorem set (code : Code c C) (hc : (P.env t).code = C)
    (hi : i < 256) (hq : q % 2^(i+1) = 0) (hb : b+32 ≤ 2^64)
    (load : Load (P.env t) R M (.sp .local) 4 (b+4*(i/32)) (Fixed.word q (i/32)))
    (store : Store (P.env t) N (.sp .local) 4 (b+4*(i/32)) (Fixed.word (q+2^i) (i/32)) W)
    (safe : s.fault = false) (line : s.pc = c.pc)
    (cur : s.regs c.cur = some i) (base : s.regs c.base = some b) :
    ∃ z, Lane P t R M N s z W ∧ z.fault = false ∧ z.pc = c.join ∧ Kept c s z := by
  have sc := code.cur
  have sb := code.base
  have fit : b+4*(i/32) < 2^64 := by omega
  have h₀ := Prefix.start (R := R) (M := M) (N := N) hc safe line
  have h₁ := h₀.alu code.low [i,31] (i%32) rfl (by simp [TState.val,cur]) rfl (low i)
  have h₂ := h₁.mov code.one 1 rfl
  have h₃ := h₂.alu code.mask [1,i%32] (2^(i%32)) rfl
    (by simp [TState.val,TState.adv,TState.set]) rfl (mask i)
  have h₄ := h₃.alu code.sign [i,31] 0 rfl
    (by simp [TState.val,TState.adv,TState.set,sc.ne,show c.cur ≠ c.temp+1 by omega,
      show c.cur ≠ c.temp+2 by omega,cur]) rfl (sign hi)
  have h₅ := h₄.alu code.bias [0,27] 0 rfl
    (by simp [TState.val,TState.adv,TState.set]) rfl rfl
  have h₆ := h₅.alu code.sum [i,0] i rfl
    (by simp [TState.val,TState.adv,TState.set,sc.ne,show c.cur ≠ c.temp+1 by omega,
      show c.cur ≠ c.temp+2 by omega,show c.cur ≠ c.temp+3 by omega,
      show c.cur ≠ c.temp+4 by omega,cur]) rfl
    (Nat.mod_eq_of_lt (show i+0 < 2^32 by omega))
  have h₇ := h₆.alu code.slot [i,5] (i/32) rfl
    (by simp [TState.val,TState.adv,TState.set]) rfl (slot hi)
  have h₈ := h₇.alu code.scale [i/32,4] (4*(i/32)) rfl
    (by simp [TState.val,TState.adv,TState.set]) rfl (scale hi)
  have h₉ := h₈.alu code.addr [b,4*(i/32)] (b+4*(i/32)) rfl
    (by simp [TState.val,TState.adv,TState.set,sb.ne,show c.base ≠ c.temp+1 by omega,
      show c.base ≠ c.temp+2 by omega,show c.base ≠ c.temp+3 by omega,
      show c.base ≠ c.temp+4 by omega,show c.base ≠ c.temp+5 by omega,
      show c.base ≠ c.temp+6 by omega,show c.base ≠ c.temp+7 by omega,base]) rfl
    (Nat.mod_eq_of_lt fit)
  have h₁₀ := h₉.load code.load load
    (by simp [TState.val,TState.adv,TState.set];unfold Lachesis.ofInt;omega)
  have h₁₁ := h₁₀.alu code.merge [Fixed.word q (i/32),2^(i%32)] (Fixed.word (q+2^i) (i/32)) rfl
    (by simp [TState.val,TState.adv,TState.set]) rfl (merge hq)
  have write := Lane.store (R := R) (M := M) h₁₁.safe (h₁₁.next code.store)
    (by simp [TState.val,TState.adv,TState.set];unfold Lachesis.ofInt;omega)
    (by simp [TState.val,TState.adv,TState.set]) store
  refine ⟨_,h₁₁.path.before write,h₁₁.safe,congrArg (·+1) h₁₁.line,?_⟩
  intro r hr
  simp [TState.adv,TState.set,show r ≠ c.temp by omega,show r ≠ c.temp+1 by omega,
    show r ≠ c.temp+2 by omega,show r ≠ c.temp+3 by omega,show r ≠ c.temp+4 by omega,
    show r ≠ c.temp+5 by omega,show r ≠ c.temp+6 by omega,show r ≠ c.temp+7 by omega,
    show r ≠ c.temp+8 by omega,show r ≠ c.temp+9 by omega,show r ≠ c.temp+10 by omega]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Bit

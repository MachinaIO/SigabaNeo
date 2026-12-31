import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientInit
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ScalarProduct

/-!
# The scalar product and square before the quotient

Legitimate Gaussian sampling divides the square of a 128-bit numerator by
the product of two 128-bit values. The compiler unrolls both
multiplications into 32-bit limbs and forms five pointers into the local
frame between them. The block has 153 instructions, reads no memory,
writes no memory and has no branch. It ends just before the stores of the
numerator.

The three compiled copies differ only by a register offset. `program`
lists the block once with registers relative to the base register of a
site, and `Code` compares it with the decoded instructions of a site. The
evaluator `eval` runs the listing over symbolic 64-bit values, so the
registers at the exit are the rows of `ScalarProduct.lean` by reduction.

`run` states the exit over natural numbers. The eight words of the product
lie in the registers that `Normalize.Site.word` names, the eight words of
the square in those of `Shift.Site.word`, and every register outside the
block keeps its value.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Scalar.Arithmetic
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open PtxSym.Block.Straight (File find scan Tracks Reads)
open Sum.DecisionFirst (word_nat)
open Product (and_lt shr_lt shr32_nat val_halves)

set_option maxRecDepth 62000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 512

/-! ## Symbolic evaluation over 64-bit values -/

def source (ρ : File UInt64) : Src Reg → Option UInt64
  | .reg r => find ρ r
  | .imm n => cond (Nat.blt n 18446744073709551616) (some (UInt64.ofNat n)) none
  | _ => none

def sources (ρ : File UInt64) : List (Src Reg) → Option (List UInt64)
  | [] => some []
  | a::t => (source ρ a).bind fun x => (sources ρ t).map (x :: ·)

/-- An instruction evaluates when `symOp` models its operation exactly. -/
def eval : Straight.Eval UInt64 := fun ρ o args => (sources ρ args).bind (symOp o)

theorem sources_sound {b : ℕ} {s : Thread} {ρ : File UInt64}
    (h : Tracks UInt64.toNat b s ρ) (e : Env Reg Loc) {args : List (Src Reg)}
    {xs : List UInt64} (ok : sources ρ args = some xs) :
    args.length = xs.length ∧
      (args.map (Straight.shift b)).mapM (s.val e) = some (xs.map UInt64.toNat) := by
  induction args generalizing xs with
  | nil =>
    cases ok
    exact ⟨rfl,rfl⟩
  | cons a t ih =>
    obtain ⟨x,hx,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ys,hy,rfl⟩ := Option.map_eq_some_iff.mp rest
    obtain ⟨len,read⟩ := ih hy
    have hv : s.val e (Straight.shift b a) = some x.toNat := by
      cases a with
      | reg r => exact h r x hx
      | imm n =>
        change cond (Nat.blt n 18446744073709551616) (some (UInt64.ofNat n)) none = some x at hx
        cases hb : Nat.blt n 18446744073709551616 <;> rw [hb] at hx
        · cases hx
        · cases hx
          exact congrArg some (toNat_ofNat_lt (Nat.blt_eq.mp hb)).symm
      | _ => cases hx
    refine ⟨congrArg (·+1) len,?_⟩
    rw [List.map_cons,List.mapM_cons,hv,read]
    rfl

theorem eval_sound {b : ℕ} : Straight.Sound eval UInt64.toNat b := by
  intro s ρ o args v h e ok
  obtain ⟨xs,hx,hop⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨apply,spec,arity⟩ := symOp_sound hop
  obtain ⟨len,read⟩ := sources_sound h e hx
  exact ⟨_,len.trans arity,read,spec,apply⟩

/-- The requested registers of a scanned file. -/
def Holds (f : File UInt64) : File UInt64 → Prop
  | [] => True
  | (r,v)::σ => find f r = some v ∧ Holds f σ

theorem Holds.reads {b : ℕ} {s : Thread} {f σ : File UInt64}
    (h : Tracks UInt64.toNat b s f) (ok : Holds f σ) : Reads UInt64.toNat b s σ := by
  intro r v hv
  induction σ with
  | nil => cases hv
  | cons a σ ih =>
    obtain ⟨j,y⟩ := a
    rcases List.mem_cons.mp hv with e|e
    · cases e
      exact h _ _ ok.1
    · exact ih ok.2 e

/-! ## The program -/

def mul (d a b : Reg) : PInstr := (none,.alu (.mulLo 64) d [.reg a,.reg b])
def add (d a b : Reg) : PInstr := (none,.alu (.add 64) d [.reg a,.reg b])
def offset (d a : Reg) (k : ℕ) : PInstr := (none,.alu (.add 64) d [.reg a,.imm k])
def high (d a : Reg) : PInstr := (none,.alu (.shr 64 false) d [.reg a,.imm 32])
def low (d a : Reg) : PInstr := (none,.alu (.and 64) d [.reg a,.imm 4294967295])
def narrow (d a : Reg) : PInstr := (none,.alu (.cvt 32 64 false) d [.reg a])

/-- The 153 instructions with registers relative to the base register.
The product takes 78 instructions, the pointers five and the square 70. -/
def program : List PInstr :=
  [low 15 8,low 16 12,mul 17 16 15,narrow 18 17,high 19 17,high 20 12,mul 21 20 15,add 22 19 21,
   high 23 22,low 24 13,mul 25 24 15,add 26 23 25,high 27 26,mul 28 15 14,add 29 27 28,high 30 29,
   high 31 8,mul 32 16 31,low 33 22,add 34 32 33,narrow 35 34,high 36 34,mul 37 20 31,low 38 26,
   add 39 36 38,add 40 39 37,high 41 40,mul 42 24 31,low 43 29,add 44 41 43,add 45 44 42,
   high 46 45,mul 47 31 14,add 48 46 30,add 49 48 47,high 50 49,low 51 9,mul 52 16 51,low 53 40,
   add 54 52 53,narrow 55 54,high 56 54,mul 57 20 51,low 58 45,add 59 56 58,add 60 59 57,
   high 61 60,mul 62 24 51,low 63 49,add 64 61 63,add 65 64 62,high 66 65,mul 67 51 14,
   add 68 66 50,add 69 68 67,high 70 69,mul 71 16 10,low 72 60,add 73 71 72,narrow 74 73,
   high 75 73,mul 76 20 10,low 77 65,add 78 75 77,add 79 78 76,narrow 80 79,high 81 79,
   mul 82 24 10,low 83 69,add 84 81 83,add 85 84 82,narrow 86 85,high 87 85,mul 88 14 10,
   add 89 87 70,add 90 89 88,narrow 91 90,high 92 90,offset 93 0 0,offset 94 0 32,offset 95 0 64,
   offset 96 0 96,offset 97 0 120,low 98 1,mul 99 98 98,narrow 100 99,high 101 99,high 102 1,
   mul 103 102 98,add 104 101 103,high 105 104,low 106 2,mul 107 106 98,add 108 105 107,
   high 109 108,mul 110 98 5,add 111 109 110,high 112 111,low 113 104,add 114 103 113,
   narrow 115 114,high 116 114,mul 117 102 102,low 118 108,add 119 116 118,add 120 119 117,
   high 121 120,mul 122 106 102,low 123 111,add 124 121 123,add 125 124 122,high 126 125,
   mul 127 102 5,add 128 126 112,add 129 128 127,high 130 129,low 131 120,add 132 107 131,
   narrow 133 132,high 134 132,low 135 125,add 136 134 135,add 137 136 122,high 138 137,
   mul 139 106 106,low 140 129,add 141 138 140,add 142 141 139,high 143 142,mul 144 106 5,
   add 145 143 130,add 146 145 144,high 147 146,low 148 137,add 149 110 148,narrow 150 149,
   high 151 149,low 152 142,add 153 151 152,add 154 153 127,narrow 155 154,high 156 154,
   low 157 146,add 158 156 157,add 159 158 144,narrow 160 159,high 161 159,mul 162 5 5,
   add 163 161 147,add 164 163 162,narrow 165 164,high 166 164,narrow 167 166]

/-- The block assigns exactly the relative registers 15 to 167. -/
def permit (r : Reg) : Bool := Nat.ble 15 r && Nat.ble r 167

theorem permit_range {r : ℕ} (h : permit r = true) : 15 ≤ r ∧ r ≤ 167 := by
  unfold permit at h
  rw [Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq] at h
  exact h

/-! ## Values -/

/-- The registers that the block reads. `p` addresses the local frame.
`l h` are the halves of the numerator and `xl xh`, `yl yh` those of the two
factors. The upper half of each high register has its own register. -/
def inputs (p l h xl xh yl yh : UInt64) : File UInt64 :=
  [(0,p),(1,l),(2,h),(5,shrw 64 h 32),(8,xl),(9,xh),(10,shrw 64 xh 32),
   (12,yl),(13,yh),(14,shrw 64 yh 32)]

/-- Output word `k` of the compiled product of `xl xh` and `yl yh`. -/
def product (xl xh yl yh : UInt64) : ℕ → UInt64 :=
  Product.Mul.out (xl &&& 4294967295) (shrw 64 xl 32) (xh &&& 4294967295) (shrw 64 xh 32)
    (yl &&& 4294967295) (shrw 64 yl 32) (yh &&& 4294967295) (shrw 64 yh 32)

/-- The register left by the last shift of the product. -/
def productTop (xl xh yl yh : UInt64) : UInt64 :=
  shrw 64 (Product.Mul.row3 (xl &&& 4294967295) (shrw 64 xl 32) (xh &&& 4294967295) (shrw 64 xh 32)
    (yl &&& 4294967295) (shrw 64 yl 32) (yh &&& 4294967295) (shrw 64 yh 32)).c3 32

/-- Output word `k` of the compiled square of `l h`. -/
def square (l h : UInt64) : ℕ → UInt64 :=
  Product.Square.out (l &&& 4294967295) (shrw 64 l 32) (h &&& 4294967295) (shrw 64 h 32)

/-- The 64-bit sum whose low half is word three of the square. -/
def squareWide (l h : UInt64) : UInt64 :=
  (Product.Square.row3 (l &&& 4294967295) (shrw 64 l 32) (h &&& 4294967295) (shrw 64 h 32)).c0

/-- The registers at the exit that later blocks read. -/
def outputs (p l h xl xh yl yh : UInt64) : File UInt64 :=
  [(18,product xl xh yl yh 0),(35,product xl xh yl yh 1),(55,product xl xh yl yh 2),
   (74,product xl xh yl yh 3),(80,product xl xh yl yh 4),(86,product xl xh yl yh 5),
   (91,product xl xh yl yh 6),(92,productTop xl xh yl yh),
   (93,p+UInt64.ofNat 0),(94,p+UInt64.ofNat 32),(95,p+UInt64.ofNat 64),
   (96,p+UInt64.ofNat 96),(97,p+UInt64.ofNat 120),
   (100,square l h 0),(115,square l h 1),(133,square l h 2),(149,squareWide l h),
   (150,square l h 3),(155,square l h 4),(160,square l h 5),(165,square l h 6),
   (167,square l h 7)]

/-- The listing evaluates on every input, and the registers at its end are
the rows of the schoolbook product and square. -/
theorem checked (p l h xl xh yl yh : UInt64) :
    ∃ f, scan eval permit 153 program (inputs p l h xl xh yl yh) = some f ∧
      Holds f (outputs p l h xl xh yl yh) :=
  ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    trivial⟩

/-! ## Values over natural numbers -/

section Values
variable {p l h xl xh yl yh k : ℕ}

theorem product_nat (hxl : xl < 2^64) (hxh : xh < 2^64) (hyl : yl < 2^64) (hyh : yh < 2^64)
    (hk : k < 8) :
    (product (u xl) (u xh) (u yl) (u yh) k).toNat =
      Fixed.word ((xl + 2^64 * xh) * (yl + 2^64 * yh)) k := by
  rw [product,Product.Mul.halves _ _ _ _ k hk,word_nat,toNat_ofNat_lt hxl,toNat_ofNat_lt hxh,
    toNat_ofNat_lt hyl,toNat_ofNat_lt hyh]

/-- The last shift of the product leaves word seven without a conversion. -/
theorem productTop_nat (hxl : xl < 2^64) (hxh : xh < 2^64) (hyl : yl < 2^64)
    (hyh : yh < 2^64) :
    (productTop (u xl) (u xh) (u yl) (u yh)).toNat =
      Fixed.word ((xl + 2^64 * xh) * (yl + 2^64 * yh)) 7 := by
  rw [productTop,Product.Mul.top_eq (and_lt _) (shr_lt _) (and_lt _) (shr_lt _) (and_lt _)
    (shr_lt _) (and_lt _) (shr_lt _),val_halves,val_halves,word_nat,toNat_ofNat_lt hxl,
    toNat_ofNat_lt hxh,toNat_ofNat_lt hyl,toNat_ofNat_lt hyh]

theorem square_nat (hl : l < 2^64) (hh : h < 2^64) (hk : k < 8) :
    (square (u l) (u h) k).toNat = Fixed.word ((l + 2^64 * h) * (l + 2^64 * h)) k := by
  rw [square,Product.Square.halves _ _ k hk,word_nat,toNat_ofNat_lt hl,toNat_ofNat_lt hh]

/-- The low half of the wide register is word three of the square. -/
theorem squareWide_nat (hl : l < 2^64) (hh : h < 2^64) :
    (squareWide (u l) (u h)).toNat % 2^32 =
      Fixed.word ((l + 2^64 * h) * (l + 2^64 * h)) 3 := by
  rw [← square_nat hl hh (k := 3) (by decide),← low32_toNat]
  rfl

theorem pointer_nat (hp : p < 2^64) (hk : k < 2^64) :
    (u p + UInt64.ofNat k).toNat = (p + k) % 2^64 := by
  rw [UInt64.toNat_add,toNat_ofNat_lt hp,toNat_ofNat_lt hk]

theorem top_nat (hh : h < 2^64) : (shrw 64 (u h) 32).toNat = h / 2^32 := by
  rw [shr32_nat,toNat_ofNat_lt hh]

end Values

/-! ## Sites -/

/-- A compiled copy starts at `pc`. Register `base` addresses the local
frame, and every other register of the block lies at a fixed distance
above it. -/
structure Site where
  pc : ℕ
  base : ℕ

namespace Site

/-- The registers of the low and high half of the numerator, and of the
upper half of its high register. -/
def numLow (c : Site) : ℕ := c.base+1
def numHigh (c : Site) : ℕ := c.base+2
def numTop (c : Site) : ℕ := c.base+5

/-- The same three registers of the factor whose limbs index the rows. -/
def leftLow (c : Site) : ℕ := c.base+8
def leftHigh (c : Site) : ℕ := c.base+9
def leftTop (c : Site) : ℕ := c.base+10

/-- The same three registers of the factor whose limbs index the columns. -/
def rightLow (c : Site) : ℕ := c.base+12
def rightHigh (c : Site) : ℕ := c.base+13
def rightTop (c : Site) : ℕ := c.base+14

/-- The register that holds word `i` of the product at the exit. -/
def den (c : Site) (i : ℕ) : ℕ := c.base + [18,35,55,74,80,86,91,92].getD i 0

/-- The register that holds word `i` of the square at the exit. -/
def num (c : Site) (i : ℕ) : ℕ := c.base + [100,115,133,150,155,160,165,167].getD i 0

/-- The 64-bit register whose low half is word three of the square. -/
def wide (c : Site) : ℕ := c.base+149

/-- The five pointers into the local frame and their distances. -/
def ptr (c : Site) (j : ℕ) : ℕ := c.base+93+j
def frame (j : ℕ) : ℕ := [0,32,64,96,120].getD j 0

/-- The first instruction after the block, which stores the numerator. -/
def stop (c : Site) : ℕ := c.pc+153

/-- The registers that the block leaves unchanged. They include its ten
inputs and every register below the base. -/
def Kept (c : Site) (r : ℕ) : Prop := r < c.base+15 ∨ c.base+167 < r

/-- The normalisation of the denominator that follows the block. -/
def normalize (c : Site) : Quotient.Normalize.Site := ⟨c.pc+170,c.base+93,by omega⟩

/-- The remainder shift that follows the block. -/
def shift (c : Site) : Quotient.Shift.Site := ⟨c.pc+330,c.base+93⟩

variable (c : Site) {i j : ℕ}

/-- The product words are the inputs of the normalisation. -/
theorem den_eq (hi : i < 8) : c.den i = c.normalize.word i := by
  unfold den normalize Quotient.Normalize.Site.word Quotient.Normalize.Site.base
    Quotient.Normalize.Site.offset
  interval_cases i <;> simp

/-- Seven square words are the remainder words of the shift. The entry of
the quotient loop narrows `wide` into the register of word three. -/
theorem num_eq (hi : i < 8) (ne : i ≠ 3) : c.num i = c.shift.word i := by
  unfold num shift Quotient.Shift.Site.word Quotient.Shift.Site.offset
  interval_cases i <;> simp at ne ⊢

theorem wide_eq : c.wide = Quotient.Init.wide c.shift := rfl

/-- Pointer zero addresses the numerator, pointer two the quotient. -/
theorem ptr_shift : c.ptr 0 = c.shift.ptr := rfl

theorem ptr_quot : c.ptr 2 = Quotient.Init.quot c.shift := rfl

theorem Kept.below {r : ℕ} (h : r < c.base+15) : c.Kept r := .inl h

theorem Kept.above {r : ℕ} (h : c.base+167 < r) : c.Kept r := .inr h

end Site

/-- The 153 instructions of a site, with every operand and width. -/
def Code (c : Site) (C : List PInstr) : Prop := Straight.At c.base program C c.pc 153

/-- The registers at the first instruction. The three upper halves were
split off before the block. -/
structure Entry (c : Site) (s : Thread) (p l h xl xh yl yh : ℕ) : Prop where
  ptr : s.regs c.base = some p
  numLow : s.regs c.numLow = some l
  numHigh : s.regs c.numHigh = some h
  numTop : s.regs c.numTop = some (h / 2^32)
  leftLow : s.regs c.leftLow = some xl
  leftHigh : s.regs c.leftHigh = some xh
  leftTop : s.regs c.leftTop = some (xh / 2^32)
  rightLow : s.regs c.rightLow = some yl
  rightHigh : s.regs c.rightHigh = some yh
  rightTop : s.regs c.rightTop = some (yh / 2^32)
  hp : p < 2^64
  hl : l < 2^64
  hh : h < 2^64
  hxl : xl < 2^64
  hxh : xh < 2^64
  hyl : yl < 2^64
  hyh : yh < 2^64

/-- The registers at the first store of the numerator. `n` is the square
and `d` the product. -/
structure Exit (c : Site) (s z : Thread) (p n d : ℕ) : Prop where
  safe : z.fault = false
  line : z.pc = c.stop
  den : ∀ i < 8, z.regs (c.den i) = some (Fixed.word d i)
  num : ∀ i < 8, z.regs (c.num i) = some (Fixed.word n i)
  wide : ∃ w, z.regs c.wide = some w ∧ w % 2^32 = Fixed.word n 3
  ptrs : ∀ j < 5, z.regs (c.ptr j) = some ((p + Site.frame j) % 2^64)
  kept : ∀ r, c.Kept r → z.regs r = s.regs r

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem} {s : Thread}
  {c : Site} {C : List PInstr} {p l h xl xh yl yh : ℕ}

/-- Functional correctness of the block at every site that carries a code
certificate. It writes no memory. At its exit the registers hold the eight
words of the product of the two factors and of the square of the
numerator, and the five pointers into the local frame. -/
theorem run (code : Code c C) (hc : (P.env t).code = C) (safe : s.fault = false)
    (line : s.pc = c.pc) (e : Entry c s p l h xl xh yl yh) :
    ∃ z, Lane P t R M N s z blank ∧
      Exit c s z p ((l + 2^64 * h) * (l + 2^64 * h)) ((xl + 2^64 * xh) * (yl + 2^64 * yh)) := by
  obtain ⟨f,ok,holds⟩ := checked (u p) (u l) (u h) (u xl) (u xh) (u yl) (u yh)
  have tr : Tracks UInt64.toNat c.base s
      (inputs (u p) (u l) (u h) (u xl) (u xh) (u yl) (u yh)) := by
    apply Reads.tracks
    intro r v hv
    simp only [inputs,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at hv
    rcases hv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact e.ptr.trans (congrArg some (toNat_ofNat_lt e.hp).symm)
    · exact e.numLow.trans (congrArg some (toNat_ofNat_lt e.hl).symm)
    · exact e.numHigh.trans (congrArg some (toNat_ofNat_lt e.hh).symm)
    · exact e.numTop.trans (congrArg some (top_nat e.hh).symm)
    · exact e.leftLow.trans (congrArg some (toNat_ofNat_lt e.hxl).symm)
    · exact e.leftHigh.trans (congrArg some (toNat_ofNat_lt e.hxh).symm)
    · exact e.leftTop.trans (congrArg some (top_nat e.hxh).symm)
    · exact e.rightLow.trans (congrArg some (toNat_ofNat_lt e.hyl).symm)
    · exact e.rightHigh.trans (congrArg some (toNat_ofNat_lt e.hyh).symm)
    · exact e.rightTop.trans (congrArg some (top_nat e.hyh).symm)
  have site : Straight.At c.base program (P.env t).code s.pc 153 := by
    rw [hc,line]
    exact code
  obtain ⟨z,path,hz,pc,tz,frame⟩ :=
    Straight.scan_sound (R := R) (M := M) (N := N) eval_sound tr safe site ok
  have rd := holds.reads tz
  have get : ∀ {r : Reg} {v : UInt64} {n : ℕ},
      (r,v) ∈ outputs (u p) (u l) (u h) (u xl) (u xh) (u yl) (u yh) → v.toNat = n →
        z.regs (c.base+r) = some n :=
    fun hm hn => (rd _ _ hm).trans (congrArg some hn)
  refine ⟨z,path,hz,pc.trans (by rw [line]; rfl),fun i hi => ?_,fun i hi => ?_,?_,fun j hj => ?_,
    fun r hr => frame r fun i hi => ?_⟩
  · have w : ∀ k < 8, (product (u xl) (u xh) (u yl) (u yh) k).toNat =
        Fixed.word ((xl + 2^64 * xh) * (yl + 2^64 * yh)) k :=
      fun k hk => product_nat e.hxl e.hxh e.hyl e.hyh hk
    interval_cases i
    · exact get (by simp [outputs]) (w 0 (by decide))
    · exact get (by simp [outputs]) (w 1 (by decide))
    · exact get (by simp [outputs]) (w 2 (by decide))
    · exact get (by simp [outputs]) (w 3 (by decide))
    · exact get (by simp [outputs]) (w 4 (by decide))
    · exact get (by simp [outputs]) (w 5 (by decide))
    · exact get (by simp [outputs]) (w 6 (by decide))
    · exact get (by simp [outputs]) (productTop_nat e.hxl e.hxh e.hyl e.hyh)
  · have w : ∀ k < 8, (square (u l) (u h) k).toNat =
        Fixed.word ((l + 2^64 * h) * (l + 2^64 * h)) k :=
      fun k hk => square_nat e.hl e.hh hk
    interval_cases i
    · exact get (by simp [outputs]) (w 0 (by decide))
    · exact get (by simp [outputs]) (w 1 (by decide))
    · exact get (by simp [outputs]) (w 2 (by decide))
    · exact get (by simp [outputs]) (w 3 (by decide))
    · exact get (by simp [outputs]) (w 4 (by decide))
    · exact get (by simp [outputs]) (w 5 (by decide))
    · exact get (by simp [outputs]) (w 6 (by decide))
    · exact get (by simp [outputs]) (w 7 (by decide))
  · exact ⟨_,get (r := 149) (by simp [outputs]) rfl,squareWide_nat e.hl e.hh⟩
  · interval_cases j
    · exact get (r := 93) (v := u p + UInt64.ofNat 0) (by simp [outputs])
        (pointer_nat e.hp (by decide))
    · exact get (r := 94) (v := u p + UInt64.ofNat 32) (by simp [outputs])
        (pointer_nat e.hp (by decide))
    · exact get (r := 95) (v := u p + UInt64.ofNat 64) (by simp [outputs])
        (pointer_nat e.hp (by decide))
    · exact get (r := 96) (v := u p + UInt64.ofNat 96) (by simp [outputs])
        (pointer_nat e.hp (by decide))
    · exact get (r := 97) (v := u p + UInt64.ofNat 120) (by simp [outputs])
        (pointer_nat e.hp (by decide))
  · have := permit_range hi
    unfold Site.Kept at hr
    intro eq
    rw [eq] at hr
    omega

/-- The top word of the product also survives a narrowing to 32 bits. -/
theorem Exit.top {z : Thread} {n d : ℕ} (x : Exit c s z p n d) :
    ∃ w, z.regs (c.den 7) = some w ∧ w % 2^32 = Fixed.word d 7 :=
  ⟨_,x.den 7 (by decide),Nat.mod_eq_of_lt (Fixed.word_lt d 7)⟩

/-- The pointers do not wrap when the frame fits below `2^64`. -/
theorem Exit.ptr {z : Thread} {n d j : ℕ} (x : Exit c s z p n d) (room : p+120 < 2^64)
    (hj : j < 5) : z.regs (c.ptr j) = some (p + Site.frame j) := by
  have b : Site.frame j ≤ 120 := by
    unfold Site.frame
    interval_cases j <;> simp
  rw [x.ptrs j hj,Nat.mod_eq_of_lt (by omega)]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Scalar.Arithmetic

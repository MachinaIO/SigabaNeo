import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetEntryGuard

/-!
# The three first loads of `gadget_kernel`

An entered lane of coefficient `i` loads the target word `i` at instruction
22. A word from the modulus on leaves at instruction 26 for the status block
at instruction 5019. Otherwise the lane loads the status word of the
proposal at instruction 27 and leaves at instruction 29 for the same block
unless the word is zero. A lane that stays loads word `i` of the `ap` row at
instruction 32 and reaches instruction 37 with the difference of the target
and that word modulo the modulus in register 36.

Every load is a premise on the supplied memory, so the steps apply to any
read set and any contents.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Entry
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {p : Params} {R : WriteSet} {N : Mem} {x st a : ℕ}

/-- The modulus of the first residue. -/
def modulus := 2013265921

/-- Index of the status word of the proposal in 32-bit words. -/
def statusIndex := 470016

/-- Index of the first word of the `ap` row of the proposal in 32-bit words. -/
def apIndex := 342016

/-- The word that instruction 36 leaves: `x-a`, after adding the modulus
when `x < a`, on 32 bits. -/
def gap (x a : ℕ) := ((if x < a then x+modulus else x)+2^32-a) % 2^32

theorem gap_eq (hx : x < modulus) (ha : a < modulus) :
    gap x a = if x < a then x+modulus-a else x-a := by
  unfold gap modulus at *
  split <;> omega

theorem gap_lt (hx : x < modulus) (ha : a < modulus) : gap x a < modulus := by
  rw [gap_eq hx ha]
  unfold modulus at *
  split <;> omega

/-- The word is the residue of `x-a`. -/
theorem gap_add (hx : x < modulus) (ha : a < modulus) : (gap x a+a) % modulus = x := by
  rw [gap_eq hx ha]
  unfold modulus at *
  split <;> omega

/-- Registers after the target word `x` is loaded and compared. Register 25
tells whether the word is out of range and register 27 holds the pending
verdict. -/
def probed (t : Id p) (x : ℕ) : SymRegs :=
  (27,1)::(26,addPtr p.draw.addr (4*statusIndex))::(25,if x < modulus then 0 else 1)::
    (24,u x)::entered t

/-- Registers after the status word `st` is loaded and compared. -/
def checked (t : Id p) (x st : ℕ) : SymRegs :=
  (29,if st = 0 then 0 else 1)::(28,u st)::probed t x

/-- Registers of a lane that reaches instruction 37 with the target word `x`
and the word `a` of the `ap` row. -/
def accepted (t : Id p) (x a : ℕ) : SymRegs :=
  (36,u (gap x a))::(32,u a)::(28,0)::(27,1)::(25,0)::(24,u x)::entered t

theorem rangeWord (hx : x < 2^32) :
    (if (UInt64.ofNat 2013265920).toNat % 2^32 < (u x).toNat % 2^32 then (1 : UInt64) else 0) =
      if x < modulus then 0 else 1 := by
  rw [toNat_ofNat_lt (show x < 2^64 by omega),Nat.mod_eq_of_lt hx]
  change (if 2013265920 < x then (1 : UInt64) else 0) = _
  unfold modulus
  by_cases h : x < 2013265921
  · rw [ite_eq_left h,ite_eq_right (by omega)]
  · rw [ite_eq_right h,ite_eq_left (by omega)]

theorem statusWord (hs : st < 2^32) :
    (if (u st).toNat % 2^32 = (UInt64.ofNat 0).toNat % 2^32 then (0 : UInt64) else 1) =
      if st = 0 then 0 else 1 := by
  rw [toNat_ofNat_lt (show st < 2^64 by omega),Nat.mod_eq_of_lt hs]
  rfl

theorem apAddress (h : Bounded p) (t : Id p) :
    off (u p.draw.addr + shl64 (u (coeff t)) (UInt64.ofNat 2)) 1368064 =
      addPtr p.draw.addr (4*(apIndex+coeff t)) := by
  have hc := coeff_small h t
  have scaled : shl64 (u (coeff t)) (UInt64.ofNat 2) = u (4*coeff t) := by
    rw [shl64]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat',UInt64.toNat_ofNat']
    change (coeff t % 2^64) <<< 2 % 2^64 % 2^64 = 4*coeff t % 2^64
    rw [Nat.shiftLeft_eq]
    omega
  rw [off_eq,scaled,addPtr,UInt64.add_assoc,← UInt64.ofNat_add]
  congr 2
  unfold apIndex
  omega

theorem gapWord (hx : x < modulus) (ha : a < 2^32) :
    low32 ((if (if (u x).toNat % 2^32 < (u a).toNat % 2^32 then (1 : UInt64) else 0) = 0
      then u x else low32 (u x + UInt64.ofNat 2013265921)) - u a) = u (gap x a) := by
  have hx' : x < 2013265921 := hx
  rw [toNat_ofNat_lt (show x < 2^64 by omega),toNat_ofNat_lt (show a < 2^64 by omega),
    Nat.mod_eq_of_lt (show x < 2^32 by omega),Nat.mod_eq_of_lt ha,low32,gap]
  congr 1
  by_cases c : x < a
  · rw [ite_eq_left c,ite_eq_left c,ite_eq_right (by decide),← UInt64.ofNat_add,
      low32_ofNat (by omega),UInt64.toNat_sub,toNat_ofNat_lt (show x+2013265921 < 2^64 by omega),
      toNat_ofNat_lt (show a < 2^64 by omega)]
    unfold modulus
    omega
  · rw [ite_eq_right c,ite_eq_right c,ite_eq_left rfl,UInt64.toNat_sub,
      toNat_ofNat_lt (show x < 2^64 by omega),toNat_ofNat_lt (show a < 2^64 by omega)]
    omega

/-- Instructions 22 to 25: the target word and its range test. -/
theorem probe {t : Id p} {s : Thread} (hx : x < 2^32) (hs : Abs s 22 (entered t))
    (ld : Load ((machine p).env t) R (machine p).init (.sp .global) 4
      (addPtr p.target.addr (4*coeff t)).toNat x) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧ Abs z 26 (probed t x) := by
  have ld' : Load ((machine p).env t) R (machine p).init (.sp .global) 4
      (addPtr p.target.addr (4*coeff t)).toNat (u x).toNat := by
    rw [toNat_ofNat_lt (by omega)]
    exact ld
  exact straight (R := R) (M := (machine p).init) (N := N) hs (code t) (window t) 4 [u x]
    (probed t x) rfl
    ⟨ld',rfl,rfl,congrArg some (rangeWord hx),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      rfl,rfl,rfl,rfl,trivial⟩

/-- Instruction 26 on a target word from the modulus on. -/
theorem reject {t : Id p} {s : Thread} (hq : ¬x < modulus) (hs : Abs s 26 (probed t x)) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧ Abs z 5019 (probed t x) :=
  taken (P := machine p) (t := t) (R := R) (M := (machine p).init) (N := N)
    (v := if x < modulus then 0 else 1) hs (code t) (dest := 5019) (p := 25) rfl rfl
    (by rw [ite_eq_right hq]; decide)

/-- Instructions 26 to 28: the status word of the proposal and its test. -/
theorem status {t : Id p} {s : Thread} (hq : x < modulus) (hst : st < 2^32)
    (hs : Abs s 26 (probed t x))
    (ld : Load ((machine p).env t) R (machine p).init (.sp .global) 4
      (addPtr p.draw.addr (4*statusIndex)).toNat st) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧ Abs z 29 (checked t x st) := by
  have ld' : Load ((machine p).env t) R (machine p).init (.sp .global) 4
      (addPtr p.draw.addr (4*statusIndex)).toNat (u st).toNat := by
    rw [toNat_ofNat_lt (by omega)]
    exact ld
  exact straight (R := R) (M := (machine p).init) (N := N) hs (code t) (window t) 3 [u st]
    (checked t x st) rfl
    ⟨congrArg some (ite_eq_left hq),ld',congrArg some (statusWord hst),rfl,rfl,rfl,rfl,rfl,rfl,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

/-- Instruction 29 on a proposal whose status is not zero. -/
theorem refuse {t : Id p} {s : Thread} (hst : st ≠ 0) (hs : Abs s 29 (checked t x st)) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧ Abs z 5019 (checked t x st) :=
  taken (P := machine p) (t := t) (R := R) (M := (machine p).init) (N := N)
    (v := if st = 0 then 0 else 1) hs (code t) (dest := 5019) (p := 29) rfl rfl
    (by rw [ite_eq_right hst]; decide)

/-- Instructions 29 to 36: the word of the `ap` row and the reduced
difference. -/
theorem reduce (h : Bounded p) {t : Id p} {s : Thread} (hq : x < modulus) (ha : a < 2^32)
    (hs : Abs s 29 (checked t x 0))
    (ld : Load ((machine p).env t) R (machine p).init (.sp .global) 4
      (addPtr p.draw.addr (4*(apIndex+coeff t))).toNat a) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧ Abs z 37 (accepted t x a) := by
  have ld' : Load ((machine p).env t) R (machine p).init (.sp .global) 4
      (off (u p.draw.addr + shl64 (u (coeff t)) (UInt64.ofNat 2)) 1368064).toNat
      (u a).toNat := by
    rw [apAddress h t,toNat_ofNat_lt (by omega)]
    exact ld
  exact straight (R := R) (M := (machine p).init) (N := N) hs (code t) (window t) 8 [u a]
    (accepted t x a) rfl
    ⟨rfl,ld',congrArg some (gapWord hq ha),rfl,rfl,rfl,congrArg some (ite_eq_left hq),rfl,rfl,rfl,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Entry

import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Immediate
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetEntryGuard

/-!
# The three first loads of `gadget_kernel`

The lane reads its target, the proposal status and the cached product
in that order. The last two offsets depend on the width. The subtraction
of the two residues is deferred until the loop initialization.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Entry
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {p : Params} {R : WriteSet} {N : Mem} {x st a : ℕ}

/-- The modulus of the first residue. -/
def modulus := 2013265921

/-- The word that instruction 159 leaves: `x-a`, after adding the modulus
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

def probed (t : Id p) (x : ℕ) : SymRegs :=
  (26,1)::(25,addPtr p.draw.addr (4*WorkLayout.drawStatus p.width))::
    (24,if x < modulus then 0 else 1)::(23,u x)::entered t

def checked (t : Id p) (x st : ℕ) : SymRegs :=
  (28,if st = 0 then 0 else 1)::(27,u st)::probed t x

def accepted (t : Id p) (x a : ℕ) : SymRegs :=
  (115,u a)::(26,1)::(24,if x < modulus then 0 else 1)::(23,u x)::entered t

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
    off (u p.draw.addr + shl64 (u (coeff t)) (UInt64.ofNat 2)) (4*WorkLayout.ap p.width) =
      addPtr p.draw.addr (4*(WorkLayout.ap p.width+coeff t)) := by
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

/-- Instructions 21 to 24: the target word and its range test. -/
theorem probe (bound : Bounded p) {t : Id p} {s : Thread} (hx : x < 2^32) (hs : Abs s 21 (entered t))
    (ld : Load ((machine p).env t) R (machine p).init (.sp .global) 4
      (addPtr p.target.addr (4*coeff t)).toNat x) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧ Abs z 25 (probed t x) := by
  have ld' : Load ((machine p).env t) R (machine p).init (.sp .global) 4
      (addPtr p.target.addr (4*coeff t)).toNat (u x).toNat := by
    rw [toNat_ofNat_lt (by omega)]
    exact ld
  have size : 4*WorkLayout.drawStatus p.width < 2^64 := by
    have := bound.width.2
    unfold WorkLayout.drawStatus WorkLayout.imageIndex
    omega
  refine straight (R := R) (M := (machine p).init) (N := N) hs (code t) (window t) 4 [u x]
    (probed t x) rfl ⟨ld',?_⟩
  refine Immediate.alu (v := if x < modulus then 0 else 1) (congrArg some (rangeWord hx)) ?_
  refine Immediate.add (x := u p.draw.addr) size rfl ?_
  exact (by live)

/-- Instruction 25 on a target word from the modulus on. -/
theorem reject {t : Id p} {s : Thread} (hq : ¬x < modulus) (hs : Abs s 25 (probed t x)) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧ Abs z 30 (probed t x) :=
  taken (P := machine p) (t := t) (R := R) (M := (machine p).init) (N := N)
    (v := if x < modulus then 0 else 1) hs (code t) (dest := 30) (p := 24) rfl rfl
    (by rw [ite_eq_right hq]; decide)

/-- Instructions 25 to 27: the status word of the proposal and its test. -/
theorem status {t : Id p} {s : Thread} (hq : x < modulus) (hst : st < 2^32)
    (hs : Abs s 25 (probed t x))
    (ld : Load ((machine p).env t) R (machine p).init (.sp .global) 4
      (addPtr p.draw.addr (4*WorkLayout.drawStatus p.width)).toNat st) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧ Abs z 28 (checked t x st) := by
  have ld' : Load ((machine p).env t) R (machine p).init (.sp .global) 4
      (addPtr p.draw.addr (4*WorkLayout.drawStatus p.width)).toNat (u st).toNat := by
    rw [toNat_ofNat_lt (by omega)]
    exact ld
  exact straight (R := R) (M := (machine p).init) (N := N) hs (code t) (window t) 3 [u st]
    (checked t x st) rfl
    ⟨congrArg some (ite_eq_left hq),ld',congrArg some (statusWord hst),by live⟩

/-- Instruction 28 on a proposal whose status is not zero. -/
theorem refuse {t : Id p} {s : Thread} (hst : st ≠ 0) (hs : Abs s 28 (checked t x st)) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧ Abs z 30 (checked t x st) :=
  taken (P := machine p) (t := t) (R := R) (M := (machine p).init) (N := N)
    (v := if st = 0 then 0 else 1) hs (code t) (dest := 30) (p := 28) rfl rfl
    (by rw [ite_eq_right hst]; decide)

/-- Reach the cached product only after the two guards succeed. -/
theorem fetch (h : Bounded p) {t : Id p} {s : Thread} (ha : a < 2^32)
    (hs : Abs s 28 (checked t x 0))
    (ld : Load ((machine p).env t) R (machine p).init (.sp .global) 4
      (addPtr p.draw.addr (4*(WorkLayout.ap p.width+coeff t))).toNat a) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧ Abs z 136 (accepted t x a) := by
  have ld' : Load ((machine p).env t) R (machine p).init (.sp .global) 4
      (off (u p.draw.addr + shl64 (u (coeff t)) (UInt64.ofNat 2)) (4*WorkLayout.ap p.width)).toNat
      (u a).toNat := by
    rw [apAddress h t,toNat_ofNat_lt (by omega)]
    exact ld
  obtain ⟨b,l,hb⟩ := fall (R := R) (M := (machine p).init) (N := N) hs (code t)
    (dest := 30) (p := 28) rfl rfl
  obtain ⟨c,m,hc⟩ := branch (R := R) (M := (machine p).init) (N := N) hb (code t)
    (dest := 133) (g := none) rfl rfl
  obtain ⟨z,n,hz⟩ := straight (R := R) (M := (machine p).init) (N := N) hc (code t)
    (window t) 3 [u a] (accepted t x a) rfl ⟨ld',by live⟩
  exact ⟨z,l.before (m.before n),hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Entry

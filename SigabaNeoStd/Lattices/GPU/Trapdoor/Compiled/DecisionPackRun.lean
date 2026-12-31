import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionInput
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionPackWords

/-!
# Instructions 212 to 291 of decision_first_kernel

Thread zero leaves the block sum shifted left by 208 bits in eleven word
registers. Every other thread clears them and jumps to the exit.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {pc : ℕ} {ρ σ : SymRegs} {a b c d x h sg top : UInt64} {i : ℕ} {v : ℤ}

/-- Registers after the leader test and the eleven cleared words. -/
def cleared (i : ℕ) (v : ℤ) (a b c d : UInt64) : SymRegs :=
  (223,ne i)::(224,0)::(225,0)::(226,0)::(227,0)::(228,0)::(229,0)::(230,0)::(231,0)::
    (232,0)::(233,0)::(234,0)::regs ports ports.result i v (keep a b c d)

theorem clear (i : ℕ) (v : ℤ) (a b c d : UInt64) :
    Pure decision_first_kernel.body 212 12 (regs ports ports.result i v (keep a b c d))
      (cleared i v a b c d) :=
  ⟨rfl,fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,trivial⟩⟩

/-- A lane has reached `pc` without a store, holding the registers `ρ`. -/
def Reach (P : Machine T) (t : T) (R : WriteSet) (M N : Mem) (s : Thread) (pc : ℕ)
    (ρ : SymRegs) := ∃ z, Lane P t R M N s z blank ∧ Abs z pc ρ

theorem Reach.next {pc' : ℕ} (r : Reach P t R M N s pc ρ)
    (f : ∀ y, Abs y pc ρ → ∃ z, Lane P t R M N y z blank ∧ Abs z pc' σ) :
    Reach P t R M N s pc' σ := by
  obtain ⟨y,l,hy⟩ := r
  obtain ⟨z,k,hz⟩ := f y hy
  exact ⟨z,l.before k,hz⟩

theorem Reach.run {n : ℕ} (r : Reach P t R M N s pc ρ)
    (hc : (P.env t).code = decision_first_kernel.body) (hw : (P.env t).window = 0)
    (p : Pure decision_first_kernel.body pc n ρ σ) : Reach P t R M N s (pc+n) σ :=
  r.next fun _ hy => p.run hc hw hy

/-- Magnitude words, the sign mask and the leader flag before the fold. -/
def folded (x h sg top a b c d : UInt64) : SymRegs :=
  (245,x)::(244,h)::(235,sg)::(147,top)::(223,0)::(12,u 0)::keep a b c d

def low (x h sg top a b c d : UInt64) : SymRegs :=
  (260,shl64 x 16)::(259,shrw 64 (carry sg top 5) 32)::(229,low32 (carry sg top 5))::
    (230,low32 (carry sg top 4))::(231,low32 (carry sg top 3))::(232,low32 (carry sg top 2))::
    (233,low32 (carry sg top 1))::(234,low32 (carry sg top 0))::folded x h sg top a b c d

theorem lowWords : Pure decision_first_kernel.body 239 21 (folded x h sg top a b c d)
    (low x h sg top a b c d) :=
  ⟨rfl,fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    trivial⟩⟩

def mid6 (x h sg top a b c d : UInt64) : SymRegs :=
  (265,shrw 64 x 16)::(264,shrw 64 (sum6 x sg top) 32)::(228,low32 (sum6 x sg top))::
    low x h sg top a b c d

theorem word6 : Pure decision_first_kernel.body 261 5
    ((261,shl64 x 16 ^^^ sg)::low x h sg top a b c d) (mid6 x h sg top a b c d) :=
  ⟨rfl,fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,trivial⟩⟩

def mid7 (x h sg top a b c d : UInt64) : SymRegs :=
  (273,shrw 64 x 48 ||| shl64 h 16)::(270,shrw 64 h 48)::(269,shrw 64 (sum7 x sg top) 32)::
    (227,low32 (sum7 x sg top))::mid6 x h sg top a b c d

theorem word7 : Pure decision_first_kernel.body 267 8
    ((266,shrw 64 x 16 ^^^ sg)::mid6 x h sg top a b c d) (mid7 x h sg top a b c d) :=
  ⟨rfl,fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

def mid8 (x h sg top a b c d : UInt64) : SymRegs :=
  (278,shrw 64 h 16)::(277,shrw 64 (sum8 x h sg top) 32)::(226,low32 (sum8 x h sg top))::
    mid7 x h sg top a b c d

theorem word8 : Pure decision_first_kernel.body 276 5
    ((274,(shrw 64 x 48 ||| shl64 h 16) ^^^ sg)::mid7 x h sg top a b c d)
    (mid8 x h sg top a b c d) :=
  ⟨rfl,fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

def high (x h sg top a b c d : UInt64) : SymRegs :=
  (224,last x h sg top)::(225,low32 (sum9 x h sg top))::mid8 x h sg top a b c d

theorem highWords : Pure decision_first_kernel.body 282 9
    ((279,shrw 64 h 16 ^^^ sg)::mid8 x h sg top a b c d) (high x h sg top a b c d) :=
  ⟨rfl,fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

/-- The leader's registers on arrival at instruction 292. Register `234-k`
holds word `k` of `v*2^208`. -/
def packed (v : ℤ) (a b c d : UInt64) : SymRegs :=
  (224,limb v 10)::(225,limb v 9)::(226,limb v 8)::(227,limb v 7)::(228,limb v 6)::
    (229,limb v 5)::(230,limb v 4)::(231,limb v 3)::(232,limb v 2)::(233,limb v 1)::
    (234,limb v 0)::(12,u 0)::keep a b c d

theorem packed_live (h₀ : 0 ≤ v) (h₁ : v < 2^127) :
    Live (high (u (lo v)) (u (hi v)) 0 (u (hi v)) a b c d) (packed v a b c d) :=
  ⟨congrArg some (limb10 h₀ h₁),congrArg some (limb9 h₀ h₁),congrArg some (limb8 h₀ h₁),
    congrArg some (limb7 h₀ h₁),congrArg some (limb6 h₀ h₁),
    congrArg some (low_limb h₀ h₁ (by decide)),congrArg some (low_limb h₀ h₁ (by decide)),
    congrArg some (low_limb h₀ h₁ (by decide)),congrArg some (low_limb h₀ h₁ (by decide)),
    congrArg some (low_limb h₀ h₁ (by decide)),congrArg some (low_limb h₀ h₁ (by decide)),
    rfl,rfl,rfl,rfl,rfl,trivial⟩

/-- Thread zero runs instructions 212 to 291 and falls through to 292. -/
theorem packLeader (hc : (P.env t).code = decision_first_kernel.body)
    (hw : (P.env t).window = 0) (h₀ : 0 ≤ v) (h₁ : v < 2^127)
    (hs : Abs s 212 (regs ports ports.result 0 v (keep a b c d))) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 292 (packed v a b c d) := by
  have top := high_lt h₀ h₁
  have r : Reach P t R M N s 212 _ := ⟨s,Lane.nil s,hs⟩
  have r := r.run hc hw (clear 0 v a b c d)
  have r := r.next fun _ hy => Block.fall hy hc (dest := 291) rfl rfl
  have r := r.next fun _ hy => op hy hc hw (dst := 235) rfl rfl rfl rfl 0 (signBit top)
  have r := r.next fun _ hy => op hy hc hw (dst := 237) rfl rfl rfl rfl _ (widen _)
  have r := r.next fun _ hy => op hy hc hw (dst := 238) rfl rfl rfl rfl _ (widen _)
  have r := r.next fun _ hy => op hy hc hw (dst := 239) rfl rfl rfl rfl _ (addZero _)
  have r := r.next fun _ hy => carryStep hy hc (src := 239) (dst := 40) rfl rfl
  have r := r.next fun _ hy => op hy hc hw (dst := 236) rfl rfl rfl rfl _ (narrow _)
  have r := r.next fun _ hy => op hy hc hw (dst := 241) rfl rfl rfl rfl _ (widen _)
  have r := r.next fun _ hy => op hy hc hw (dst := 242) rfl rfl rfl rfl _ (widen _)
  have r := r.next fun _ hy => op hy hc hw (dst := 242) rfl rfl rfl rfl _ (addZero _)
  have r := r.next fun _ hy => op hy hc hw (dst := 243) rfl rfl rfl rfl _ (addZero _)
  have r := r.next fun _ hy => carryStep hy hc (src := 243) (dst := 40) rfl rfl
  have r := r.next fun _ hy => op hy hc hw (dst := 240) rfl rfl rfl rfl _ (narrow _)
  have r := r.next fun _ hy => op hy hc hw (dst := 244) rfl rfl rfl rfl _ (xorZero _)
  have r := r.next fun _ hy => op hy hc hw (dst := 245) rfl rfl rfl rfl _ (xorZero _)
  have r : Reach P t R M N s 239 (folded (u (lo v)) (u (hi v)) 0 (u (hi v)) a b c d) :=
    r.next fun y hy => ⟨y,Lane.nil y,hy.sub (Live.sub
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)⟩
  have r := r.run hc hw lowWords
  have r := r.next fun _ hy => op hy hc hw (dst := 261) rfl rfl rfl rfl _ (xor64 _ _)
  have r := r.run hc hw word6
  have r := r.next fun _ hy => op hy hc hw (dst := 266) rfl rfl rfl rfl _ (xor64 _ _)
  have r := r.run hc hw word7
  have r := r.next fun _ hy => op hy hc hw (dst := 274) rfl rfl rfl rfl _ (xor64 _ _)
  have r := r.run hc hw word8
  have r := r.next fun _ hy => op hy hc hw (dst := 279) rfl rfl rfl rfl _ (xor64 _ _)
  have r := r.run hc hw highWords
  have r := r.next fun _ hy => Block.fall hy hc (dest := 700) rfl rfl
  obtain ⟨z,l,hz⟩ := r
  exact ⟨z,l,hz.sub (Live.sub (packed_live h₀ h₁))⟩

/-- Every other thread clears the word registers and jumps to the exit at 700. -/
theorem packOther (hc : (P.env t).code = decision_first_kernel.body)
    (hw : (P.env t).window = 0) (hi : i ≠ 0) (hlt : i < 256)
    (hs : Abs s 212 (regs ports ports.result i v (keep a b c d))) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 700 (cleared i v a b c d) := by
  have flag : ne i ≠ 0 := by
    rw [ne_eq hlt,ite_eq_right hi]
    decide
  have r : Reach P t R M N s 212 _ := ⟨s,Lane.nil s,hs⟩
  have r := r.run hc hw (clear i v a b c d)
  have r := r.next fun _ hy => Block.taken hy hc (dest := 291) rfl rfl flag
  exact r.next fun _ hy => Block.taken hy hc (dest := 700) rfl rfl flag

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst

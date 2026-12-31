import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteFilterModel
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteEntryRound

/-!
# The binary64 filter of gadget_kernel: sites, code and frame

A round of `gadget_kernel` evaluates `Double.PTX.test` twice, once for the lift and once
for a digit. The two copies differ in their lines and registers and in one instruction:
the digit copy clears its outcome register again before the Taylor steps. A `Site` names
the lines and the registers of one copy.

A site reads the outcome register, which holds zero, the bucket, the coin prefix and the
two endpoint words. It writes the outcome register and the 87 registers from `base`. The
seven instructions from `pc` are the guards of `Double.PTX.test`. The 87 instructions
from `main` are the Taylor steps, the squarings, the two comparisons with the prefix and
the predicate of the vote.

The steps of a site are stated for every instruction list that holds its code, for every
memory and for every register list that holds the operands. `Runs` records the registers
that a block leaves and that it writes no register outside the site.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Filter
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Lachesis.Float SigabaNeo.Lattices.GPU.Trapdoor
open SigabaNeo.Lattices.GPU.Trapdoor.Double SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst (Reach)
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst.FP
open White.Entry (held look_skip)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {pc pc' : ℕ} {C : List PInstr} {ρ σ τ A B : SymRegs}

/-- One copy of the binary64 filter. -/
structure Site where
  /-- The first guard, which compares the bucket with 16. -/
  pc : ℕ
  /-- The first instruction of the Taylor steps. -/
  main : ℕ
  /-- Destination of the branch of an upper endpoint below 64. -/
  land : ℕ
  /-- Register of the outcome, which holds zero on entry. -/
  out : ℕ
  /-- Register of the bucket. -/
  bucket : ℕ
  /-- Register of the coin prefix. -/
  coin : ℕ
  /-- Register of the lower endpoint word. -/
  lo : ℕ
  /-- Register of the upper endpoint word. -/
  hi : ℕ
  /-- First of the 87 registers that the site writes besides the outcome. -/
  base : ℕ

namespace Site

/-- The seven guard instructions of a site. -/
def guards (c : Site) : List PInstr :=
  [(none,.alu (.setp .eq 32 true) c.base [.reg c.bucket,.imm 16]),
    (none,.alu (.fsetp ⟨false,true,true,false⟩ f64 false 1) (c.base+1)
      [.reg c.lo,.imm 4634204016564240384]),
    (none,.alu (.or 1) (c.base+2) [.reg c.base,.reg (c.base+1)]),
    (some (c.base+2,true),.bra (c.main+86)),
    (none,.alu (.fsetp ⟨true,false,false,true⟩ f64 false 1) (c.base+3)
      [.reg c.hi,.imm 4634204016564240384]),
    (some (c.base+3,true),.bra c.land),
    (none,.bra (c.main+84))]

/-- The 87 instructions of a site from the first Taylor step to the predicate of the
vote. -/
def steps (c : Site) : List PInstr :=
  [(none,.alu .mov (c.base+4) [.imm 4540784214963712229]),
    (none,.alu (PTX.alu .mul .rp) (c.base+5) [.reg c.hi,.reg (c.base+4)]),
    (none,.alu (PTX.alu .neg .rn) (c.base+6) [.reg (c.base+5)]),
    (none,.alu .mov (c.base+7) [.imm 4607182418800017408]),
    (none,.alu (PTX.alu .fma .rm) (c.base+8) [.reg (c.base+6),.reg (c.base+7),.reg (c.base+7)]),
    (none,.alu .mov (c.base+9) [.imm 4540784214963712219]),
    (none,.alu (PTX.alu .mul .rm) (c.base+10) [.reg c.lo,.reg (c.base+9)]),
    (none,.alu (PTX.alu .neg .rn) (c.base+11) [.reg (c.base+10)]),
    (none,.alu .mov (c.base+12) [.imm 0]),
    (none,.alu (PTX.alu .fma .rp) (c.base+13) [.reg (c.base+11),.reg (c.base+12),.reg (c.base+7)]),
    (none,.alu .mov (c.base+14) [.imm 4542199062514117918]),
    (none,.alu (PTX.alu .mul .rp) (c.base+15) [.reg c.hi,.reg (c.base+14)]),
    (none,.alu (PTX.alu .neg .rn) (c.base+16) [.reg (c.base+15)]),
    (none,.alu (PTX.alu .fma .rm) (c.base+17) [.reg (c.base+16),.reg (c.base+13),.reg (c.base+7)]),
    (none,.alu .mov (c.base+18) [.imm 4542199062514117906]),
    (none,.alu (PTX.alu .mul .rm) (c.base+19) [.reg c.lo,.reg (c.base+18)]),
    (none,.alu (PTX.alu .neg .rn) (c.base+20) [.reg (c.base+19)]),
    (none,.alu (PTX.alu .fma .rp) (c.base+21) [.reg (c.base+20),.reg (c.base+8),.reg (c.base+7)]),
    (none,.alu .mov (c.base+22) [.imm 4544344582890812265]),
    (none,.alu (PTX.alu .mul .rp) (c.base+23) [.reg c.hi,.reg (c.base+22)]),
    (none,.alu (PTX.alu .neg .rn) (c.base+24) [.reg (c.base+23)]),
    (none,.alu (PTX.alu .fma .rm) (c.base+25) [.reg (c.base+24),.reg (c.base+21),.reg (c.base+7)]),
    (none,.alu .mov (c.base+26) [.imm 4544344582890812257]),
    (none,.alu (PTX.alu .mul .rm) (c.base+27) [.reg c.lo,.reg (c.base+26)]),
    (none,.alu (PTX.alu .neg .rn) (c.base+28) [.reg (c.base+27)]),
    (none,.alu (PTX.alu .fma .rp) (c.base+29) [.reg (c.base+28),.reg (c.base+17),.reg (c.base+7)]),
    (none,.alu .mov (c.base+30) [.imm 4546702662141488414]),
    (none,.alu (PTX.alu .mul .rp) (c.base+31) [.reg c.hi,.reg (c.base+30)]),
    (none,.alu (PTX.alu .neg .rn) (c.base+32) [.reg (c.base+31)]),
    (none,.alu (PTX.alu .fma .rm) (c.base+33) [.reg (c.base+32),.reg (c.base+29),.reg (c.base+7)]),
    (none,.alu .mov (c.base+34) [.imm 4546702662141488402]),
    (none,.alu (PTX.alu .mul .rm) (c.base+35) [.reg c.lo,.reg (c.base+34)]),
    (none,.alu (PTX.alu .neg .rn) (c.base+36) [.reg (c.base+35)]),
    (none,.alu (PTX.alu .fma .rp) (c.base+37) [.reg (c.base+36),.reg (c.base+25),.reg (c.base+7)]),
    (none,.alu .mov (c.base+38) [.imm 4551206261768858910]),
    (none,.alu (PTX.alu .mul .rp) (c.base+39) [.reg c.hi,.reg (c.base+38)]),
    (none,.alu (PTX.alu .neg .rn) (c.base+40) [.reg (c.base+39)]),
    (none,.alu (PTX.alu .fma .rm) (c.base+41) [.reg (c.base+40),.reg (c.base+37),.reg (c.base+7)]),
    (none,.alu .mov (c.base+42) [.imm 4551206261768858898]),
    (none,.alu (PTX.alu .mul .rm) (c.base+43) [.reg c.lo,.reg (c.base+42)]),
    (none,.alu (PTX.alu .neg .rn) (c.base+44) [.reg (c.base+43)]),
    (none,.alu (PTX.alu .fma .rp) (c.base+45) [.reg (c.base+44),.reg (c.base+33),.reg (c.base+7)]),
    (none,.alu (PTX.alu .mul .rp) (c.base+46) [.reg (c.base+45),.reg (c.base+45)]),
    (none,.alu (PTX.alu .mul .rp) (c.base+47) [.reg (c.base+46),.reg (c.base+46)]),
    (none,.alu (PTX.alu .mul .rp) (c.base+48) [.reg (c.base+47),.reg (c.base+47)]),
    (none,.alu (PTX.alu .mul .rp) (c.base+49) [.reg (c.base+48),.reg (c.base+48)]),
    (none,.alu (PTX.alu .mul .rp) (c.base+50) [.reg (c.base+49),.reg (c.base+49)]),
    (none,.alu (PTX.alu .mul .rp) (c.base+51) [.reg (c.base+50),.reg (c.base+50)]),
    (none,.alu (PTX.alu .mul .rp) (c.base+52) [.reg (c.base+51),.reg (c.base+51)]),
    (none,.alu (PTX.alu .mul .rp) (c.base+53) [.reg (c.base+52),.reg (c.base+52)]),
    (none,.alu (PTX.alu .mul .rp) (c.base+54) [.reg (c.base+53),.reg (c.base+53)]),
    (none,.alu (PTX.alu .mul .rp) (c.base+55) [.reg (c.base+54),.reg (c.base+54)]),
    (none,.alu (PTX.alu .mul .rp) (c.base+56) [.reg (c.base+55),.reg (c.base+55)]),
    (none,.alu (PTX.alu .mul .rp) (c.base+57) [.reg (c.base+56),.reg (c.base+56)]),
    (none,.alu (PTX.alu .mul .rp) (c.base+58) [.reg (c.base+57),.reg (c.base+57)]),
    (none,.alu (PTX.alu .mul .rp) (c.base+59) [.reg (c.base+58),.reg (c.base+58)]),
    (none,.alu (.add 32) (c.base+60) [.reg c.bucket,.imm 26]),
    (none,.alu .mov (c.base+61) [.imm 1]),
    (none,.alu (.shl 64) (c.base+62) [.reg (c.base+61),.reg (c.base+60)]),
    (none,.alu (toDouble 64) (c.base+63) [.reg (c.base+62)]),
    (none,.alu (PTX.alu .mul .rn) (c.base+64) [.reg (c.base+59),.reg (c.base+63)]),
    (none,.alu (toDouble 32) (c.base+65) [.reg c.coin]),
    (none,.alu (.fsetp ⟨true,true,false,false⟩ f64 false 1) (c.base+66)
      [.reg (c.base+64),.reg (c.base+65)]),
    (some (c.base+66,true),.bra (c.main+86)),
    (none,.alu (PTX.alu .mul .rm) (c.base+67) [.reg (c.base+41),.reg (c.base+41)]),
    (none,.alu (PTX.alu .mul .rm) (c.base+68) [.reg (c.base+67),.reg (c.base+67)]),
    (none,.alu (PTX.alu .mul .rm) (c.base+69) [.reg (c.base+68),.reg (c.base+68)]),
    (none,.alu (PTX.alu .mul .rm) (c.base+70) [.reg (c.base+69),.reg (c.base+69)]),
    (none,.alu (PTX.alu .mul .rm) (c.base+71) [.reg (c.base+70),.reg (c.base+70)]),
    (none,.alu (PTX.alu .mul .rm) (c.base+72) [.reg (c.base+71),.reg (c.base+71)]),
    (none,.alu (PTX.alu .mul .rm) (c.base+73) [.reg (c.base+72),.reg (c.base+72)]),
    (none,.alu (PTX.alu .mul .rm) (c.base+74) [.reg (c.base+73),.reg (c.base+73)]),
    (none,.alu (PTX.alu .mul .rm) (c.base+75) [.reg (c.base+74),.reg (c.base+74)]),
    (none,.alu (PTX.alu .mul .rm) (c.base+76) [.reg (c.base+75),.reg (c.base+75)]),
    (none,.alu (PTX.alu .mul .rm) (c.base+77) [.reg (c.base+76),.reg (c.base+76)]),
    (none,.alu (PTX.alu .mul .rm) (c.base+78) [.reg (c.base+77),.reg (c.base+77)]),
    (none,.alu (PTX.alu .mul .rm) (c.base+79) [.reg (c.base+78),.reg (c.base+78)]),
    (none,.alu (PTX.alu .mul .rm) (c.base+80) [.reg (c.base+79),.reg (c.base+79)]),
    (none,.alu (.add 32) (c.base+81) [.reg c.coin,.imm 1]),
    (none,.alu (toDouble 32) (c.base+82) [.reg (c.base+81)]),
    (none,.alu (PTX.alu .mul .rn) (c.base+83) [.reg (c.base+80),.reg (c.base+63)]),
    (none,.alu (.fsetp ⟨false,false,true,false⟩ f64 false 1) (c.base+84)
      [.reg (c.base+83),.reg (c.base+82)]),
    (none,.alu .selp c.out [.imm 1,.imm 2,.reg (c.base+84)]),
    (none,.bra (c.main+86)),
    (none,.alu (.setp .eq 32 true) (c.base+85) [.reg c.coin,.imm 0]),
    (none,.alu .selp c.out [.imm 2,.imm 0,.reg (c.base+85)]),
    (none,.alu (.setp .ne 32 true) (c.base+86) [.reg c.out,.imm 0])]

/-- The code holds the site. The branch of an upper endpoint below 64 lands on the first
Taylor step, or on an instruction before it that clears the outcome register. -/
def Code (c : Site) (C : List PInstr) : Prop :=
  (C.drop c.pc).take 7 = c.guards ∧ (C.drop c.main).take 87 = c.steps ∧
    (c.land = c.main ∨ c.land+1 = c.main ∧ C[c.land]? = some (none,.alu .mov c.out [.imm 0]))

/-- The five registers that the site reads are distinct and lie below the registers from
`base`. -/
def Fresh (c : Site) : Prop :=
  c.out < c.bucket ∧ c.bucket < c.coin ∧ c.coin < c.lo ∧ c.lo < c.hi ∧ c.hi < c.base

instance (c : Site) : Decidable c.Fresh := by
  unfold Fresh
  infer_instance

/-- The instruction that derives the predicate of the vote from the outcome. -/
def exit (c : Site) : ℕ := c.main+86

/-- The instruction after the site, which is the vote. -/
def next (c : Site) : ℕ := c.main+87

/-- The registers that the site reads: the cleared outcome, the bucket `b`, the coin
prefix `p` and the endpoint words `l` and `h`. -/
def inputs (c : Site) (l h b p : ℕ) : SymRegs :=
  [(c.out,u 0),(c.bucket,u b),(c.coin,u p),(c.lo,u l),(c.hi,u h)]

/-- The outcome `v` on arrival at the last instruction of the site. -/
def voted (c : Site) (v : ℕ) : SymRegs := [(c.out,u v)]

/-- The registers that the vote and the code after it read: the predicate "the outcome
is not zero" and the outcome `v`. -/
def outcome (c : Site) (v : ℕ) : SymRegs :=
  [(c.base+86,u (if v = 0 then 0 else 1)),(c.out,u v)]

end Site

variable {c : Site}

theorem Site.Code.guard (K : c.Code C) (i : ℕ) (hi : i < 7) {x : PInstr}
    (hx : c.guards[i]? = some x) : C[c.pc+i]? = some x := by
  rw [← hx,← K.1,List.getElem?_take_of_lt hi,List.getElem?_drop]

theorem Site.Code.line (K : c.Code C) (i : ℕ) (hi : i < 87) {x : PInstr}
    (hx : c.steps[i]? = some x) : C[c.main+i]? = some x := by
  rw [← hx,← K.2.1,List.getElem?_take_of_lt hi,List.getElem?_drop]

/-! ## Reading a register list -/

theorem look_head {a : ℕ} {y : UInt64} : look ((a,y)::ρ) a = some y := by
  rw [look,Nat.beq_refl]
  rfl

theorem look_tail {a r : ℕ} {x v : UInt64} (h : a ≠ r) (k : look ρ r = some v) :
    look ((a,x)::ρ) r = some v := by
  rw [look_skip h]
  exact k

/-- Registers that are held below a list are read through it. -/
theorem look_held {r : ℕ} : ∀ {A : SymRegs}, Live ρ A → look (A ++ ρ) r = look ρ r
  | [], _ => rfl
  | (d,x)::A, live => by
    change look ((d,x)::(A ++ ρ)) r = _
    rw [look]
    cases e : Nat.beq d r
    · exact look_held live.2
    · obtain rfl := Nat.eq_of_beq_eq_true e
      exact live.1.symm

theorem src_nil : sources ρ [] = some [] := rfl

theorem src_reg {a : ℕ} {x : UInt64} {as : List (Src ℕ)} {xs : List UInt64}
    (h : look ρ a = some x) (k : sources ρ as = some xs) :
    sources ρ (.reg a::as) = some (x::xs) := by
  rw [sources,k]
  change (look ρ a).bind _ = _
  rw [h]
  rfl

theorem src_imm {n : ℕ} {as : List (Src ℕ)} {xs : List UInt64} (hn : n < 2^64)
    (k : sources ρ as = some xs) : sources ρ (.imm n::as) = some (u n::xs) := by
  have b : Nat.blt n 18446744073709551616 = true := by
    rw [Nat.blt_eq]
    exact hn
  rw [sources,k]
  change (cond (Nat.blt n 18446744073709551616) (some (UInt64.ofNat n)) none).bind _ = _
  rw [b]
  rfl

/-- Read a register of a site from a register list. The hypotheses of `Site.Fresh` are
in the context. -/
macro "site_look" : tactic =>
  `(tactic| repeat (first | exact look_head | refine look_tail (by omega) ?_))

/-- Read the sources of an instruction of a site. -/
macro "site_src" : tactic =>
  `(tactic| repeat (first
    | exact src_nil
    | refine src_imm (by decide) ?_
    | refine src_reg (by site_look) ?_))

/-- Show that a register list holds the listed registers of a site. -/
macro "site_live" : tactic =>
  `(tactic| repeat (first | exact trivial | refine And.intro (by site_look) ?_))

/-! ## The registers that a site keeps -/

/-- The list `σ` agrees with `ρ` outside the outcome register and the 87 registers from
`base`. -/
def Frame (c : Site) (σ ρ : SymRegs) : Prop :=
  ∀ r, r ≠ c.out → r < c.base ∨ c.base+86 < r → look σ r = look ρ r

theorem Frame.refl (c : Site) (ρ : SymRegs) : Frame c ρ ρ := fun _ _ _ => rfl

theorem Frame.trans (h : Frame c τ σ) (k : Frame c σ ρ) : Frame c τ ρ :=
  fun r ho hr => (h r ho hr).trans (k r ho hr)

theorem Frame.cons {d : ℕ} {w : UInt64} (hd : d = c.out ∨ c.base ≤ d ∧ d ≤ c.base+86)
    (k : Frame c σ ρ) : Frame c ((d,w)::σ) ρ := by
  intro r ho hr
  rw [look_skip (by omega)]
  exact k r ho hr

theorem Frame.held (live : Live ρ A) : Frame c (A ++ ρ) ρ := fun _ _ _ => look_held live

/-- Discharge `Frame` for the registers that a block of a site wrote above the held
operands. -/
macro "site_frame" live:ident : tactic =>
  `(tactic| repeat (first | exact Frame.held $live | refine Frame.cons (by omega) ?_))

/-! ## Blocks of a site -/

/-- A lane runs from `s` to line `pc` without a store. It then holds the registers `L`
and has written no register outside the site since it held `ρ`. -/
def Runs (P : Machine T) (t : T) (R : WriteSet) (M N : Mem) (c : Site) (s : Thread)
    (ρ : SymRegs) (pc : ℕ) (L : SymRegs) : Prop :=
  ∃ z σ, Lane P t R M N s z blank ∧ Abs z pc σ ∧ Live σ L ∧ Frame c σ ρ

/-- A straight run that ends with the registers `σ` closes a block. -/
theorem Runs.of (r : Reach P t R M N s pc σ) (live : Live σ B) (keep : Frame c σ ρ) :
    Runs P t R M N c s ρ pc B := by
  obtain ⟨z,k,hz⟩ := r
  exact ⟨z,σ,k,hz,live,keep⟩

/-- A block continues a run. -/
theorem Runs.next (r : Runs P t R M N c s ρ pc A)
    (f : ∀ y σ, Abs y pc σ → Live σ A → Runs P t R M N c y σ pc' B) :
    Runs P t R M N c s ρ pc' B := by
  obtain ⟨y,σ,k,hy,live,keep⟩ := r
  obtain ⟨z,τ,j,hz,done,last⟩ := f y σ hy live
  exact ⟨z,τ,k.before j,hz,done,last.trans keep⟩

/-- A run may forget registers that it holds. -/
theorem Runs.weaken (r : Runs P t R M N c s ρ pc A) (h : ∀ σ, Live σ A → Live σ B) :
    Runs P t R M N c s ρ pc B := by
  obtain ⟨y,σ,k,hy,live,keep⟩ := r
  exact ⟨y,σ,k,hy,h σ live,keep⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Filter

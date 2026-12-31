import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionConvertWords

/-!
# Instructions 561 to 569 of decision_first_kernel

Registers 457, 458 and 459 hold words 6 and 7 of the lower bound `x - 256`, the last one
shifted up by 32 bits. Registers 440 and 444 hold accumulator 6 and word 7 of the upper
bound `x + y + 256`. The kernel converts the prefix of the lower bound rounding down and
the incremented prefix of the upper bound rounding up, and scales both by `2^-32`.
Registers 484 and 490 receive the two endpoints of `Double.PTX.endpoints`.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec Lachesis.Float

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 2048

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {x y : ℕ} {a b c v : UInt64}

/-- The registers that instructions 561 to 569 keep: the parameter pointer in register 481
above the registers of the addition. -/
def convertKept (x y : ℕ) (a b c v : UInt64) : SymRegs :=
  (481,v)::added x y a b c 1572864 1572896

/-- Registers on arrival at instruction 561. -/
def convertIn (x y : ℕ) (a b c v : UInt64) : SymRegs :=
  (457,u (Fixed.word (x-256) 6))::(458,u (Fixed.word (x-256) 7))::
    (459,u (Fixed.word (x-256) 7 * 2^32))::convertKept x y a b c v

/-- The lower endpoint, in register 484 on arrival at instruction 570. -/
def convertLow (x y : ℕ) : ℕ := (Double.PTX.endpoints ⟨x-256,x+y+256⟩).1

/-- The upper endpoint, in register 490 on arrival at instruction 570. -/
def convertHigh (x y : ℕ) : ℕ := (Double.PTX.endpoints ⟨x-256,x+y+256⟩).2

/-- Registers on arrival at instruction 570. -/
def convertOut (x y : ℕ) (a b c v : UInt64) : SymRegs :=
  (484,u (convertLow x y))::(490,u (convertHigh x y))::convertKept x y a b c v

theorem convertLow_lt (hx : x < 2^230) : convertLow x y < 2^64 :=
  (convertDown (n := (x-256) / 2^192)
    ((Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega))).2.2.2

theorem convertHigh_lt (hx : x < 2^230) (hy : y < 2^230) : convertHigh x y < 2^64 :=
  (convertUp (n := (x+y+256) / 2^192 + 1) (convertPrefix_lt (by omega))).2.2.2

/-- Every register written by instructions 561 to 569, newest first. -/
def convertAll (x y : ℕ) (a b c v : UInt64) : SymRegs :=
  (490,u (convertHigh x y))::
  (489,u (Double.PTX.fromWord .rp ((x+y+256) / 2^192 + 1)))::
  (488,u ((x+y+256) / 2^192 + 1))::(487,u ((x+y+256) / 2^192))::
  (486,u (Fixed.word (x+y+256) 6))::(485,u (Fixed.word (x+y+256) 7))::
  (484,u (convertLow x y))::
  (483,u (Double.PTX.fromWord .rm ((x-256) / 2^192)))::
  (482,u ((x-256) / 2^192))::convertIn x y a b c v

theorem convertLive : Live (convertAll x y a b c v) (convertOut x y a b c v) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

/-- A lane runs instructions 561 to 569 without a store and reaches 570 with the two
endpoints of the bounds `x - 256` and `x + y + 256` in registers 484 and 490. -/
theorem convertRun (hc : (P.env t).code = decision_first_kernel.body)
    (hw : (P.env t).window = 0) (hx : x < 2^230) (hy : y < 2^230)
    (hs : Abs s 561 (convertIn x y a b c v)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 570 (convertOut x y a b c v) := by
  have lo : x - 256 < 2^256 := by omega
  have hi : x + y + 256 < 2^256 := by omega
  have lp : (x-256) / 2^192 < 2^64 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr lo
  have hp : (x+y+256) / 2^192 + 1 < 2^64 := convertPrefix_lt (by omega)
  obtain ⟨d₁,d₂,d₃,d₄⟩ := convertDown lp
  obtain ⟨u₁,u₂,u₃,u₄⟩ := convertUp hp
  have r : Reach P t R M N s 561 _ := ⟨s,Lane.nil s,hs⟩
  replace r := r.next fun _ h => op h hc hw rfl rfl rfl rfl (u ((x-256) / 2^192))
    (convertJoin lo)
  replace r := r.next fun _ h => op (o := convertOp .rm) h hc hw rfl rfl rfl
    (by rw [List.map_singleton,toNat_ofNat_lt lp]; exact d₁)
    (u (Double.PTX.fromWord .rm ((x-256) / 2^192)))
    (by rw [List.map_singleton,toNat_ofNat_lt lp,toNat_ofNat_lt d₂]; rfl)
  replace r := r.next fun _ h => op (o := convertMul) h hc hw rfl rfl rfl
    (by
      change convertMul.unspec [(u _).toNat,convertScale] = none
      rw [toNat_ofNat_lt d₂]
      exact d₃)
    (u (convertLow x y))
    (by
      change convertMul.apply [(u _).toNat,convertScale] = _
      rw [toNat_ofNat_lt d₂,toNat_ofNat_lt (convertLow_lt hx)]
      rfl)
  replace r := r.next fun _ h => op h hc hw rfl rfl rfl rfl (u (Fixed.word (x+y+256) 7))
    (convertKeep _ _)
  replace r := r.next fun _ h => op h hc hw rfl rfl rfl rfl (u (Fixed.word (x+y+256) 6))
    (convertMask x y)
  replace r := r.next fun _ h => op h hc hw rfl rfl rfl rfl (u ((x+y+256) / 2^192))
    (convertInsert hi)
  replace r := r.next fun _ h => op h hc hw rfl rfl rfl rfl (u ((x+y+256) / 2^192 + 1))
    (convertSucc hp)
  replace r := r.next fun _ h => op (o := convertOp .rp) h hc hw rfl rfl rfl
    (by rw [List.map_singleton,toNat_ofNat_lt hp]; exact u₁)
    (u (Double.PTX.fromWord .rp ((x+y+256) / 2^192 + 1)))
    (by rw [List.map_singleton,toNat_ofNat_lt hp,toNat_ofNat_lt u₂]; rfl)
  replace r := r.next fun _ h => op (o := convertMul) h hc hw rfl rfl rfl
    (by
      change convertMul.unspec [(u _).toNat,convertScale] = none
      rw [toNat_ofNat_lt u₂]
      exact u₃)
    (u (convertHigh x y))
    (by
      change convertMul.apply [(u _).toNat,convertScale] = _
      rw [toNat_ofNat_lt u₂,toNat_ofNat_lt (convertHigh_lt hx hy)]
      rfl)
  obtain ⟨z,l,hz⟩ := r
  exact ⟨z,l,hz.sub (Live.sub convertLive)⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst

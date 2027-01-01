import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionConvertWords

/-!
# Instructions 864 to 872 of decision_first_kernel

Registers 735, 736 and 737 hold words 6 and 7 of the lower bound `x - 256`, the last one
shifted up by 32 bits. Registers 718 and 722 hold accumulator 6 and word 7 of the upper
bound `x + y + 256`. The kernel converts the prefix of the lower bound rounding down and
the incremented prefix of the upper bound rounding up, and scales both by `2^-32`.
Registers 758 and 764 receive the two endpoints of `Double.PTX.endpoints`.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec Lachesis.Float

set_option maxRecDepth 8192
set_option maxHeartbeats 4200000
set_option exponentiation.threshold 2048

variable {radix width : ℕ}
variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {x y : ℕ} {acc : ℕ} {v : UInt64}

/-- The registers that instructions 864 to 872 keep: the parameter pointer in register 755
above the registers of the addition. -/
def convertKept (x y : ℕ) (acc : ℕ) (v : UInt64) : SymRegs :=
  (755,v)::added x y acc 1572864 1572896

/-- Registers on arrival at instruction 864. -/
def convertIn (x y : ℕ) (acc : ℕ) (v : UInt64) : SymRegs :=
  (735,u (Fixed.word (x-256) 6))::(736,u (Fixed.word (x-256) 7))::
    (737,u (Fixed.word (x-256) 7 * 2^32))::convertKept x y acc v

/-- The lower endpoint, in register 758 on arrival at instruction 873. -/
def convertLow (x y : ℕ) : ℕ := (Double.PTX.endpoints ⟨x-256,x+y+256⟩).1

/-- The upper endpoint, in register 764 on arrival at instruction 873. -/
def convertHigh (x y : ℕ) : ℕ := (Double.PTX.endpoints ⟨x-256,x+y+256⟩).2

/-- Registers on arrival at instruction 873. -/
def convertOut (x y : ℕ) (acc : ℕ) (v : UInt64) : SymRegs :=
  (758,u (convertLow x y))::(764,u (convertHigh x y))::convertKept x y acc v

theorem convertLow_lt (hx : x < 2^230) : convertLow x y < 2^64 :=
  (convertDown (n := (x-256) / 2^192)
    ((Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega))).2.2.2

theorem convertHigh_lt (hx : x < 2^230) (hy : y < 2^230) : convertHigh x y < 2^64 :=
  (convertUp (n := (x+y+256) / 2^192 + 1) (convertPrefix_lt (by omega))).2.2.2

/-- Every register written by instructions 864 to 872, newest first. -/
def convertAll (x y : ℕ) (acc : ℕ) (v : UInt64) : SymRegs :=
  (764,u (convertHigh x y))::
  (763,u (Double.PTX.fromWord .rp ((x+y+256) / 2^192 + 1)))::
  (762,u ((x+y+256) / 2^192 + 1))::(761,u ((x+y+256) / 2^192))::
  (760,u (Fixed.word (x+y+256) 6))::(759,u (Fixed.word (x+y+256) 7))::
  (758,u (convertLow x y))::
  (757,u (Double.PTX.fromWord .rm ((x-256) / 2^192)))::
  (756,u ((x-256) / 2^192))::convertIn x y acc v

theorem convertLive : Live (convertAll x y acc v) (convertOut x y acc v) :=
  (by live)

/-- A lane runs instructions 864 to 872 without a store and reaches 873 with the two
endpoints of the bounds `x - 256` and `x + y + 256` in registers 758 and 764. -/
theorem convertRun (hc : (P.env t).code = (kernel radix width).body)
    (hw : (P.env t).window = 0) (hx : x < 2^230) (hy : y < 2^230)
    (hs : Abs s 864 (convertIn x y acc v)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 873 (convertOut x y acc v) := by
  have lo : x - 256 < 2^256 := by omega
  have hi : x + y + 256 < 2^256 := by omega
  have lp : (x-256) / 2^192 < 2^64 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr lo
  have hp : (x+y+256) / 2^192 + 1 < 2^64 := convertPrefix_lt (by omega)
  obtain ⟨d₁,d₂,d₃,d₄⟩ := convertDown lp
  obtain ⟨u₁,u₂,u₃,u₄⟩ := convertUp hp
  have r : Reach P t R M N s 864 _ := ⟨s,Lane.nil s,hs⟩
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

import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetLiftConvertWords
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetLiftFix
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionFPSteps

/-!
# The floor hint of the lift in gadget_kernel

Instruction 134 of gadget_kernel divides the binary64 word of `-v` in register 114 by the
binary64 word of the modulus, to nearest, and instruction 135 converts the quotient to a
signed 64-bit integer, rounding down. The result in register 116 is the floor hint that
instructions 136 to 196 correct.

The hint is derived from the Lachesis semantics of both instructions. The modulus word
decodes to `2013265921` exactly, so the division rounds the exact quotient `-v / 2013265921`
once. That quotient lies in `(-1, 0]` and the rounded one stays in the same unit interval,
so the conversion returns the integer floor of `-v / 2013265921` itself. `hint` runs the
two instructions on any instruction list that carries them, and `floor` continues through
the corrections of `LiftFix.run`.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.LiftHint
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec Lachesis.Float
open SigabaNeo.Lattices.GPU.Trapdoor
open SigabaNeo.Lattices.GPU.Trapdoor.Double SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst.FP
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.LiftConvert (word word_spec word_lt)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {C : List PInstr} {ρ : SymRegs} {v : ℕ}

/-! ## The instructions -/

/-- The binary64 word of the modulus `2013265921`, the immediate of instruction 134. -/
def divisor : ℕ := 4746231057299275776

/-- The conversion of instruction 135: binary64 to a signed 64-bit integer, rounding down. -/
abbrev floorOp : AluOp := .fcvtS64 f64 .rm false

/-- Instructions 134 and 135 of gadget_kernel. -/
def segment : List PInstr :=
  [(none,.alu (PTX.alu .div .rn) 115 [.reg 114,.imm divisor]),
   (none,.alu floorOp 116 [.reg 115])]

/-- The instruction list carries the floor hint at instructions 134 and 135. -/
def Code (C : List PInstr) : Prop := (C.drop 134).take 2 = segment

/-- The compiled gadget_kernel carries its own floor hint. -/
theorem code : Code gadget_kernel.body := rfl

/-- Read one instruction of the floor hint. -/
theorem Code.get (K : Code C) {pc : ℕ} {x : PInstr}
    (h : segment[pc - 134]? = some x) (hp : 134 ≤ pc := by decide) : C[pc]? = some x := by
  rw [← K,List.getElem?_take] at h
  split at h
  · rw [List.getElem?_drop] at h
    rwa [show 134 + (pc - 134) = pc by omega] at h
  · cases h

/-! ## The quotient word -/

/-- The word that instruction 134 leaves in register 115. -/
def quotient (v : ℕ) : ℕ := (PTX.alu .div .rn).apply [word v,divisor]

/-- The immediate of instruction 134 decodes to the modulus. -/
theorem divisor_ex : f64.ex false divisor = .num false 8444249305513984 1 (-22) := by
  decide +kernel

/-- The immediate of instruction 134 reads the modulus exactly. -/
theorem divisor_spec : Represents false divisor 2013265921 :=
  ⟨_,_,divisor_ex,by norm_num⟩

/-- The exact quotient of the two operands of instruction 134. -/
theorem ratio_range (hv : v < 2013265921) : InRange ((v:ℝ) / 2013265921) := by
  rcases Nat.eq_zero_or_pos v with rfl | hp
  · left
    simp
  · right
    have l : (1:ℝ) ≤ v := by exact_mod_cast hp
    have h : (v:ℝ) < 2013265921 := by exact_mod_cast hv
    have a : (1:ℝ) / 2^512 ≤ 1 / 2013265921 :=
      one_div_le_one_div_of_le (by norm_num)
        ((show (2013265921:ℝ) ≤ 2^31 by norm_num).trans
          (pow_le_pow_right₀ (by norm_num) (by decide)))
    have b : (1:ℝ) / 2013265921 ≤ v / 2013265921 :=
      div_le_div_of_nonneg_right l (by norm_num)
    have c : (v:ℝ) / 2013265921 ≤ 1 := by
      rw [div_le_one (by norm_num)]
      exact h.le
    exact ⟨a.trans b,c.trans (one_le_pow₀ (by norm_num))⟩

/-- The quotient word reads the exact quotient `v / 2013265921` rounded once, with the
sign of `-v`. The division is defined: its result is not an unspecified NaN. -/
theorem quotient_spec (hv : v < 2013265921) :
    ∃ y : ℝ, Represents (decide (0 < v)) (quotient v) y ∧
      Geometric.Near (if decide (0 < v) then -((v:ℝ) / 2013265921) else (v:ℝ) / 2013265921)
        (if decide (0 < v) then -y else y) := by
  obtain ⟨n,e,he,hx⟩ := word_spec (v := v) (by omega)
  have val : (n:ℝ) / (8444249305513984:ℕ) * 2^(e - (-22)) = (v:ℝ) / 2013265921 := by
    rw [hx,zpow_sub₀ (by norm_num)]
    norm_num
    ring
  have r := nearest_round (decide (0 < v)) n 8444249305513984 (e - (-22)) (by decide)
    (by rw [val]; exact ratio_range hv)
  dsimp only at r
  rw [val] at r
  obtain ⟨w,y,hw,rep,near⟩ := r
  have ev : Arith.div.eval .rn ([word v,divisor].map (f64.ex false)) =
      .num (decide (0 < v)) n 8444249305513984 (e - (-22)) := by
    simp [he,divisor_ex,Arith.eval,Ex.div]
  rw [← ev] at hw
  have q : quotient v = w := (evaluated hw).1
  rw [q]
  exact ⟨y,rep,near⟩

/-- The rounded quotient stays in the unit interval of the exact one, so its floor is the
integer floor of `-v / 2013265921`. -/
theorem floor_eq (hv : v < 2013265921) {y : ℝ}
    (h : Geometric.Near (if decide (0 < v) then -((v:ℝ) / 2013265921) else (v:ℝ) / 2013265921)
      (if decide (0 < v) then -y else y)) :
    ⌊if decide (0 < v) then -y else y⌋ = -(v:ℤ) / 2013265921 := by
  rcases Nat.eq_zero_or_pos v with rfl | hp
  · simp only [Nat.lt_irrefl,decide_false,Bool.false_eq_true,ite_false,Nat.cast_zero,
      zero_div,Geometric.Near,sub_zero,abs_zero] at h
    have y0 : y = 0 := abs_eq_zero.mp (le_antisymm h (abs_nonneg y))
    simp [y0]
  · simp only [hp,decide_true,ite_true,Geometric.Near,abs_neg] at h ⊢
    have l : (1:ℝ) ≤ v := by exact_mod_cast hp
    have u : (v:ℝ) ≤ 2013265920 := by exact_mod_cast Nat.le_of_lt_succ hv
    have a : (0:ℝ) < v / 2013265921 := by positivity
    have b : (v:ℝ) / 2013265921 ≤ 2013265920 / 2013265921 :=
      div_le_div_of_nonneg_right u (by norm_num)
    rw [abs_of_pos a] at h
    obtain ⟨lo,hi⟩ := abs_le.mp h
    have fl : ⌊-y⌋ = -1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [fl]
    omega

/-- The word that instruction 135 leaves in register 116. -/
theorem floor_word (hv : v < 2013265921) :
    floorOp.apply [quotient v] = ofInt 64 (-(v:ℤ) / 2013265921) := by
  obtain ⟨y,rep,near⟩ := quotient_spec hv
  have fl := floor_eq hv near
  have r := rep.signed_floor (by
    dsimp only
    rw [fl]
    omega)
  rw [fl] at r
  exact r

theorem quotient_lt (v : ℕ) : quotient v < 2^64 := alu_lt _ _ _

/-! ## The lane -/

/-- Registers on arrival at instruction 136: the floor of `-v / 2013265921` in register
116 and the quotient word in register 115, above the kept registers. -/
def hinted (v : ℕ) (ρ : SymRegs) : SymRegs :=
  (116,u (ofInt 64 (-(v:ℤ) / 2013265921)))::(115,u (quotient v))::ρ

/-- Instructions 134 and 135: a lane with the binary64 word of `-v` in register 114
reaches instruction 136 without a store, with the floor of `-v / 2013265921` in register
116. Every register of `ρ` is kept. -/
theorem hint (hc : (P.env t).code = C) (K : Code C) (hw : (P.env t).window = 0)
    (h114 : look ρ 114 = some (u (word v))) (hv : v < 2013265921) (hs : Abs s 134 ρ) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 136 (hinted v ρ) := by
  obtain ⟨y,rep,_⟩ := quotient_spec hv
  have src : sources ρ [.reg 114,.imm divisor] = some ([word v,divisor].map u) := by
    change (look ρ 114).bind _ = _
    rw [h114]
    rfl
  obtain ⟨a,la,ha⟩ := flt (P := P) (t := t) (R := R) (M := M) (N := N) hs hc hw
    (o := .div) (m := .rn) (dst := 115) (ws := [word v,divisor]) (v := quotient v)
    ⟨_,_,rep⟩ rfl (K.get rfl) src ⟨word_lt (by omega),by decide,trivial⟩ rfl
  obtain ⟨z,lz,hz⟩ := step (P := P) (t := t) (R := R) (M := M) (N := N) ha hc hw
    (o := floorOp) (dst := 116) (ws := [quotient v])
    (v := ofInt 64 (-(v:ℤ) / 2013265921)) (K.get rfl) rfl ⟨quotient_lt v,trivial⟩ rfl rfl
    (floor_word hv) (by unfold ofInt; omega)
  exact ⟨z,la.before lz,hz⟩

/-- Drop the quotient word when the kept registers do not hold register 115. -/
theorem hinted_floor {z : Thread} {pc : ℕ} (h : Abs z pc (hinted v ρ))
    (hρ : ∀ a ∈ ρ, a.1 ≠ 115) :
    Abs z pc ((116,u (ofInt 64 (-(v:ℤ) / 2013265921)))::ρ) := by
  refine h.sub fun r x k => ?_
  unfold hinted
  unfold look at k ⊢
  cases e : Nat.beq 116 r <;> rw [e] at k
  · unfold look
    cases e' : Nat.beq 115 r
    · exact k
    · obtain rfl := Nat.eq_of_beq_eq_true e'
      obtain ⟨b,hb,eq⟩ := Sum.DecisionFirst.FP.look_mem k
      exact (hρ b hb eq).elim
  · exact k

/-- The hint of `hint` is the exact floor, so it meets the bound that `LiftFix.run` asks. -/
theorem hint_close (v : ℕ) :
    |(-(v:ℤ) / 2013265921) - -(v:ℤ) / 2013265921| ≤ 1 := by
  rw [sub_self,abs_zero]
  decide

/-- Instructions 134 to 196: from the binary64 word of `-v` in register 114 and `v` in
register 37 to the floor of `-v / 2013265921` in register 148, the remainder in register
150 and 154 and a clear guard in register 165, at instruction 197. Every register of `ρ` is kept. -/
theorem floor (hc : (P.env t).code = C) (K : Code C) (F : LiftFix.Code C)
    (hw : (P.env t).window = 0) (hρ : ∀ a ∈ ρ, LiftFix.written a.1 = false)
    (h37 : look ρ 37 = some (u v)) (h114 : look ρ 114 = some (u (word v)))
    (hv : v < 2013265921) (hs : Abs s 134 ρ) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z 197 ((148,u (ofInt 64 (-(v:ℤ) / 2013265921)))::
        (150,u (-(v:ℤ) % 2013265921).toNat)::(165,0)::(154,0)::hinted v ρ) := by
  obtain ⟨a,la,ha⟩ := hint (R := R) (M := M) (N := N) hc K hw h114 hv hs
  have keep : ∀ b ∈ hinted v ρ, LiftFix.written b.1 = false := by
    intro b hb
    simp only [hinted,List.mem_cons] at hb
    rcases hb with rfl | rfl | hb
    · rfl
    · rfl
    · exact hρ b hb
  obtain ⟨z,lz,hz⟩ := LiftFix.run (R := R) (M := M) (N := N) hc F keep
    (v := v) (f := -(v:ℤ) / 2013265921) h37 rfl hv (hint_close v) ha
  exact ⟨z,la.before lz,hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.LiftHint

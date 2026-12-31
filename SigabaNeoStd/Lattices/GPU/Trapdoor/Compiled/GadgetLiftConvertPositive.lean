import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetLiftConvertZero

/-!
# The lift conversion of gadget_kernel on a positive word

A positive difference `v` below `2^31` in register 36 has a negative negation. The kernel
falls through the sign test at instruction 59 and negates the four 32-bit words back to
the magnitude `v`, whose three upper words are zero. The normalisation selects the lowest
word, counts its leading zeros and shifts it to the top, so the conversion at instruction
116 reads `lead v * 2^32` and is exact. Instructions 117 to 133 lower the exponent by
`32 + shift v` and set the sign bit, which leaves `word v` in register 114.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.LiftConvert
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec Lachesis.Float
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst (Reach)
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Reciprocal (Keep trim)

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {C : List PInstr} {ρ : SymRegs} {v : ℕ}

/-- Instructions 37 to 133 on a positive word below `2^31`: both conversion branches fall
through and register 114 receives `word v`. Registers outside 37 to 114 are untouched. -/
theorem positive (hc : (P.env t).code = C) (K : ConvertCode C) (hw : (P.env t).window = 0)
    (hρ : ∀ a ∈ ρ, a.1 < 37 ∨ 114 < a.1) (h36 : look ρ 36 = some (u v))
    (hv : 0 < v) (hl : v < 2^31) (hs : Abs s 37 ρ) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 134 ((114,u (word v))::(37,u v)::ρ) := by
  have hc' : shift v < 32 := shift_lt v
  obtain ⟨m1,m2⟩ := lead_bounds hv (show v < 2^32 by omega)
  have hclz := clz_eq hv (show v < 2^32 by omega)
  have hf : (AluOp.shf false false).apply [0,v,96 + shift v] = lead v :=
    funnel (by omega) m2 hc'
  obtain ⟨du,dv⟩ := raw_eq m1 m2
  have wv : word v = 2^63 + ((1053 - shift v) * 2^52 + lead v * 2^21) := word_pos hv
  rw [wv]
  generalize lead v = m at *
  generalize shift v = c at *
  have r : Reach P t R M N s 37 _ := ⟨s,Lane.nil s,hs⟩
  have r := alu r hc hw K 37 [v] v rfl (by decide) (first36 h36) (by lift_small) rfl rfl
    (widen32 (by omega)) (by omega)
  have r := alu r hc hw K 38 [0] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 41 [0] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 42 [v] v rfl (by decide) rfl (by lift_small) rfl rfl
    (widen64 (by omega)) (by omega)
  have r := subtract r hc hw K 43 40 39 0 v (2^64 - v) 0 rfl rfl rfl (by decide) rfl rfl
    (by omega) (by omega) (by decide) (by omega) (ite_eq_right (by omega))
  have r := alu r hc hw K 45 [0] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 46 [0] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 47 [1,0] 1 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 46 [0,1] 1 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := subtract r hc hw K 47 40 44 0 1 (2^64 - 1) 0 rfl rfl rfl (by decide) rfl rfl
    (by omega) (by omega) (by decide) rfl rfl
  have r := alu r hc hw K 48 [(2^64 - v)] (2^32 - v) rfl (by decide) rfl (by lift_small) rfl rfl
    ((low (by omega)).trans (by omega)) (by omega)
  have r := alu r hc hw K 49 [(2^64 - v),32] (2^32 - 1) rfl (by decide) rfl (by lift_small) rfl
    rfl
    ((high (by omega)).trans (by omega)) (by omega)
  have r := alu r hc hw K 50 [(2^32 - 1)] (2^32 - 1) rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 51 [(2^64 - 1)] (2^32 - 1) rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 52 [(2^64 - 1),32] (2^32 - 1) rfl (by decide) rfl (by lift_small) rfl
    rfl
    rfl (by omega)
  have r := alu r hc hw K 53 [(2^32 - 1)] (2^32 - 1) rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 54 [(2^32 - 1),2147483648] 2147483648 rfl (by decide) rfl (by
    lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 55 [2147483648,0] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := skip r hc K rfl (by decide) rfl
  have r := alu r hc hw K 56 [0] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 57 [0] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 58 [(2^32 - v)] (2^32 - v) rfl (by decide) rfl (by lift_small) rfl rfl
    (widen32 (by omega)) (by omega)
  have r := alu r hc hw K 59 [0,(2^32 - v)] (2^64 - (2^32 - v)) rfl (by decide) rfl (by
    lift_small) rfl rfl
    (negate64 (by omega) (by omega)) (by omega)
  have r := alu r hc hw K 40 [0,(2^32 - v)] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    (borrow64 (by omega) (by omega)) (by omega)
  have r := alu r hc hw K 48 [(2^64 - (2^32 - v))] v rfl (by decide) rfl (by lift_small) rfl rfl
    ((low (by omega)).trans (by omega)) (by omega)
  have r := alu r hc hw K 60 [0] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 61 [(2^32 - 1)] (2^32 - 1) rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 62 [1,0] 1 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 61 [(2^32 - 1),1] (2^32) rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 62 [0,2^32] (2^64 - 2^32) rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 40 [0,2^32] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 50 [(2^64 - 2^32)] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 63 [0] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 64 [(2^32 - 1)] (2^32 - 1) rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 65 [1,0] 1 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 64 [(2^32 - 1),1] (2^32) rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 65 [0,2^32] (2^64 - 2^32) rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 40 [0,2^32] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 51 [(2^64 - 2^32)] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 66 [0] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 67 [(2^32 - 1)] (2^32 - 1) rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 68 [1,0] 1 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 67 [(2^32 - 1),1] (2^32) rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 68 [0,2^32] (2^64 - 2^32) rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 53 [(2^64 - 2^32)] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 69 [0,0] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 70 [0,0] 1 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 71 [0] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 72 [0,0,1] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 73 [v,0,1] v rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 74 [0,0,1] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 75 [0,v,1] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 76 [64,0,1] 64 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 77 [0,0] 1 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 78 [v,0,1] v rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 79 [0,v,1] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 80 [0,0,1] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 81 [0,0,1] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 82 [32,0,1] 32 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 83 [32,64] 96 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 84 [v] c rfl (by decide) rfl (by lift_small) rfl rfl
    hclz (by omega)
  have r := alu r hc hw K 85 [96,c] (96 + c) rfl (by decide) rfl (by lift_small) rfl rfl
    (count hc') (by omega)
  have r := alu r hc hw K 86 [0,v,(96 + c)] m rfl (by decide) rfl (by lift_small) rfl rfl
    hf (by omega)
  have r := alu r hc hw K 87 [0,0,(96 + c)] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    (funnel_zero _) (by omega)
  have r := alu r hc hw K 88 [0,0,(96 + c)] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    (funnel_zero _) (by omega)
  have r := alu r hc hw K 89 [0,0,(96 + c)] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    (funnel_zero _) (by omega)
  have r := alu r hc hw K 90 [0,0] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 91 [0,0] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 92 [1,0,0] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 93 [0,0] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 94 [m] m rfl (by decide) rfl (by lift_small) rfl rfl
    (widen32 (by omega)) (by omega)
  have r := alu r hc hw K 95 [0] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 96 [m,0,32,32] (m * 2^32) rfl (by decide) rfl (by lift_small) rfl
    join_defined
    ((join (by omega) (by omega)).trans (by omega)) (by omega)
  have r := alu r hc hw K 97 [(96 + c),128] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    (nonzero hc') (by omega)
  have r := skip r hc K rfl (by decide) rfl
  have r := alu r hc hw K 98 [(m * 2^32)] (1085 * 2^52 + m * 2^21) rfl (by decide) rfl (by
    lift_small) rfl du
    dv (by omega)
  have r := alu r hc hw K 99 [(1085 * 2^52 + m * 2^21)] (1085 * 2^52 + m * 2^21) rfl (by decide)
    rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 100 [(96 + c),20] ((96 + c) * 2^20) rfl (by decide) rfl (by lift_small)
    rfl rfl
    (scaled hc') (by omega)
  have r := alu r hc hw K 101 [67108864] 67108864 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 102 [67108864,((96 + c) * 2^20)] (2^32 - (32 + c) * 2^20) rfl (by
    decide) rfl (by lift_small) rfl rfl
    (offset hc') (by omega)
  have r := alu r hc hw K 103 [(1085 * 2^52 + m * 2^21),32] ((1085 * 2^52 + m * 2^21) / 2^32) rfl
    (by decide) rfl (by lift_small) rfl rfl
    (high (by omega)) (by omega)
  have r := alu r hc hw K 104 [((1085 * 2^52 + m * 2^21) / 2^32)] ((1085 * 2^52 + m * 2^21) /
    2^32) rfl (by decide) rfl (by lift_small) rfl rfl
    ((low (by omega)).trans (by omega)) (by omega)
  have r := alu r hc hw K 105 [(2^32 - (32 + c) * 2^20),((1085 * 2^52 + m * 2^21) / 2^32)] ((1085
    * 2^52 + m * 2^21) / 2^32 - (32 + c) * 2^20) rfl (by decide) rfl (by lift_small) rfl rfl
    (adjust hc' (by omega) (by omega)) (by omega)
  have r := alu r hc hw K 106 [((1085 * 2^52 + m * 2^21) / 2^32 - (32 + c) * 2^20)] ((1085 * 2^52
    + m * 2^21) / 2^32 - (32 + c) * 2^20) rfl (by decide) rfl (by lift_small) rfl rfl
    (widen32 (by omega)) (by omega)
  have r := alu r hc hw K 107 [(1085 * 2^52 + m * 2^21),4294967295] ((1085 * 2^52 + m * 2^21) %
    2^32) rfl (by decide) rfl (by lift_small) rfl rfl
    (mask (by omega)) (by omega)
  have r := alu r hc hw K 38 [((1085 * 2^52 + m * 2^21) / 2^32 - (32 + c) * 2^20),((1085 * 2^52 +
    m * 2^21) % 2^32),32,32] ((1053 - c) * 2^52 + m * 2^21) rfl (by decide) rfl (by lift_small)
    rfl join_defined
    ((join (by omega) (by omega)).trans (by omega)) (by omega)
  have r := alu r hc hw K 108 [((1053 - c) * 2^52 + m * 2^21),32] (((1053 - c) * 2^52 + m * 2^21)
    / 2^32) rfl (by decide) rfl (by lift_small) rfl rfl
    (high (by omega)) (by omega)
  have r := alu r hc hw K 109 [(((1053 - c) * 2^52 + m * 2^21) / 2^32)] (((1053 - c) * 2^52 + m *
    2^21) / 2^32) rfl (by decide) rfl (by lift_small) rfl rfl
    ((low (by omega)).trans (by omega)) (by omega)
  have r := alu r hc hw K 110 [2147483648,(((1053 - c) * 2^52 + m * 2^21) / 2^32)] (2^31 + ((1053
    - c) * 2^52 + m * 2^21) / 2^32) rfl (by decide) rfl (by lift_small) rfl rfl
    (sign (by omega)) (by omega)
  have r := alu r hc hw K 111 [(2^31 + ((1053 - c) * 2^52 + m * 2^21) / 2^32)] (2^31 + ((1053 -
    c) * 2^52 + m * 2^21) / 2^32) rfl (by decide) rfl (by lift_small) rfl rfl
    (widen32 (by omega)) (by omega)
  have r := alu r hc hw K 112 [((1053 - c) * 2^52 + m * 2^21),4294967295] (((1053 - c) * 2^52 + m
    * 2^21) % 2^32) rfl (by decide) rfl (by lift_small) rfl rfl
    (mask (by omega)) (by omega)
  have r := alu r hc hw K 113 [(2^31 + ((1053 - c) * 2^52 + m * 2^21) / 2^32),(((1053 - c) * 2^52
    + m * 2^21) % 2^32),32,32] (2^63 + ((1053 - c) * 2^52 + m * 2^21)) rfl (by decide) rfl (by
    lift_small) rfl join_defined
    ((join (by omega) (by omega)).trans (by omega)) (by omega)
  have r := alu r hc hw K 114 [(2^63 + ((1053 - c) * 2^52 + m * 2^21))] (2^63 + ((1053 - c) *
    2^52 + m * 2^21)) rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  obtain ⟨z,k,hz⟩ := r
  exact ⟨z,k,trim hz [(114,u (2^63 + ((1053 - c) * 2^52 + m * 2^21))),(37,u v)] ⟨rfl,rfl,trivial⟩
    (by lift_keep) hρ⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.LiftConvert

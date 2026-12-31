import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetLiftConvertSteps

/-!
# The lift conversion of gadget_kernel on a zero word

A zero difference in register 36 has a zero negation. The sign test at instruction 59
jumps over the negation of the four words to instruction 86, the shift count reaches 128
and the test at instruction 115 jumps over the binary64 conversion to instruction 127.
Register 114 receives the zero word.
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

/-- Instructions 37 to 133 on a zero word: both conversion branches are taken and
register 114 receives zero. Registers outside 37 to 114 are untouched. -/
theorem zero (hc : (P.env t).code = C) (K : ConvertCode C) (hw : (P.env t).window = 0)
    (hρ : ∀ a ∈ ρ, a.1 < 37 ∨ 114 < a.1) (h36 : look ρ 36 = some (u 0))
    (hs : Abs s 37 ρ) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 134 ((114,u 0)::(37,u 0)::ρ) := by
  have r : Reach P t R M N s 37 _ := ⟨s,Lane.nil s,hs⟩
  have r := alu r hc hw K 37 [0] 0 rfl (by decide) (first36 h36) (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 38 [0] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 41 [0] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 42 [0] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := subtract r hc hw K 43 40 39 0 0 0 1 rfl rfl rfl (by decide) rfl rfl
    (by omega) (by omega) (by decide) rfl rfl
  have r := alu r hc hw K 45 [0] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 46 [0] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 47 [1,1] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 46 [0,0] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := subtract r hc hw K 47 40 44 0 0 0 1 rfl rfl rfl (by decide) rfl rfl
    (by omega) (by omega) (by decide) rfl rfl
  have r := alu r hc hw K 48 [0] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 49 [0,32] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 50 [0] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 51 [0] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 52 [0,32] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 53 [0] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 54 [0,2147483648] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 55 [0,0] 1 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := jump r hc K rfl (by decide) rfl
  have r := alu r hc hw K 69 [0,0] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 70 [0,0] 1 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 71 [0] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 72 [0,0,1] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 73 [0,0,1] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 74 [0,0,1] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 75 [0,0,1] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 76 [64,0,1] 64 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 77 [0,0] 1 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 78 [0,0,1] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 79 [0,0,1] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 80 [0,0,1] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 81 [0,0,1] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 82 [32,0,1] 32 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 83 [32,64] 96 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 84 [0] 32 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 85 [96,32] 128 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 86 [0,0,128] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 87 [0,0,128] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 88 [0,0,128] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 89 [0,0,128] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 90 [0,0] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 91 [0,0] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 92 [1,0,0] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 93 [0,0] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 94 [0] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 95 [0] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 96 [0,0,32,32] 0 rfl (by decide) rfl (by lift_small) rfl join_defined
    (join (by decide) (by decide)) (by omega)
  have r := alu r hc hw K 97 [128,128] 1 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := jump r hc K rfl (by decide) rfl
  have r := alu r hc hw K 108 [0,32] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 109 [0] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 110 [0,0] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 111 [0] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 112 [0,4294967295] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  have r := alu r hc hw K 113 [0,0,32,32] 0 rfl (by decide) rfl (by lift_small) rfl join_defined
    (join (by decide) (by decide)) (by omega)
  have r := alu r hc hw K 114 [0] 0 rfl (by decide) rfl (by lift_small) rfl rfl
    rfl (by omega)
  obtain ⟨z,k,hz⟩ := r
  exact ⟨z,k,trim hz [(114,u 0),(37,u 0)] ⟨rfl,rfl,trivial⟩ (by lift_keep) hρ⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.LiftConvert

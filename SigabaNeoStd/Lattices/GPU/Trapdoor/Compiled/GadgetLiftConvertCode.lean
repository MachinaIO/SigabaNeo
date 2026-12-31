import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetReciprocalCode

/-!
# The lift conversion of gadget_kernel: code

Instructions 37 to 133 of gadget_kernel negate the reduced difference in register 36 as a
128-bit integer and convert the result to binary64. The compiler emits the general
conversion of a signed 128-bit integer: it takes the magnitude in four 32-bit words,
normalises the leading word, converts the 64 leading bits and corrects the exponent and
the sign in the high word of the result. The proofs read the instructions through
`ConvertCode`, which holds for every instruction list that carries the same instructions
at the same positions.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.LiftConvert
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec Lachesis.Float
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst (convertOp)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {C : List PInstr}

/-- Instructions 37 to 133 of gadget_kernel. -/
def segment : List PInstr :=
  [(none,.alu (.cvt 64 32 false) 37 [.reg 36]),
   (none,.alu .mov 38 [.imm 0]),
   (none,.alu (.cvt 128 64 false) 41 [.reg 38]),
   (none,.alu (.cvt 128 64 false) 42 [.reg 37]),
   (none,.alu (.sub 128) 43 [.reg 41,.reg 42]),
   (none,.alu (.setp .ge 128 false) 40 [.reg 41,.reg 42]),
   (none,.alu (.cvt 64 128 false) 39 [.reg 43]),
   (none,.alu (.cvt 128 64 false) 45 [.reg 38]),
   (none,.alu (.cvt 128 64 false) 46 [.imm 0]),
   (none,.alu (.sub 128) 47 [.imm 1,.reg 40]),
   (none,.alu (.add 128) 46 [.reg 46,.reg 47]),
   (none,.alu (.sub 128) 47 [.reg 45,.reg 46]),
   (none,.alu (.setp .ge 128 false) 40 [.reg 45,.reg 46]),
   (none,.alu (.cvt 64 128 false) 44 [.reg 47]),
   (none,.alu (.cvt 32 64 false) 48 [.reg 39]),
   (none,.alu (.shr 64 false) 49 [.reg 39,.imm 32]),
   (none,.alu (.cvt 32 64 false) 50 [.reg 49]),
   (none,.alu (.cvt 32 64 false) 51 [.reg 44]),
   (none,.alu (.shr 64 false) 52 [.reg 44,.imm 32]),
   (none,.alu (.cvt 32 64 false) 53 [.reg 52]),
   (none,.alu (.and 32) 54 [.reg 53,.imm 2147483648]),
   (none,.alu (.setp .eq 32 true) 55 [.reg 54,.imm 0]),
   (some (55,true),.bra 86),
   (none,.alu .mov 56 [.imm 0]),
   (none,.alu (.cvt 64 32 false) 57 [.reg 56]),
   (none,.alu (.cvt 64 32 false) 58 [.reg 48]),
   (none,.alu (.sub 64) 59 [.reg 57,.reg 58]),
   (none,.alu (.setp .ge 64 false) 40 [.reg 57,.reg 58]),
   (none,.alu (.cvt 32 64 false) 48 [.reg 59]),
   (none,.alu (.cvt 64 32 false) 60 [.reg 56]),
   (none,.alu (.cvt 64 32 false) 61 [.reg 50]),
   (none,.alu (.sub 64) 62 [.imm 1,.reg 40]),
   (none,.alu (.add 64) 61 [.reg 61,.reg 62]),
   (none,.alu (.sub 64) 62 [.reg 60,.reg 61]),
   (none,.alu (.setp .ge 64 false) 40 [.reg 60,.reg 61]),
   (none,.alu (.cvt 32 64 false) 50 [.reg 62]),
   (none,.alu (.cvt 64 32 false) 63 [.reg 56]),
   (none,.alu (.cvt 64 32 false) 64 [.reg 51]),
   (none,.alu (.sub 64) 65 [.imm 1,.reg 40]),
   (none,.alu (.add 64) 64 [.reg 64,.reg 65]),
   (none,.alu (.sub 64) 65 [.reg 63,.reg 64]),
   (none,.alu (.setp .ge 64 false) 40 [.reg 63,.reg 64]),
   (none,.alu (.cvt 32 64 false) 51 [.reg 65]),
   (none,.alu (.cvt 64 32 false) 66 [.reg 56]),
   (none,.alu (.cvt 64 32 false) 67 [.reg 53]),
   (none,.alu (.sub 64) 68 [.imm 1,.reg 40]),
   (none,.alu (.add 64) 67 [.reg 67,.reg 68]),
   (none,.alu (.sub 64) 68 [.reg 66,.reg 67]),
   (none,.alu (.cvt 32 64 false) 53 [.reg 68]),
   (none,.alu (.or 32) 69 [.reg 53,.reg 51]),
   (none,.alu (.setp .eq 32 true) 70 [.reg 69,.imm 0]),
   (none,.alu .mov 71 [.imm 0]),
   (none,.alu .selp 72 [.reg 50,.reg 53,.reg 70]),
   (none,.alu .selp 73 [.reg 48,.reg 51,.reg 70]),
   (none,.alu .selp 74 [.imm 0,.reg 50,.reg 70]),
   (none,.alu .selp 75 [.imm 0,.reg 48,.reg 70]),
   (none,.alu .selp 76 [.imm 64,.imm 0,.reg 70]),
   (none,.alu (.setp .eq 32 true) 77 [.reg 72,.imm 0]),
   (none,.alu .selp 78 [.reg 73,.reg 72,.reg 77]),
   (none,.alu .selp 79 [.reg 74,.reg 73,.reg 77]),
   (none,.alu .selp 80 [.reg 75,.reg 74,.reg 77]),
   (none,.alu .selp 81 [.imm 0,.reg 75,.reg 77]),
   (none,.alu .selp 82 [.imm 32,.imm 0,.reg 77]),
   (none,.alu (.or 32) 83 [.reg 82,.reg 76]),
   (none,.alu (.clz 32) 84 [.reg 78]),
   (none,.alu (.add 32) 85 [.reg 83,.reg 84]),
   (none,.alu (.shf false false) 86 [.reg 79,.reg 78,.reg 85]),
   (none,.alu (.shf false false) 87 [.reg 80,.reg 79,.reg 85]),
   (none,.alu (.shf false false) 88 [.reg 81,.reg 80,.reg 85]),
   (none,.alu (.shf false false) 89 [.reg 71,.reg 81,.reg 85]),
   (none,.alu (.or 32) 90 [.reg 89,.reg 88]),
   (none,.alu (.setp .ne 32 true) 91 [.reg 90,.imm 0]),
   (none,.alu .selp 92 [.imm 1,.imm 0,.reg 91]),
   (none,.alu (.or 32) 93 [.reg 87,.reg 92]),
   (none,.alu (.cvt 64 32 false) 94 [.reg 86]),
   (none,.alu (.cvt 64 32 false) 95 [.reg 93]),
   (none,.alu (.bfi 64) 96 [.reg 94,.reg 95,.imm 32,.imm 32]),
   (none,.alu (.setp .eq 32 true) 97 [.reg 85,.imm 128]),
   (some (97,true),.bra 127),
   (none,.alu (convertOp .rn) 98 [.reg 96]),
   (none,.alu .mov 99 [.reg 98]),
   (none,.alu (.shl 32) 100 [.reg 85,.imm 20]),
   (none,.alu .mov 101 [.imm 67108864]),
   (none,.alu (.sub 32) 102 [.reg 101,.reg 100]),
   (none,.alu (.shr 64 false) 103 [.reg 99,.imm 32]),
   (none,.alu (.cvt 32 64 false) 104 [.reg 103]),
   (none,.alu (.add 32) 105 [.reg 102,.reg 104]),
   (none,.alu (.cvt 64 32 false) 106 [.reg 105]),
   (none,.alu (.and 64) 107 [.reg 99,.imm 4294967295]),
   (none,.alu (.bfi 64) 38 [.reg 106,.reg 107,.imm 32,.imm 32]),
   (none,.alu (.shr 64 false) 108 [.reg 38,.imm 32]),
   (none,.alu (.cvt 32 64 false) 109 [.reg 108]),
   (none,.alu (.or 32) 110 [.reg 54,.reg 109]),
   (none,.alu (.cvt 64 32 false) 111 [.reg 110]),
   (none,.alu (.and 64) 112 [.reg 38,.imm 4294967295]),
   (none,.alu (.bfi 64) 113 [.reg 111,.reg 112,.imm 32,.imm 32]),
   (none,.alu .mov 114 [.reg 113])]

/-- The instruction list carries the lift conversion at instructions 37 to 133. -/
def ConvertCode (C : List PInstr) : Prop := (C.drop 37).take 97 = segment

/-- The compiled gadget_kernel carries its own lift conversion. -/
theorem convert_code : ConvertCode gadget_kernel.body := rfl

/-- Read one instruction of the lift conversion. -/
theorem ConvertCode.get (K : ConvertCode C) {pc : ℕ} {x : PInstr}
    (h : segment[pc - 37]? = some x) (hp : 37 ≤ pc := by decide) : C[pc]? = some x := by
  rw [← K,List.getElem?_take] at h
  split at h
  · rw [List.getElem?_drop] at h
    rwa [show 37 + (pc - 37) = pc by omega] at h
  · cases h

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.LiftConvert

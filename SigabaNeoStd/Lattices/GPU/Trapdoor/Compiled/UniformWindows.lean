import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.UniformRegisters

/-!
# The unrolled main and short windows in uniform_kernel
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open KeyLayout
open Maximum SigabaNeo.Lattices.Trapdoor.MP12.Stream

variable {w : ℕ} {key coins : Buffer} {f : Tape} {heap : List Alloc} {i : ℕ} {T : Type}
  {P : Machine T} {t : T}

theorem Ready.flagFits (h : Ready w P t key coins f) : 4*flagIndex w < 2^64 := by
  have := offsets w
  have := h.width
  have := Nat.mul_le_mul h.width h.width
  omega

/-- One load, predicate and conditional branch of an unrolled window. The
continuation PC, predicate register and rule for the final test come from
the decoder. The load proof fixes the address and returned word. -/
local macro "probe_word " h:ident σ:ident nextPc:num pred:num inv:term:max
    test:ident load:term:max : tactic =>
  `(tactic| refine Scan.cons (next := $nextPc)
      (Probe.checked ($h).code ($h).win $pred $inv _ rfl
        ⟨$load,congrArg some ($test _),rfl,expect $σ⟩ rfl rfl
        ⟨rfl,expect $σ⟩ ⟨rfl,expect $σ⟩ (expect $σ)) ?_)

theorem main0 (h : Ready w P t key coins f) (hi : i+3 < 139264) :
    Runs w P t key f 28 (pubWindow key coins i 0 27) 52
      ((41,u (result (left f i)).val)::pubRegs key coins i) blank (missing (left f i)) := by
  let σ := pubWindow key coins i 0 27
  have hi' : i < 139264 := by omega
  refine Scan.finish (r := 28) (yes := 44) (no := 257) (v := Tape.window f (5*(i)) 5) (q := 2013265921) ?_ ?_ ?_
  · probe_word h σ 31 29 false testMain (h.mainWord hi' (j := 0) (by decide))
    probe_word h σ 34 30 false testMain (h.mainWord hi' (j := 1) (by decide))
    probe_word h σ 37 31 false testMain (h.mainWord hi' (j := 2) (by decide))
    probe_word h σ 40 32 false testMain (h.mainWord hi' (j := 3) (by decide))
    probe_word h σ 43 33 false testMain (h.mainWord hi' (j := 4) (by decide))
    exact .nil (Jump.skip h.code rfl)
  · intro x
    exact straightLine (n := 8) h.code h.win rfl
      ⟨congrArg some (mainRemainder x),expect (pubRegs key coins i)⟩
  · exact report h.code h.win rfl h.ptr 171 172 rfl
      (Immediate.add (k := 4*flagIndex w) h.flagFits rfl ⟨rfl,expect σ⟩) rfl rfl
      (fun _ => ⟨rfl,expect (pubRegs key coins i)⟩) rfl

theorem main1 (h : Ready w P t key coins f) (hi : i+3 < 139264) :
    Runs w P t key f 86 (pubWindow key coins i 1 63) 110
      ((77,u (result (left f (i+1))).val)::pubRegs key coins i) blank (missing (left f (i+1))) := by
  let σ := pubWindow key coins i 1 63
  have hi' : i+1 < 139264 := by omega
  refine Scan.finish (r := 64) (yes := 102) (no := 273) (v := Tape.window f (5*(i+1)) 5) (q := 2013265921) ?_ ?_ ?_
  · probe_word h σ 89 65 false testMain (h.mainWord hi' (j := 0) (by decide))
    probe_word h σ 92 66 false testMain (h.mainWord hi' (j := 1) (by decide))
    probe_word h σ 95 67 false testMain (h.mainWord hi' (j := 2) (by decide))
    probe_word h σ 98 68 false testMain (h.mainWord hi' (j := 3) (by decide))
    probe_word h σ 101 69 false testMain (h.mainWord hi' (j := 4) (by decide))
    exact .nil (Jump.skip h.code rfl)
  · intro x
    exact straightLine (n := 8) h.code h.win rfl
      ⟨congrArg some (mainRemainder x),expect (pubRegs key coins i)⟩
  · exact report h.code h.win rfl h.ptr 179 180 rfl
      (Immediate.add (k := 4*flagIndex w) h.flagFits rfl ⟨rfl,expect σ⟩) rfl rfl
      (fun _ => ⟨rfl,expect (pubRegs key coins i)⟩) rfl

theorem main2 (h : Ready w P t key coins f) (hi : i+3 < 139264) :
    Runs w P t key f 141 (pubWindow key coins i 2 97) 165
      ((111,u (result (left f (i+2))).val)::pubRegs key coins i) blank (missing (left f (i+2))) := by
  let σ := pubWindow key coins i 2 97
  have hi' : i+2 < 139264 := by omega
  refine Scan.finish (r := 98) (yes := 157) (no := 277) (v := Tape.window f (5*(i+2)) 5) (q := 2013265921) ?_ ?_ ?_
  · probe_word h σ 144 99 false testMain (h.mainWord hi' (j := 0) (by decide))
    probe_word h σ 147 100 false testMain (h.mainWord hi' (j := 1) (by decide))
    probe_word h σ 150 101 false testMain (h.mainWord hi' (j := 2) (by decide))
    probe_word h σ 153 102 false testMain (h.mainWord hi' (j := 3) (by decide))
    probe_word h σ 156 103 false testMain (h.mainWord hi' (j := 4) (by decide))
    exact .nil (Jump.skip h.code rfl)
  · intro x
    exact straightLine (n := 8) h.code h.win rfl
      ⟨congrArg some (mainRemainder x),expect (pubRegs key coins i)⟩
  · exact report h.code h.win rfl h.ptr 181 182 rfl
      (Immediate.add (k := 4*flagIndex w) h.flagFits rfl ⟨rfl,expect σ⟩) rfl rfl
      (fun _ => ⟨rfl,expect (pubRegs key coins i)⟩) rfl

theorem main3 (h : Ready w P t key coins f) (hi : i+3 < 139264) :
    Runs w P t key f 200 (pubWindow key coins i 3 135) 224
      ((149,u (result (left f (i+3))).val)::pubRegs key coins i) blank (missing (left f (i+3))) := by
  let σ := pubWindow key coins i 3 135
  have hi' : i+3 < 139264 := by omega
  refine Scan.finish (r := 136) (yes := 216) (no := 281) (v := Tape.window f (5*(i+3)) 5) (q := 2013265921) ?_ ?_ ?_
  · probe_word h σ 203 137 false testMain (h.mainWord hi' (j := 0) (by decide))
    probe_word h σ 206 138 false testMain (h.mainWord hi' (j := 1) (by decide))
    probe_word h σ 209 139 false testMain (h.mainWord hi' (j := 2) (by decide))
    probe_word h σ 212 140 false testMain (h.mainWord hi' (j := 3) (by decide))
    probe_word h σ 215 141 false testMain (h.mainWord hi' (j := 4) (by decide))
    exact .nil (Jump.skip h.code rfl)
  · intro x
    exact straightLine (n := 8) h.code h.win rfl
      ⟨congrArg some (mainRemainder x),expect (pubRegs key coins i)⟩
  · exact report h.code h.win rfl h.ptr 183 184 rfl
      (Immediate.add (k := 4*flagIndex w) h.flagFits rfl ⟨rfl,expect σ⟩) rfl rfl
      (fun _ => ⟨rfl,expect (pubRegs key coins i)⟩) rfl

theorem secret0 (h : Ready w P t key coins f) (hi : i+3 < shortCount w) :
    Runs w P t key f 54 (secRegs w key coins i) 68
      ((50,u (result (secret f i)).val)::secRegs w key coins i) blank (missing (secret f i)) := by
  let σ := secRegs w key coins i
  have hi' : i < shortCount w := by omega
  refine Scan.finish (r := 42) (yes := 63) (no := 253) (v := Tape.window f (696320+3*(i)) 3) (q := 5) ?_ ?_ ?_
  · probe_word h σ 57 43 false testShort
      (h.smallWord (a := 8*(696320+3*i)) (d := 0) hi' (j := 0) (by decide) (by omega))
    probe_word h σ 60 44 false testShort
      (h.smallWord (a := 8*(696320+3*i)) (d := 8) hi' (j := 1) (by decide) (by omega))
    probe_word h σ 253 45 true testLast
      (h.smallWord (a := 8*(696320+3*i)) (d := 16) hi' (j := 2) (by decide) (by omega))
    exact .nil .same
  · intro x
    exact straightLine (n := 5) h.code h.win rfl
      ⟨congrArg some (shortRemainder x),expect (secRegs w key coins i)⟩
  · exact report h.code h.win rfl h.ptr 169 170 rfl
      (Immediate.add (k := 4*flagIndex w) h.flagFits rfl ⟨rfl,expect σ⟩) rfl rfl
      (fun _ => ⟨rfl,expect (secRegs w key coins i)⟩) rfl

theorem secret1 (h : Ready w P t key coins f) (hi : i+3 < shortCount w) :
    Runs w P t key f 112 (secRegs w key coins i) 126
      ((86,u (result (secret f (i+1))).val)::secRegs w key coins i) blank (missing (secret f (i+1))) := by
  let σ := secRegs w key coins i
  have hi' : i+1 < shortCount w := by omega
  refine Scan.finish (r := 78) (yes := 121) (no := 261) (v := Tape.window f (696320+3*(i+1)) 3) (q := 5) ?_ ?_ ?_
  · probe_word h σ 115 79 false testShort
      (h.smallWord (a := 8*(696320+3*i)) (d := 24) hi' (j := 0) (by decide) (by omega))
    probe_word h σ 118 80 false testShort
      (h.smallWord (a := 8*(696320+3*i)) (d := 32) hi' (j := 1) (by decide) (by omega))
    probe_word h σ 261 81 true testLast
      (h.smallWord (a := 8*(696320+3*i)) (d := 40) hi' (j := 2) (by decide) (by omega))
    exact .nil .same
  · intro x
    exact straightLine (n := 5) h.code h.win rfl
      ⟨congrArg some (shortRemainder x),expect (secRegs w key coins i)⟩
  · exact report h.code h.win rfl h.ptr 173 174 rfl
      (Immediate.add (k := 4*flagIndex w) h.flagFits rfl ⟨rfl,expect σ⟩) rfl rfl
      (fun _ => ⟨rfl,expect (secRegs w key coins i)⟩) rfl

theorem secret2 (h : Ready w P t key coins f) (hi : i+3 < shortCount w) :
    Runs w P t key f 171 (secWindow w key coins i 2 114) 185
      ((124,u (result (secret f (i+2))).val)::secRegs w key coins i) blank (missing (secret f (i+2))) := by
  let σ := secWindow w key coins i 2 114
  have hi' : i+2 < shortCount w := by omega
  refine Scan.finish (r := 116) (yes := 180) (no := 265) (v := Tape.window f (696320+3*(i+2)) 3) (q := 5) ?_ ?_ ?_
  · probe_word h σ 174 117 false testShort
      (h.smallWord (a := 8*(3*(i+2))) (d := 5570560) hi' (j := 0) (by decide) (by omega))
    probe_word h σ 177 118 false testShort
      (h.smallWord (a := 8*(696320+3*(i+2))) (d := 8) hi' (j := 1) (by decide) (by omega))
    probe_word h σ 265 119 true testLast
      (h.smallWord (a := 8*(696320+3*(i+2))) (d := 16) hi' (j := 2) (by decide) (by omega))
    exact .nil .same
  · intro x
    exact straightLine (n := 5) h.code h.win rfl
      ⟨congrArg some (shortRemainder x),expect (secRegs w key coins i)⟩
  · exact report h.code h.win rfl h.ptr 175 176 rfl
      (Immediate.add (k := 4*flagIndex w) h.flagFits rfl ⟨rfl,expect σ⟩) rfl rfl
      (fun _ => ⟨rfl,expect (secRegs w key coins i)⟩) rfl

theorem secret3 (h : Ready w P t key coins f) (hi : i+3 < shortCount w) :
    Runs w P t key f 230 (secWindow w key coins i 3 152) 244
      ((162,u (result (secret f (i+3))).val)::secRegs w key coins i) blank (missing (secret f (i+3))) := by
  let σ := secWindow w key coins i 3 152
  have hi' : i+3 < shortCount w := by omega
  refine Scan.finish (r := 154) (yes := 239) (no := 269) (v := Tape.window f (696320+3*(i+3)) 3) (q := 5) ?_ ?_ ?_
  · probe_word h σ 233 155 false testShort
      (h.smallWord (a := 8*(3*(i+3))) (d := 5570560) hi' (j := 0) (by decide) (by omega))
    probe_word h σ 236 156 false testShort
      (h.smallWord (a := 8*(696320+3*(i+3))) (d := 8) hi' (j := 1) (by decide) (by omega))
    probe_word h σ 269 157 true testLast
      (h.smallWord (a := 8*(696320+3*(i+3))) (d := 16) hi' (j := 2) (by decide) (by omega))
    exact .nil .same
  · intro x
    exact straightLine (n := 5) h.code h.win rfl
      ⟨congrArg some (shortRemainder x),expect (secRegs w key coins i)⟩
  · exact report h.code h.win rfl h.ptr 177 178 rfl
      (Immediate.add (k := 4*flagIndex w) h.flagFits rfl ⟨rfl,expect σ⟩) rfl rfl
      (fun _ => ⟨rfl,expect (secRegs w key coins i)⟩) rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform

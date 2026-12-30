import SigabaNeoStd.Lattices.GPU.Run.Matrix.Boot
import SigabaNeoStd.Lattices.GPU.Run.Matrix.Finish
import SigabaNeoStd.Lattices.GPU.Run.Words

namespace SigabaNeo.Lattices.GPU.Matrix

open PtxSym PtxSym.Grid SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

abbrev Op.arity (m : Op) := m.tableSlot + 1

def sizes (m : Op) (p : Shape) (j : Fin m.arity) :=
  if j.val = m.tableSlot then p.tableWords else p.words

def values (m : Op) (p : Shape) (ins : Fin m.arity → ByteArray) (i : ℕ) : UInt64 :=
  match m with
  | .add => add (p.modulus (ins 2) i) (wordAt (ins 0) i) (wordAt (ins 1) i)
  | .sub => sub (p.modulus (ins 2) i) (wordAt (ins 0) i) (wordAt (ins 1) i)
  | .neg => neg (p.modulus (ins 1) i) (wordAt (ins 0) i)

private theorem lane_active (m : Op) (p : Shape) (hp : ValidShape p)
    (ins : Fin m.arity → ByteArray) {Q : Prog Unit Nat Nat Loc Reg} {WL : Loc → Prop}
    {pA iD oD : UInt64} {inA : Fin m.arity → UInt64} {outA sA : UInt64}
    (X : Context Q WL m.code p.words p.params (sizes m p) ins pA iD oD inA outA sA)
    {i : ℕ} (hi : i < p.words) (s : TState Reg) (h : Abs s 23 (args iD oD i p)) :
    Body Q WL s i p.words (values m p ins i) := by
  let t := Fin.last m.tableSlot
  obtain ⟨u, ru, hu⟩ := load_table X.code h (X.inD t)
  obtain ⟨v, rv, hv⟩ := find_limb (WL := WL) X.code hp hi hu
  obtain ⟨w, rw', hw⟩ := addresses X.code hp hi hv (X.inD 0) X.outD
  have hq := X.rd t (49168 * p.limb i) (by
    have hm : p.limb i < p.limbs := Nat.mod_lt _ hp.limbs_pos
    simp [t, sizes, Shape.tableWords]; omega)
  have hx := X.rd 0 i (by cases m <;> exact hi)
  have ho := X.wr i hi
  have last : active Q WL w i (values m p ins i) := by
    cases m
    · exact finish_add X.code hw (X.inD 1) hx (X.rd 1 i hi) hq ho
    · exact finish_sub X.code hw (X.inD 1) hx (X.rd 1 i hi) hq ho
    · exact finish_neg X.code hw hx hq ho
  obtain ⟨z, rz, hz⟩ := last
  refine ⟨z, ?_, hz⟩
  rw [ite_eq_left hi]
  exact ru.andThen (rv.andThen (rw'.andThen rz))

theorem lanes (m : Op) (p : Shape) (hp : ValidShape p) (ins : Fin m.arity → ByteArray) :
    Elementwise m.code p.words p.params (sizes m p) ins (values m p ins) := by
  intro Q WL pA iD oD inA outA sA X c t hc ht s hs
  obtain ⟨z, pre, hz⟩ := boot X hc ht hs
  exact ⟨z, pre, guard_lane X hp (index64 hc ht) hz (fun hi => lane_active m p hp ins X hi)⟩

theorem terminates (m : Op) (p : Shape) (hp : ValidShape p) (ins : Fin m.arity → ByteArray)
    (hsz : ∀ j, (ins j).size = 8*sizes m p j) :
    Grid.semantics.Terminates m.program (some (config (blocksFor p.words))) p.params m.arity 1 ins
      (fun _ => 8) ByteArray.empty (fun _ => 8*p.words) (fun _ => 8) 0 [] 0
      (fun _ => ofWords p.words (values m p ins)) := by
  obtain ⟨_, _, _, _, _, _, K⟩ := m.kernel
  exact Grid.terminates K m.sregs hp.positive hp.grid p.params (sizes m p) ins hsz
    (values m p ins) _ (ofWords_size _ _) (ofWords_get _ _) (lanes m p hp ins)

end SigabaNeo.Lattices.GPU.Matrix

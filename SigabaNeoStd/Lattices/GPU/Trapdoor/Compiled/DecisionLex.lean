import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionSlack

/-! # Choosing the saturating subtraction by an eight-word comparison -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec


set_option maxRecDepth 40960
set_option maxHeartbeats 6300000


namespace Plan

variable {p : Plan} {d : Data} {heap : List Alloc} {t : Id} {M N : Mem}
  {R W : WriteSet} {i j k x : ℕ} {l : Loc}


def gateSite (p : Plan) : Lex.Site := p.mode.atSite Lex.firstStart Lex.refillStart

theorem gateSite_code (p : Plan) : Lex.Gate p.gateSite p.mode.code := by
  unfold gateSite
  cases p.mode
  · exact Lex.firstStart_code
  · exact Lex.refillStart_code

theorem compareSlack (p : Plan) (heap : List Alloc) (x y : ℕ)
    (lo : p.Holds M 27 8 (p.low x)) (constant : p.Holds M 35 8 256) :
    Moves (p.prog heap) lead p.readSet blank M M (p.slack x y) (p.diff x y) := by
  have eq : p.gateSite.size = 8 := by unfold gateSite;cases p.mode <;> rfl
  have sm := p.room
  have a : 27+p.gateSite.size ≤ p.mode.frameSpace.words := by omega
  have b : 35+p.gateSite.size ≤ p.mode.frameSpace.words := by omega
  have arr := Depot.arrays p.gateSite (p.localMemory heap lead)
    (p:=p.low x) (q:=256) (M:=M) (by rwa [eq]) (by rwa [eq]) a b
    (R:=p.readSet) (fun _ h => .inr (h.elim (fun u => u.whole a) (fun v => v.whole b)))
  intro s hs
  obtain ⟨z,path,fr⟩ := p.gateSite_code.run (N:=M) ((p.device heap).code lead) arr
    (by rw [eq];exact p.low_lt x) (by rw [eq];decide) hs.safe
    (hs.pc.trans (by unfold slack gateSite;cases p.mode <;> rfl))
    (hs.reg _ _ (by
      unfold slack gateSite comparisonRegs upperRegs carryAlong contractWords
      cases p.mode <;> rfl))
    (hs.reg _ _ (by
      unfold slack gateSite comparisonRegs upperRegs carryAlong contractWords
      cases p.mode <;> rfl))
  refine ⟨_,path.path,(Live.refl path.safe).cut (path.line.trans ?_) ?_⟩
  · unfold gateSite
    split <;> cases p.mode <;> rfl
  · have keep : Kept p.gateSite.base s z := fun r hr a ha => (fr r hr).trans ha
    apply hs.save keep
    · unfold gateSite comparisonRegs upperRegs carryAlong contractWords
      cases p.mode <;> rfl
    · unfold slack comparisonRegs upperRegs carryAlong contractWords
      cases p.mode
      · exact kept% 24
      · exact kept% 38
end Plan


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

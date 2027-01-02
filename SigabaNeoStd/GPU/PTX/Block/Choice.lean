import SigabaNeoStd.GPU.PTX.Block.ChoiceGroup
import SigabaNeoStd.GPU.PTX.Block.ChoicePath

/-! From the paths of a lane to its contract under concurrent execution. -/

namespace PtxSym.Block.Choice
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

theorem Path.run {T : Type} {P : Machine T} {t : T} {R W : Loc → Prop} {x : State T}
    {N : Mem} {H : T → Thread → Prop}
    (path : Path P t R x.mem N (H t) (x.thread t) W) (free : ∀ l, W l → ¬R l) :
    Run P (· = t) 0 R W x N H := by
  obtain ⟨k,hk⟩ := path.sound free
  refine ⟨k,fun u eq => (hk u (eq.threads t rfl).symm eq.bytes).map ?_⟩
  intro y hy
  refine ⟨?_,hy.2⟩
  rintro i rfl
  exact hy.1

end PtxSym.Block.Choice

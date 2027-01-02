import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Host
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Prepare
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.RelocateGadget
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.RelocateDraw
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.RelocateProduct

/-! # The functional result is independent of device pointer values -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver

open PtxSym
open PtxSym.Block hiding Span
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled

set_option maxRecDepth 48000
set_option maxHeartbeats 7800000

variable {s : Shape} {u : Buffers}

theorem Key.relocate (h : Setup s .key u) (initial : Bank) (coins : Stream) :
    Key.generate s u initial coins = Key.generate s (pool s .key) initial coins := by
  rcases u with ⟨base,size⟩
  have eq : size = sizes s .key := h.size
  subst size
  rfl

theorem Stage.relocate (h : Setup s .sample u) (q : Stage s) (B : Bank) :
    q.value u B = q.value (pool s .sample) B := by
  let v := pool s .sample
  have eq : u.size = v.size := h.size
  cases q with
  | propose =>
    simp only [value,Sample.propose,Sample.compare_base s u v eq,Sample.white_base s u v eq,
      Multiply.apply_base _ u v eq]
    rcases u with ⟨base,size⟩
    change size = sizes s .sample at eq
    subst size
    rfl
  | refine i =>
    simp only [value,Sample.refineOnce,Sample.compare_base s u v eq,
      Multiply.apply_base _ u v eq]
    rcases u with ⟨base,size⟩
    change size = sizes s .sample at eq
    subst size
    rfl
  | finish =>
    simp only [value,Sample.online,Sample.gadgets_base s u v eq,Multiply.apply_base _ u v eq]
    rcases u with ⟨base,size⟩
    change size = sizes s .sample at eq
    subst size
    rfl

theorem Sampler.relocate (h : Setup s .sample u) (p : Sampler s) :
    p.value u = p.value (pool s .sample) := by
  induction p with
  | done => rfl
  | call q B k ih => rw [value,value,q.relocate h,ih]

end SigabaNeo.Lattices.GPU.Trapdoor.Driver

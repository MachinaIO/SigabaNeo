import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.UniformWindows
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.UniformStores

/-!
# The eight returns to the unrolled coefficient loop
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

theorem mainWrite0 (h : Ready w P t key coins f) (hi : i+3 < 139264) :
    Runs w P t key f 28 (pubWindow key coins i 0 27) 76 (pubRegs key coins i)
      (leftField key (i+0)) (missing (left f (i+0))) := by
  exact Arrives.stores (main0 h hi) (saveMain (pc := 52) (pc' := 76) h i 0 41
    rfl ⟨mainStore h hi 0 (by decide),expect (pubRegs key coins i)⟩ rfl)

theorem mainWrite1 (h : Ready w P t key coins f) (hi : i+3 < 139264) :
    Runs w P t key f 86 (pubWindow key coins i 1 63) 134 (pubRegs key coins i)
      (leftField key (i+1)) (missing (left f (i+1))) := by
  exact Arrives.stores (main1 h hi) (saveMain (pc := 110) (pc' := 134) h i 1 77
    rfl ⟨mainStore h hi 1 (by decide),expect (pubRegs key coins i)⟩ rfl)

theorem mainWrite2 (h : Ready w P t key coins f) (hi : i+3 < 139264) :
    Runs w P t key f 141 (pubWindow key coins i 2 97) 193 (pubRegs key coins i)
      (leftField key (i+2)) (missing (left f (i+2))) := by
  exact Arrives.stores (main2 h hi) (saveMain (pc := 165) (pc' := 193) h i 2 111
    rfl ⟨mainStore h hi 2 (by decide),expect (pubRegs key coins i)⟩ rfl)

theorem mainWrite3 (h : Ready w P t key coins f) (hi : i+3 < 139264) :
    Runs w P t key f 200 (pubWindow key coins i 3 135) 252 (pubRegs key coins i)
      (leftField key (i+3)) (missing (left f (i+3))) := by
  exact Arrives.stores (main3 h hi) (saveMain (pc := 224) (pc' := 252) h i 3 149
    rfl ⟨mainStore h hi 3 (by decide),expect (pubRegs key coins i)⟩ rfl)

theorem secretWrite0 (h : Ready w P t key coins f) (hi : i+3 < shortCount w) :
    Runs w P t key f 54 (secRegs w key coins i) 76 (secRegs w key coins i)
      (secretField w key (i+0)) (missing (secret f (i+0))) := by
  obtain ⟨lo,aux⟩ := secretStore h hi 0 (by decide)
  exact Arrives.stores (secret0 h hi) (saveSecret (pc := 68) h i 0 50 rfl
    ⟨lo,aux,expect (secRegs w key coins i)⟩)

theorem secretWrite1 (h : Ready w P t key coins f) (hi : i+3 < shortCount w) :
    Runs w P t key f 112 (secRegs w key coins i) 134 (secRegs w key coins i)
      (secretField w key (i+1)) (missing (secret f (i+1))) := by
  obtain ⟨lo,aux⟩ := secretStore h hi 1 (by decide)
  exact Arrives.stores (secret1 h hi) (saveSecret (pc := 126) h i 1 86 rfl
    ⟨lo,aux,expect (secRegs w key coins i)⟩)

theorem secretWrite2 (h : Ready w P t key coins f) (hi : i+3 < shortCount w) :
    Runs w P t key f 171 (secWindow w key coins i 2 114) 193 (secRegs w key coins i)
      (secretField w key (i+2)) (missing (secret f (i+2))) := by
  obtain ⟨lo,aux⟩ := secretStore h hi 2 (by decide)
  exact Arrives.stores (secret2 h hi) (saveSecret (pc := 185) h i 2 124 rfl
    ⟨lo,aux,expect (secRegs w key coins i)⟩)

theorem secretWrite3 (h : Ready w P t key coins f) (hi : i+3 < shortCount w) :
    Runs w P t key f 230 (secWindow w key coins i 3 152) 252 (secRegs w key coins i)
      (secretField w key (i+3)) (missing (secret f (i+3))) := by
  obtain ⟨lo,aux⟩ := secretStore h hi 3 (by decide)
  exact Arrives.stores (secret3 h hi) (saveSecret (pc := 244) h i 3 162 rfl
    ⟨lo,aux,expect (secRegs w key coins i)⟩)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform

import SigabaNeoStd.GPU.PTX.Block.Barrier
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttTile
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeNttForward
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeNttInverse

/-!
# One CUDA block per polynomial and per limb, with 8192 shared bytes
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 420000

def launch (polys count packed : ℕ) (heap : List Alloc) : KLaunch :=
  {grid := (1,polys,count), block := (256,1,1), dyn := 8192,
   args := [packed,1,1024,1024,0,0], allocs := heap}

abbrev Id (polys count : ℕ) := Block.Threads (1*polys*count)

def kernel (f : Bool) := if f then ntt_forward_kernel else ntt_inverse_kernel

structure Device {n : ℕ} (P : Machine (Block.Threads n)) (f : Bool) : Prop where
  geom : Geometry P
  code : ∀ t, (P.env t).code = (kernel f).body
  window : ∀ t, (P.env t).window = 0
  shared : ∀ t, Tile (P.env t) t.1.val

theorem shared_array (f : Bool) :
    ((kernel f).vars 8192).vars.filter (·.space == .shared) =
      [⟨symbol,.shared,1024,8192,16,[]⟩] := by
  cases f <;> rfl

theorem device (polys count packed : ℕ) (heap : List Alloc) (f : Bool) :
    Device (n := 1*polys*count) ((launch polys count packed heap).prog (kernel f)) f where
  geom := ⟨fun _ => rfl,fun _ => rfl⟩
  code _ := rfl
  window t := by
    change (launch polys count packed heap).clusters.rank t.1.val * _ = 0
    rw [rank_zero _ rfl,Nat.zero_mul]
  shared t := Shared.only (name := symbol) (c := t.1.val) (base := 1024) (size := 8192)
    (ℓ := launch polys count packed heap) (d := kernel f) (t := t.2.val)
    (shared_array f) rfl (by decide)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt

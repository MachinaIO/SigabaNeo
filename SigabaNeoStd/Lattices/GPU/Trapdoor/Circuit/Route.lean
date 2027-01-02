import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Edit

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Store SigabaNeo.Lattices.GPU.Runtime Runtime.Network PtxSym

variable {u : Buffers} {C : Context} {m w n count : ℕ}

/-- Each row is produced once and then routed by its public destination.
Only the active prefix of a partial block is written. -/
def route (u : Buffers) (w m count : ℕ) (dst : ℕ → Compiled.Span) (len : ℕ → ℕ)
    (x : Frame u C) (rows : ℕ → Word C (8*(w*m))) : Frame u C :=
  x.share (Word.collectBlocks rows count) fun y zs ↦
    let row := fun i ↦ zs.slice (8*(w*m)*i) (8*(w*m))
    freeze u (Write.scatter (wires u y) count fun i ↦
      (List.range (len i)).map fun j ↦
        ⟨(dst i).slot,(dst i).start+w*j,w,lane w (row i) j⟩)

def extracts (w : ℕ) (b : BitVec n) (i : ℕ) := b.toNat/2^(8*w*i)%2^(8*w)

@[simp] theorem ports_extracts (x : Bus C) (r : C.Input) (i : ℕ) (hi : i < n) :
    extracts w ((ports w n x).bits r) i = (x i).read r%2^(8*w) := ports_at x r i hi

theorem route_eq (dst : ℕ → Compiled.Span) (len : ℕ → ℕ) (x : Frame u C)
    (rows : ℕ → Word C (8*(w*m))) (r : C.Input) (data : ℕ → ℕ → ℕ)
    (ok : ∀ i < count, ∀ j < len i, extracts w ((rows i).bits r) j = data i j) :
    view u ((route u w m count dst len x rows).bits r) =
      u.save (Block.Word.scatter (view u (x.bits r)).memory count
        fun i ↦ (dst i).edits w (len i) (data i)) := by
  unfold route
  apply shared _ _ _ _ (fun z ↦ view u z = u.save (Block.Word.scatter
    (view u (x.bits r)).memory count fun i ↦ (dst i).edits w (len i) (data i)))
  intro D s y zs hy hz
  apply save_eq
  apply Write.scatter_eq (by rw [read_wires,hy,observe_memory])
  intro i hi
  rw [List.map_map,Compiled.Span.edits]
  apply List.map_congr_left
  intro j hj
  have row : (zs.slice (8*(w*m)*i) (8*(w*m))).bits s = (rows i).bits r := by
    rw [Word.bits_slice,hz]
    exact Word.blockAt_collect _ _ _ hi
  simp only [Function.comp_apply,Write.edit,Compiled.Span.edit,read_lane,row]
  exact congrArg (fun v ↦ Block.Word.Edit.mk (dst i).slot ((dst i).start+w*j) w v)
    (ok i hi j (List.mem_range.mp hj))

end SigabaNeo.Lattices.GPU.Trapdoor.NAND

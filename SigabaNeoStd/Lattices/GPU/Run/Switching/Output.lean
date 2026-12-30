import SigabaNeoStd.Lattices.GPU.Run.Switching.Strips

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


/-! The final phase changes the tiling of the output allocation.
Non-diagonal tiles finish in place after a complete read of their strip. -/

variable {m : Mode} {p : Param m} {P : Machine (GridId p)} {x : Data} {L : Layout m}
    {t : GridId p} {c : Fin p.grid} {s : Thread} {i j : ℕ}

def fourthRoute (p : Param m) (c : Fin p.grid) :=
  if p.skip c then Route.direct else Route.through .line (strip .line 6 c)

def fourthBegin : Mode → ℕ
  | .up _ => 3180 | .down _ => 3218

def fourthEnd : Mode → ℕ
  | .up _ => 4054 | .down _ => 4378

def pendingOutput (p : Param m) (x : Data) (c i : ℕ) :=
  p.outerView x (Tile.line.word c i)

def outBase (L : Layout m) (p : Param m) (t : GridId p) :=
  address (u (L.outAddrs 0)) (Tile.line.word t.1 t.2)

def part (c : ℕ) := low32 (shl32 (low32 (u c &&& 3)) 11)

theorem outBase_eq (L : Layout m) (t : GridId p) :
    u (L.outAddrs 0) +
      shl64 ((wide (shrw 32 (u t.1) 2) 8192 ||| part t.1) + low32 (u t.2)) 3 =
        outBase L p t := by
  rw [part,part_eq',← part_eq (p.grid32 t.1),line_word (p.grid32 t.1)]
  rfl

theorem loadLast {M : Mem} (D : Device p P x L)
    (data : Contains .line 6 t.1 (p.outerView x) M) (r : Fin 8) :
    Load (P.env t) (inputs (strip .line 6 t.1)) M .generic 8
      (off (outBase L p t) (2048*r.val)).toNat
      (pendingOutput p x t.1 (pid t.2 r)).toNat := by
  rw [outBase,line_offset]
  have hi := pid8_lt t.2 r.isLt
  exact D.readOut t (p.out_lt t.1 .line hi) (data _ hi) (fun _ h => Or.inr ⟨_,hi,h⟩)

theorem saveLast (D : Device p P x L) (M : Mem) (t : GridId p) (r : Fin 8)
    (v : UInt64) (eq : v = p.result x t.1 (pid t.2 r)) :
    Store (P.env t) (record M 6 (p.output x)) .generic 8
      (off (outBase L p t) (2048*r.val)).toNat v.toNat
      (globalCell .line 6 t.1 (pid t.2 r)) := by
  rw [eq,outBase,line_offset]
  have hi := pid8_lt t.2 r.isLt
  have h := D.storeOut t (p.out_lt t.1 .line hi) (recorded M 6 _ (p.output x))
  rw [Param.output,Tile.owner_word _ _ hi,Tile.index_word _ _ hi] at h
  exact h

theorem freeLast (t : GridId p) : ∀ l, inputs (strip .line 6 t.1) l → ¬space "smem" t.1 l :=
  fun _ h sh => h.elim sh.free (fun q => strip.heap q _ sh)

end SigabaNeo.Lattices.GPU.Switching

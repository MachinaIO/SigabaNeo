import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Windows
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Norm
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Identity

/-! # Diagonal correction, norm reduction and status of a prepared key -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver.Key

open PtxSym
open PtxSym.Block hiding Span
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled Area

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000


variable {s : Shape} {u : Buffers} {B : Bank} {k z : ℕ}

def identity (s : Shape) (u : Buffers) (B : Bank) :=
  let a := Bank.array B 6 (s.gram 0) 4
  u.save (Word.paint (Bank.memory B) 6 (s.gram 0) 4 (Identity.diagonal s) (Identity.values s a))

def norm (s : Shape) (u : Buffers) (B : Bank) :=
  let f := Bank.array B 6 (s.gram 0) 4
  let g := Bank.array B 6 (s.gram 1) 4
  let seed := (Bank.word B 6 s.bound 8,Bank.word B 6 s.keyStatus 4)
  let v := Sum.Norm.terms s f g
  u.save (Sum.Norm.record s (Sum.Norm.cap s v seed) (Sum.Norm.image s f g (Bank.memory B)))

theorem identity_run (h : Setup s .key u)
    (fit : (Identity.descriptor s (u.base 6+s.gram 0)).Fits KeyOp.sizes) (B : Bank) :
    Step u KeyOp.artifact (Identity.descriptor s (u.base 6+s.gram 0)) B (identity s u B) := by
  let p := u.base 6+s.gram 0
  have ready := KeyOp.ready fit (h.valid.placed B)
  have eq : u.Initial B (Identity.prog s p (u.heap B)).init :=
    Buffers.initial (ℓ:=Identity.call s p (u.heap B)) rfl _
  have align : p%4 = 0 := by
    have := h.aligned (k:=6) (by decide)
    have := (key_align s 0).2
    unfold p; omega
  have cap : s.keyBytes ≤ u.size 6 := h.keySize.ge
  have run := Identity.run h.shape (u.slot B (k:=6) (by decide)) rfl align cap (h.valid.placed B)
    ready.admitted (Bank.array B 6 (s.gram 0) 4) (fun _ _ => eq.word (k:=6) (by decide) _ _)
  refine Step.of_total ready run ?_
  exact eq.copies.paint

theorem gram_room (h : Setup s .key u) (B : Bank) :
    Sum.Norm.Key s (u.base 6) (u.heap B) := by
  refine ⟨fun z hz => (h.gramWindow hz).region h.valid (by decide) ?_,
    h.keyRegion ?_ (by decide) (by unfold Shape.keyBytes; omega),
    h.keyFlagWindow.region h.valid (by decide) (Nat.mul_one _).le⟩
  · unfold Sum.Norm.span Shape.cells; exact le_of_eq (by ring)
  · unfold Shape.bound; rw [row_eq]; omega

theorem norm_run (h : Setup s .key u)
    (fit : (Sum.Norm.descriptor s (u.base 6)).Fits KeyOp.sizes) (B : Bank) :
    Step u KeyOp.artifact (Sum.Norm.descriptor s (u.base 6)) B (norm s u B) := by
  let P := Sum.Norm.prog s (u.base 6) (u.heap B)
  let f := Bank.array B 6 (s.gram 0) 4
  let g := Bank.array B 6 (s.gram 1) 4
  let seed := (Bank.word B 6 s.bound 8,Bank.word B 6 s.keyStatus 4)
  have ready := KeyOp.ready fit (h.valid.placed B)
  have eq : u.Initial B P.init := Buffers.initial (ℓ:=Sum.Norm.call s (u.base 6) (u.heap B)) rfl _
  have data : Sum.Norm.Data s P.init f g :=
    ⟨fun _ => eq.array (k:=6) (by decide) _ _ _,eq.array (k:=6) (by decide) _ _ _⟩
  have run := Sum.Norm.run (seed:=seed) h.shape (h.valid.placed B) (gram_room h B) ready.admitted
    data (eq.word (k:=6) (by decide) _ _) (eq.word (k:=6) (by decide) _ _)
  let v := Sum.Norm.terms s f g
  let record := fun M => Sum.Norm.record s (Sum.Norm.cap s v seed) (Sum.Norm.image s f g M)
  have copy : Copies (record P.init) (record (Bank.memory B)) := eq.copies.paint.put.put
  exact Step.of_total ready run (copy.left (fun _ _ => rfl))

end SigabaNeo.Lattices.GPU.Trapdoor.Driver.Key

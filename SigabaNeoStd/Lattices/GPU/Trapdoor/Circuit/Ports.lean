import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Network

/-!
# Packed key, target and random tape ports

The key port has exactly the layout produced by the key-generation
network. The target uses 1024 canonical coefficients in natural order.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open SigabaNeo.Fixed.Unsigned (Context Word U64 Flag)
open Cslib Transform PtxSym SigabaNeo.Lattices.Trapdoor.MP12 Profile
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile _root_.Matrix

variable {C : Context} {r : C.Input} {b w : ℕ} {pub : Public w} {t : Secret w}

abbrev KeyPort (C : Context) (w : ℕ) := Word C (keyWidth w).n
abbrev targetWidth : SigabaNeo.Fixed.Width := ⟨32*1024, by decide⟩

def preimageNet (b w : ℕ) (key : KeyPort C w) (target : Tile C)
    (tape : SampleTape C b w) : Word C (1+64*((136+w)*1024)) :=
  let payload := lowPart key
  let x := generate b (highPart payload) (lowPart payload) target tape
  publish (Word.choose (isSet (highPart key) 0) (halt _ false) x)

theorem preimageNet_eq (h : Generated b pub t) {u : Target}
    {key : KeyPort C w} {target : Tile C} (hk : key.bits r = keyBits (some (pub,t)))
    (hu : target.bits r = coefficients u) (v : SampleTape C b w) :
    (preimageNet b w key target v).bits r =
      outputBits (Layout.output h u (Hardware.tapeBytes (v.bits r).toFin)) := by
  rw [keyBits] at hk
  have hp := lowPart_eq hk
  have hs := generate_eq h (highPart_eq hp) (lowPart_eq hp) hu v
  unfold preimageNet
  apply publish_eq
  exact hs.transport (by rw [Word.bits_choose, isSet_eq, highPart_eq hk]; rfl)

theorem preimageNet_failed (b : ℕ) {key : KeyPort C w} (hk : key.bits r = keyBits none)
    (target : Tile C) (v : SampleTape C b w) :
    (preimageNet b w key target v).bits r =
      outputBits (Layout.encode (w := w) none) := by
  rw [keyBits] at hk
  unfold preimageNet
  apply publish_eq
  exact (Represents.failure r _).transport
    (by rw [Word.bits_choose, isSet_eq, highPart_eq hk]; rfl)

end SigabaNeo.Lattices.GPU.Trapdoor.Gates

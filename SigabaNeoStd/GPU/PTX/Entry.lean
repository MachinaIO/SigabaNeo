import SigabaNeoStd.GPU.PTX

/-! PTX entry points with the kernel's original parameter declarations.
The specialized ABI-v1 adapter continues to enforce its six u64 parameters. -/
namespace SigabaNeo.Hardware.PTX
open Lachesis.Front

def decodeEntry (image : Artifact) : Option KDecoded := do
  let text ← String.fromUTF8? image.payload
  (decodeKernelText text (some image.symbol)).toOption

theorem decodeEntry_of_parse {text name : String} {k : KDecoded}
    (ok : decodeKernelText text (some name) = .ok k) :
    decodeEntry ⟨name,text.toUTF8⟩ = some k := by
  have utf : String.fromUTF8? text.toByteArray = some text := by
    unfold String.fromUTF8?
    rw [dite_eq_left text.isValidUTF8]
    rfl
  simp [decodeEntry,utf,ok,Except.toOption]

end SigabaNeo.Hardware.PTX

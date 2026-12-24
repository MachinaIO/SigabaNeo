import SigabaNeoHardware.Equiv
import Elf
import Elf.X86_64

/-!
# ELF64 execution image for SysV kernels

The ABI uses the ELF entry point and program headers. Section headers, symbols
and any bytes outside PT_LOAD are covered by the digest and never mapped.
The Rust loader implements the same restrictions in sigaba-kernel-abi.
-/

namespace SigabaNeo.Hardware.X86

def maxImageBytes : ℕ := 64 * 1024 * 1024

def alignUp (x a : ℕ) : ℕ :=
  if a = 0 then x else ((x + a - 1) / a) * a

/-- Offsets are virtual offsets from the load bias, except entryOffset which
is relative to text. totalSize includes unmapped holes and final page padding. -/
structure X86Program where
  symbol       : String
  entryOffset  : ℕ
  textOffset   : ℕ
  text         : ByteArray
  rodataOffset : ℕ
  rodata       : ByteArray
  totalSize    : ℕ
  hTextAlign   : textOffset ≥ 4096 ∧ textOffset % 4096 = 0
  hEntryBound  : entryOffset < text.size
  hRodataAlign : rodataOffset ≥ alignUp (textOffset + text.size) 4096 ∧ rodataOffset % 4096 = 0
  hTotalEq     : totalSize = alignUp (rodataOffset + rodata.size) 4096
  hTotalBound  : totalSize ≤ maxImageBytes

private def loadable (fileSize minOffset flags : ℕ) (p : Elf.ProgramHeader) : Bool :=
  p.type == Elf.PT_LOAD && p.flags == flags && p.align == 4096 &&
  p.filesz != 0 && p.filesz == p.memsz && p.offset % 4096 == 0 &&
  minOffset ≤ p.offset && p.offset + p.filesz ≤ fileSize &&
  4096 ≤ p.vaddr && p.vaddr % 4096 == 0 && p.vaddr + p.memsz ≤ maxImageBytes

/-- One RX load followed by an optional R load. No interpreter, runtime
relocation processing, zero-fill, or writable/executable page sharing. -/
def decodeImage (art : BackendArtifact) : Option X86Program := do
  guard (art.kind == .x86_64)
  let file := art.payload
  guard (file.size ≤ maxImageBytes)
  let h ← (Elf.fileHeader file).toOption
  guard (h.type == Elf.ET_DYN && h.machine == Elf.EM_X86_64 &&
         h.phoff ≥ Elf.fileHeaderSize && h.phoff % 8 == 0 && (h.phnum == 1 || h.phnum == 2))
  guard (Elf.read? file 6 1 == some 1 && (Elf.read? file 7 1 == some 0 ||
         Elf.read? file 7 1 == some 3) && Elf.read? file 8 1 == some 0 &&
         Elf.read? file 20 4 == some 1 && Elf.read? file 48 4 == some 0 &&
         Elf.read? file 52 2 == some Elf.fileHeaderSize)
  let rx :: rest := Elf.programHeadersOf file h | none
  guard (loadable file.size (h.phoff + h.phnum * Elf.programHeaderSize) (Elf.PF_R + Elf.PF_X) rx)
  guard (rx.vaddr ≤ h.entry)
  let text := file.extract rx.offset (rx.offset + rx.filesz)
  let (ro, rodata) ← match rest with
    | [] => some (alignUp (rx.vaddr + text.size) 4096, ByteArray.empty)
    | [r] => do
      guard (loadable file.size (rx.offset + rx.filesz) Elf.PF_R r)
      some (r.vaddr, file.extract r.offset (r.offset + r.filesz))
    | _ => none
  let size := alignUp (ro + rodata.size) 4096
  if ht : rx.vaddr ≥ 4096 ∧ rx.vaddr % 4096 = 0 then
    if he : h.entry - rx.vaddr < text.size then
      if hr : ro ≥ alignUp (rx.vaddr + text.size) 4096 ∧ ro % 4096 = 0 then
        if hs : size ≤ maxImageBytes then
          some ⟨art.symbol, h.entry - rx.vaddr, rx.vaddr, text, ro, rodata, size, ht, he, hr, rfl, hs⟩
        else none
      else none
    else none
  else none

private def le (width value : ℕ) : ByteArray :=
  ⟨Array.ofFn fun i : Fin width => UInt8.ofNat (value >>> (i.val * 8))⟩

private def loadHeader (flags start size : ℕ) : ByteArray :=
  le 4 Elf.PT_LOAD ++ le 4 flags ++ le 8 start ++ le 8 start ++ le 8 start ++
  le 8 size ++ le 8 size ++ le 8 4096

/-- Small sectionless ELF for proof fixtures. Production artifacts may carry
metadata and may use different file and virtual offsets. -/
def buildImage (text : ByteArray) (rodata : ByteArray := ByteArray.empty)
    (entryOffset : UInt32 := 0) : ByteArray :=
  let ro := alignUp (4096 + text.size) 4096
  let hasData := rodata.size != 0
  let ident : ByteArray := ⟨#[0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
  let header := ident ++ le 2 Elf.ET_DYN ++ le 2 Elf.EM_X86_64 ++ le 4 1 ++
    le 8 (4096 + entryOffset.toNat) ++ le 8 64 ++ le 8 0 ++ le 4 0 ++
    le 2 64 ++ le 2 56 ++ le 2 (if hasData then 2 else 1) ++ le 6 0 ++
    loadHeader (Elf.PF_R + Elf.PF_X) 4096 text.size ++
    (if hasData then loadHeader Elf.PF_R ro rodata.size else ByteArray.empty)
  let file := header ++ ⟨Array.replicate (4096 - header.size) 0⟩ ++ text
  if hasData then file ++ ⟨Array.replicate (ro - file.size) 0⟩ ++ rodata else file

end SigabaNeo.Hardware.X86

import SigabaNeoHardware.Equiv

/-!
# x86-64 Flat Image Format and Stage 1 Relational Semantics (ABI v1)

Defines:
- `SigabaX86Image`: relocation-free, page-separated (`text` RX, `rodata` R) flat binary format
  with 32-byte little-endian header (`magic = "SGBX8601"`, `abi_version = 1`).
- Stage 1 x86-64 instruction decoder covering 64-bit ALU, `mul`/`imul`, shifts/rotates,
  `cmp`/`test`, `jcc`/`setcc`/`cmovcc` over `{CF, ZF, SF, OF}` (excluding parity), `jmp`/`call`/`ret`,
  and `mov`/`movzx`/`movsx`/`lea`/`push`/`pop`.
- Relational execution model `x86Semantics : RelationalSemantics X86Program` enforcing
  SysV AMD64 calling conventions, memory permissions, nondeterministic undefined flags,
  stack framing, and constructive layout existence (`exists_admissible_layout`).
-/

namespace SigabaNeo.Hardware.X86

open SigabaNeo.Hardware
open scoped BigOperators

/-! ### Little-Endian Byte Encoding/Decoding Helpers -/

def readU32LE (b : ByteArray) (off : ℕ) : Option UInt32 :=
  if h : off + 4 ≤ b.data.size then
    let b0 := (b.data[off]'(by omega)).toUInt32
    let b1 := (b.data[off + 1]'(by omega)).toUInt32
    let b2 := (b.data[off + 2]'(by omega)).toUInt32
    let b3 := (b.data[off + 3]'(by omega)).toUInt32
    some (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24))
  else none

def readU64LE (b : ByteArray) (off : ℕ) : Option UInt64 :=
  if h : off + 8 ≤ b.data.size then
    let b0 := (b.data[off]'(by omega)).toUInt64
    let b1 := (b.data[off + 1]'(by omega)).toUInt64
    let b2 := (b.data[off + 2]'(by omega)).toUInt64
    let b3 := (b.data[off + 3]'(by omega)).toUInt64
    let b4 := (b.data[off + 4]'(by omega)).toUInt64
    let b5 := (b.data[off + 5]'(by omega)).toUInt64
    let b6 := (b.data[off + 6]'(by omega)).toUInt64
    let b7 := (b.data[off + 7]'(by omega)).toUInt64
    some (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24) |||
          (b4 <<< 32) ||| (b5 <<< 40) ||| (b6 <<< 48) ||| (b7 <<< 56))
  else none

def writeU32LE (v : UInt32) : ByteArray :=
  ByteArray.mk #[
    (v &&& 0xFF).toUInt8,
    ((v >>> 8) &&& 0xFF).toUInt8,
    ((v >>> 16) &&& 0xFF).toUInt8,
    ((v >>> 24) &&& 0xFF).toUInt8
  ]

def writeU64LE (v : UInt64) : ByteArray :=
  ByteArray.mk #[
    (v &&& 0xFF).toUInt8,
    ((v >>> 8) &&& 0xFF).toUInt8,
    ((v >>> 16) &&& 0xFF).toUInt8,
    ((v >>> 24) &&& 0xFF).toUInt8,
    ((v >>> 32) &&& 0xFF).toUInt8,
    ((v >>> 40) &&& 0xFF).toUInt8,
    ((v >>> 48) &&& 0xFF).toUInt8,
    ((v >>> 56) &&& 0xFF).toUInt8
  ]

def alignUp (x a : ℕ) : ℕ :=
  if a = 0 then x else ((x + a - 1) / a) * a

private theorem alignUp_ge (x a : ℕ) : x ≤ alignUp x a := by
  unfold alignUp
  split_ifs with h
  · omega
  · have ha : 0 < a := Nat.pos_of_ne_zero h
    have hdiv := Nat.div_add_mod (x + a - 1) a
    have hmod := Nat.mod_lt (x + a - 1) ha
    rw [Nat.mul_comm] at hdiv
    omega

private theorem alignUp_le (x a : ℕ) (ha : 0 < a) : alignUp x a ≤ x + a := by
  unfold alignUp
  have hne : a ≠ 0 := Nat.ne_of_gt ha
  simp only [hne, ↓reduceIte]
  have := Nat.div_mul_le_self (x + a - 1) a
  omega

private theorem alignUp_dvd (x a : ℕ) (ha : 0 < a) : alignUp x a % a = 0 := by
  unfold alignUp
  have hne : a ≠ 0 := Nat.ne_of_gt ha
  simp only [hne, ↓reduceIte]
  exact Nat.mul_mod_left _ _

/-! ### Page-Separated Flat Image (`SigabaX86Image`) -/

def imageMagic : ByteArray :=
  ByteArray.mk #[0x53, 0x47, 0x42, 0x58, 0x38, 0x36, 0x30, 0x31] -- "SGBX8601"

def maxImageBytes : ℕ := 64 * 1024 * 1024 -- 64 MiB

/-- Decoded, page-separated x86-64 flat image. -/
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
  hTotalEq     : totalSize = rodataOffset + rodata.size
  hTotalBound  : totalSize ≤ maxImageBytes

/-- Parse and validate a `SigabaX86Image` flat binary from a `BackendArtifact`. -/
def decodeImage (art : BackendArtifact) : Option X86Program :=
  if art.kind ≠ .x86_64 then none
  else
    let p := art.payload
    if hsz : p.size < 32 ∨ p.size > maxImageBytes then none
    else
      if p.extract 0 8 != imageMagic then none
      else
        match readU32LE p 8, readU32LE p 12, readU32LE p 16,
              readU32LE p 20, readU32LE p 24, readU32LE p 28 with
        | some abiVer, some entryOff, some textOff, some textLen, some rodataOff, some rodataLen =>
          let eOff := entryOff.toNat
          let tOff := textOff.toNat
          let tLen := textLen.toNat
          let rOff := rodataOff.toNat
          let rLen := rodataLen.toNat
          if hAbi : abiVer == 1 then
            if hTAlign : tOff ≥ 4096 ∧ tOff % 4096 = 0 then
              if hTLen : 0 < tLen ∧ eOff < tLen then
                if hRAlign : rOff ≥ alignUp (tOff + tLen) 4096 ∧ rOff % 4096 = 0 then
                  if hTotal : p.size = rOff + rLen then
                    let text := p.extract tOff (tOff + tLen)
                    let rodata := p.extract rOff (rOff + rLen)
                    have hTextSz : text.size = tLen := by
                      have hle : tOff + tLen ≤ rOff := by
                        have h1 := alignUp_ge (tOff + tLen) 4096
                        have h2 := hRAlign.1
                        omega
                      simp [text, ByteArray.size_extract]
                      omega
                    have hRodataSz : rodata.size = rLen := by
                      simp [rodata, ByteArray.size_extract]
                      omega
                    some {
                      symbol := art.symbol
                      entryOffset := eOff
                      textOffset := tOff
                      text := text
                      rodataOffset := rOff
                      rodata := rodata
                      totalSize := p.size
                      hTextAlign := hTAlign
                      hEntryBound := by rw [hTextSz]; exact hTLen.2
                      hRodataAlign := by rw [hTextSz]; exact hRAlign
                      hTotalEq := by rw [hRodataSz]; exact hTotal
                      hTotalBound := by omega
                    }
                  else none
                else none
              else none
            else none
          else none
        | _, _, _, _, _, _ => none

/-- Construct a valid `SigabaX86Image` binary from `text` and `rodata` sections. -/
def buildImage (text : ByteArray) (rodata : ByteArray := ByteArray.empty)
    (entryOffset : UInt32 := 0) : ByteArray :=
  let textOffset : ℕ := 4096
  let rodataOffset : ℕ := alignUp (textOffset + text.size) 4096
  let header := imageMagic ++
    writeU32LE 1 ++
    writeU32LE entryOffset ++
    writeU32LE (UInt32.ofNat textOffset) ++
    writeU32LE (UInt32.ofNat text.size) ++
    writeU32LE (UInt32.ofNat rodataOffset) ++
    writeU32LE (UInt32.ofNat rodata.size)
  let pad1 := ByteArray.mk (Array.replicate (textOffset - 32) 0)
  let pad2 := ByteArray.mk (Array.replicate (rodataOffset - (textOffset + text.size)) 0)
  header ++ pad1 ++ text ++ pad2 ++ rodata

/-! ### Registers, Flags, and Condition Codes -/

inductive Reg64 where
  | rax | rcx | rdx | rbx | rsp | rbp | rsi | rdi
  | r8  | r9  | r10 | r11 | r12 | r13 | r14 | r15
  deriving DecidableEq, Repr

def Reg64.fromNat : ℕ → Reg64
  | 0  => .rax | 1  => .rcx | 2  => .rdx | 3  => .rbx
  | 4  => .rsp | 5  => .rbp | 6  => .rsi | 7  => .rdi
  | 8  => .r8  | 9  => .r9  | 10 => .r10 | 11 => .r11
  | 12 => .r12 | 13 => .r13 | 14 => .r14 | _  => .r15

def Reg64.isCalleeSaved : Reg64 → Bool
  | .rbx | .rbp | .r12 | .r13 | .r14 | .r15 => true
  | _ => false

structure RFlags where
  cf : Bool
  zf : Bool
  sf : Bool
  of : Bool
  deriving DecidableEq, Repr

/-- Stage 1 condition codes over `{CF, ZF, SF, OF}` (parity `p`/`np` excluded in Stage 1). -/
inductive Cond where
  | o | no | b | ae | e | ne | be | a | s | ns | l | ge | le | g
  deriving DecidableEq, Repr

def Cond.ofCode : ℕ → Option Cond
  | 0x0 => some .o  | 0x1 => some .no
  | 0x2 => some .b  | 0x3 => some .ae
  | 0x4 => some .e  | 0x5 => some .ne
  | 0x6 => some .be | 0x7 => some .a
  | 0x8 => some .s  | 0x9 => some .ns
  | 0xC => some .l  | 0xD => some .ge
  | 0xE => some .le | 0xF => some .g
  | _   => none -- 0xA (p), 0xB (np) excluded in Stage 1

def Cond.eval (c : Cond) (f : RFlags) : Bool :=
  match c with
  | .o  => f.of
  | .no => !f.of
  | .b  => f.cf
  | .ae => !f.cf
  | .e  => f.zf
  | .ne => !f.zf
  | .be => f.cf || f.zf
  | .a  => !f.cf && !f.zf
  | .s  => f.sf
  | .ns => !f.sf
  | .l  => f.sf != f.of
  | .ge => f.sf == f.of
  | .le => f.zf || (f.sf != f.of)
  | .g  => !f.zf && (f.sf == f.of)

/-- Nondeterministic flag update: `.exact b` pins the flag; `.undef` allows either Bool. -/
inductive FlagVal where
  | exact (b : Bool)
  | undef
  deriving DecidableEq, Repr

structure RFlagsUpdate where
  cf : FlagVal
  zf : FlagVal
  sf : FlagVal
  of : FlagVal
  deriving DecidableEq, Repr

def FlagVal.allows (v : FlagVal) (b : Bool) : Prop :=
  match v with
  | .exact e => b = e
  | .undef   => True

def RFlagsUpdate.allows (u : RFlagsUpdate) (f : RFlags) : Prop :=
  u.cf.allows f.cf ∧ u.zf.allows f.zf ∧ u.sf.allows f.sf ∧ u.of.allows f.of

def RFlagsUpdate.preserve (f : RFlags) : RFlagsUpdate :=
  { cf := .exact f.cf, zf := .exact f.zf, sf := .exact f.sf, of := .exact f.of }

/-! ### Stage 1 Instruction AST and Byte Decoder -/

inductive OpSize where
  | s8 | s16 | s32 | s64
  deriving DecidableEq, Repr

def OpSize.bytes : OpSize → ℕ
  | .s8 => 1 | .s16 => 2 | .s32 => 4 | .s64 => 8

def OpSize.bits : OpSize → ℕ
  | .s8 => 8 | .s16 => 16 | .s32 => 32 | .s64 => 64

structure MemOp where
  base   : Option Reg64
  index  : Option (Reg64 × ℕ)
  disp   : UInt64 -- two's complement signed displacement
  ripRel : Bool := false
  deriving DecidableEq, Repr

inductive Operand where
  | reg (r : Reg64)
  | mem (m : MemOp)
  | imm (v : UInt64)
  deriving DecidableEq, Repr

inductive AluOp where
  | add | or | adc | sbb | and | sub | xor | cmp
  deriving DecidableEq, Repr

def AluOp.ofCode : ℕ → AluOp
  | 0 => .add | 1 => .or  | 2 => .adc | 3 => .sbb
  | 4 => .and | 5 => .sub | 6 => .xor | _ => .cmp

inductive ShiftOp where
  | rol | ror | shl | shr | sar
  deriving DecidableEq, Repr

def ShiftOp.ofCode : ℕ → Option ShiftOp
  | 0 => some .rol | 1 => some .ror | 4 => some .shl | 5 => some .shr | 7 => some .sar
  | _ => none

inductive UnaryOp where
  | not | neg | mul | imul1
  deriving DecidableEq, Repr

inductive X86Instr where
  | nop
  | mov (sz : OpSize) (dst src : Operand)
  | movzx (srcSz dstSz : OpSize) (dst src : Operand)
  | movsx (srcSz dstSz : OpSize) (dst src : Operand)
  | lea (sz : OpSize) (dst : Reg64) (src : MemOp)
  | push (src : Operand)
  | pop (dst : Reg64)
  | alu (op : AluOp) (sz : OpSize) (dst src : Operand)
  | test (sz : OpSize) (lhs rhs : Operand)
  | unary (op : UnaryOp) (sz : OpSize) (opd : Operand)
  | imul2 (sz : OpSize) (dst src : Operand)
  | imul3 (sz : OpSize) (dst src : Operand) (imm : UInt64)
  | shift (op : ShiftOp) (sz : OpSize) (dst : Operand) (count : Option UInt8)
  | jcc (c : Cond) (rel : UInt64)
  | setcc (c : Cond) (dst : Operand)
  | cmovcc (c : Cond) (sz : OpSize) (dst src : Operand)
  | jmpRel (rel : UInt64)
  | jmpInd (target : Operand)
  | callRel (rel : UInt64)
  | callInd (target : Operand)
  | ret
  deriving DecidableEq, Repr

private def sext8 (b : UInt8) : UInt64 :=
  if (b &&& 0x80) != 0 then 0xFFFFFFFFFFFFFF00 ||| b.toUInt64 else b.toUInt64

private def sext32 (w : UInt32) : UInt64 :=
  if (w &&& 0x80000000) != 0 then 0xFFFFFFFF00000000 ||| w.toUInt64 else w.toUInt64

private def byteAt? (code : ByteArray) (off : ℕ) : Option UInt8 :=
  if h : off < code.data.size then some (code.data[off]'h) else none

private structure Rex where
  present : Bool := false
  w : Bool := false
  r : Bool := false
  x : Bool := false
  b : Bool := false

private def regIdx (ext : Bool) (low3 : ℕ) : Reg64 :=
  Reg64.fromNat ((if ext then 8 else 0) + (low3 % 8))

/-- Decode ModR/M (+ optional SIB + displacement) starting at `off`.
    Returns `(regFieldLow3, rmOperand, nextOff)`. -/
private def decodeModRM (code : ByteArray) (rex : Rex) (off : ℕ) :
    Option (ℕ × Operand × ℕ) := do
  let modrm ← byteAt? code off
  let modBits := (modrm.toNat >>> 6) &&& 3
  let regBits := (modrm.toNat >>> 3) &&& 7
  let rmBits  := modrm.toNat &&& 7
  let pos := off + 1
  if modBits == 3 then
    pure (regBits, .reg (regIdx rex.b rmBits), pos)
  else
    let (base, index, pos1, ripRel) ←
      if rmBits == 4 then do
        let sib ← byteAt? code pos
        let scale := 1 <<< ((sib.toNat >>> 6) &&& 3)
        let idxBits := (sib.toNat >>> 3) &&& 7
        let baseBits := sib.toNat &&& 7
        let idxOpt :=
          if !rex.x && idxBits == 4 then none
          else some (regIdx rex.x idxBits, scale)
        if modBits == 0 && baseBits == 5 then
          pure (none, idxOpt, pos + 1, false)
        else
          pure (some (regIdx rex.b baseBits), idxOpt, pos + 1, false)
      else if modBits == 0 && rmBits == 5 then
        pure (none, none, pos, true)
      else
        pure (some (regIdx rex.b rmBits), none, pos, false)
    let (disp, pos2) ←
      if modBits == 0 then
        if ripRel || (rmBits == 4 && base.isNone) then do
          let d32 ← readU32LE code pos1
          pure (sext32 d32, pos1 + 4)
        else
          pure (0, pos1)
      else if modBits == 1 then do
        let d8 ← byteAt? code pos1
        pure (sext8 d8, pos1 + 1)
      else do -- modBits == 2
        let d32 ← readU32LE code pos1
        pure (sext32 d32, pos1 + 4)
    pure (regBits, .mem { base, index, disp, ripRel }, pos2)

/-- Stage 1 x86-64 instruction decoder from `code` at byte offset `off`.
    Returns `(instruction, byteLength)`. -/
def decodeInstr (code : ByteArray) (off : ℕ) : Option (X86Instr × ℕ) := do
  let b0 ← byteAt? code off
  let (rex, pos) :=
    if b0.toNat ≥ 0x40 && b0.toNat ≤ 0x4F then
      let n := b0.toNat
      ({ present := true,
         w := (n &&& 8) != 0,
         r := (n &&& 4) != 0,
         x := (n &&& 2) != 0,
         b := (n &&& 1) != 0 : Rex }, off + 1)
    else ({ : Rex }, off)
  let op ← byteAt? code pos
  let opN := op.toNat
  let p1 := pos + 1
  let sz : OpSize := if rex.w then .s64 else .s32
  -- Without REX, byte registers 4..7 denote AH..BH, outside the low-byte model.
  let lowByte := fun (rm : Operand) => rex.present || match rm with
    | .reg .rsp | .reg .rbp | .reg .rsi | .reg .rdi => false
    | _ => true
  -- Single-byte instructions
  if opN == 0x90 && !rex.b then
    pure (.nop, p1 - off)
  else if opN == 0xC3 then
    pure (.ret, p1 - off)
  else if opN ≥ 0x50 && opN ≤ 0x57 then
    pure (.push (.reg (regIdx rex.b (opN - 0x50))), p1 - off)
  else if opN ≥ 0x58 && opN ≤ 0x5F then
    pure (.pop (regIdx rex.b (opN - 0x58)), p1 - off)
  else if opN == 0xEB then do
    let rel8 ← byteAt? code p1
    pure (.jmpRel (sext8 rel8), (p1 + 1) - off)
  else if opN == 0xE9 then do
    let rel32 ← readU32LE code p1
    pure (.jmpRel (sext32 rel32), (p1 + 4) - off)
  else if opN == 0xE8 then do
    let rel32 ← readU32LE code p1
    pure (.callRel (sext32 rel32), (p1 + 4) - off)
  else if opN ≥ 0x70 && opN ≤ 0x7F then do
    let cond ← Cond.ofCode (opN - 0x70)
    let rel8 ← byteAt? code p1
    pure (.jcc cond (sext8 rel8), (p1 + 1) - off)
  else if opN ≥ 0xB8 && opN ≤ 0xBF then do
    let dst := Operand.reg (regIdx rex.b (opN - 0xB8))
    if rex.w then do
      let imm64 ← readU64LE code p1
      pure (.mov .s64 dst (.imm imm64), (p1 + 8) - off)
    else do
      let imm32 ← readU32LE code p1
      pure (.mov .s32 dst (.imm imm32.toUInt64), (p1 + 4) - off)
  -- Two-byte opcode escape 0x0F
  else if opN == 0x0F then do
    let op2 ← byteAt? code p1
    let op2N := op2.toNat
    let p2 := p1 + 1
    if op2N == 0x1F then do
      let (ext, _, p3) ← decodeModRM code rex p2
      guard (ext == 0)
      pure (.nop, p3 - off)
    else if op2N ≥ 0x80 && op2N ≤ 0x8F then do
      let cond ← Cond.ofCode (op2N - 0x80)
      let rel32 ← readU32LE code p2
      pure (.jcc cond (sext32 rel32), (p2 + 4) - off)
    else if op2N ≥ 0x90 && op2N ≤ 0x9F then do
      let cond ← Cond.ofCode (op2N - 0x90)
      let (_, rm, p3) ← decodeModRM code rex p2
      guard (lowByte rm)
      pure (.setcc cond rm, p3 - off)
    else if op2N ≥ 0x40 && op2N ≤ 0x4F then do
      let cond ← Cond.ofCode (op2N - 0x40)
      let (regBits, rm, p3) ← decodeModRM code rex p2
      pure (.cmovcc cond sz (.reg (regIdx rex.r regBits)) rm, p3 - off)
    else if op2N == 0xAF then do
      let (regBits, rm, p3) ← decodeModRM code rex p2
      pure (.imul2 sz (.reg (regIdx rex.r regBits)) rm, p3 - off)
    else if op2N == 0xB6 then do
      let (regBits, rm, p3) ← decodeModRM code rex p2
      guard (lowByte rm)
      pure (.movzx .s8 sz (.reg (regIdx rex.r regBits)) rm, p3 - off)
    else if op2N == 0xB7 then do
      let (regBits, rm, p3) ← decodeModRM code rex p2
      pure (.movzx .s16 sz (.reg (regIdx rex.r regBits)) rm, p3 - off)
    else if op2N == 0xBE then do
      let (regBits, rm, p3) ← decodeModRM code rex p2
      guard (lowByte rm)
      pure (.movsx .s8 sz (.reg (regIdx rex.r regBits)) rm, p3 - off)
    else if op2N == 0xBF then do
      let (regBits, rm, p3) ← decodeModRM code rex p2
      pure (.movsx .s16 sz (.reg (regIdx rex.r regBits)) rm, p3 - off)
    else none
  -- MOV / LEA / MOVSXD
  else if opN == 0x88 then do
    let (regBits, rm, p2) ← decodeModRM code rex p1
    guard (lowByte rm && (rex.present || regBits < 4))
    pure (.mov .s8 rm (.reg (regIdx rex.r regBits)), p2 - off)
  else if opN == 0x89 then do
    let (regBits, rm, p2) ← decodeModRM code rex p1
    pure (.mov sz rm (.reg (regIdx rex.r regBits)), p2 - off)
  else if opN == 0x8A then do
    let (regBits, rm, p2) ← decodeModRM code rex p1
    guard (lowByte rm && (rex.present || regBits < 4))
    pure (.mov .s8 (.reg (regIdx rex.r regBits)) rm, p2 - off)
  else if opN == 0x8B then do
    let (regBits, rm, p2) ← decodeModRM code rex p1
    pure (.mov sz (.reg (regIdx rex.r regBits)) rm, p2 - off)
  else if opN == 0x8D then do
    let (regBits, rm, p2) ← decodeModRM code rex p1
    match rm with
    | .mem m => pure (.lea sz (regIdx rex.r regBits) m, p2 - off)
    | _ => none
  else if opN == 0x63 && rex.w then do
    let (regBits, rm, p2) ← decodeModRM code rex p1
    pure (.movsx .s32 .s64 (.reg (regIdx rex.r regBits)) rm, p2 - off)
  else if opN == 0xC6 then do
    let (regBits, rm, p2) ← decodeModRM code rex p1
    guard (lowByte rm)
    guard (regBits == 0)
    let imm8 ← byteAt? code p2
    pure (.mov .s8 rm (.imm imm8.toUInt64), (p2 + 1) - off)
  else if opN == 0xC7 then do
    let (regBits, rm, p2) ← decodeModRM code rex p1
    guard (regBits == 0)
    let imm32 ← readU32LE code p2
    pure (.mov sz rm (.imm (sext32 imm32)), (p2 + 4) - off)
  -- TEST
  else if opN == 0x84 then do
    let (regBits, rm, p2) ← decodeModRM code rex p1
    guard (lowByte rm && (rex.present || regBits < 4))
    pure (.test .s8 rm (.reg (regIdx rex.r regBits)), p2 - off)
  else if opN == 0x85 then do
    let (regBits, rm, p2) ← decodeModRM code rex p1
    pure (.test sz rm (.reg (regIdx rex.r regBits)), p2 - off)
  -- IMUL 3-operand
  else if opN == 0x6B then do
    let (regBits, rm, p2) ← decodeModRM code rex p1
    let imm8 ← byteAt? code p2
    pure (.imul3 sz (.reg (regIdx rex.r regBits)) rm (sext8 imm8), (p2 + 1) - off)
  else if opN == 0x69 then do
    let (regBits, rm, p2) ← decodeModRM code rex p1
    let imm32 ← readU32LE code p2
    pure (.imul3 sz (.reg (regIdx rex.r regBits)) rm (sext32 imm32), (p2 + 4) - off)
  -- Group 1 ALU with immediate
  else if opN == 0x80 then do
    let (regBits, rm, p2) ← decodeModRM code rex p1
    guard (lowByte rm)
    let imm8 ← byteAt? code p2
    pure (.alu (AluOp.ofCode regBits) .s8 rm (.imm imm8.toUInt64), (p2 + 1) - off)
  else if opN == 0x81 then do
    let (regBits, rm, p2) ← decodeModRM code rex p1
    let imm32 ← readU32LE code p2
    pure (.alu (AluOp.ofCode regBits) sz rm (.imm (sext32 imm32)), (p2 + 4) - off)
  else if opN == 0x83 then do
    let (regBits, rm, p2) ← decodeModRM code rex p1
    let imm8 ← byteAt? code p2
    pure (.alu (AluOp.ofCode regBits) sz rm (.imm (sext8 imm8)), (p2 + 1) - off)
  -- Group 2 shifts/rotates
  else if opN == 0xC1 then do
    let (regBits, rm, p2) ← decodeModRM code rex p1
    let sop ← ShiftOp.ofCode regBits
    let imm8 ← byteAt? code p2
    pure (.shift sop sz rm (some imm8), (p2 + 1) - off)
  else if opN == 0xD1 then do
    let (regBits, rm, p2) ← decodeModRM code rex p1
    let sop ← ShiftOp.ofCode regBits
    pure (.shift sop sz rm (some 1), p2 - off)
  else if opN == 0xD3 then do
    let (regBits, rm, p2) ← decodeModRM code rex p1
    let sop ← ShiftOp.ofCode regBits
    pure (.shift sop sz rm none, p2 - off)
  -- Group 3: TEST / NOT / NEG / MUL / IMUL
  else if opN == 0xF6 then do
    let (regBits, rm, p2) ← decodeModRM code rex p1
    guard (lowByte rm)
    if regBits == 0 then do
      let imm8 ← byteAt? code p2
      pure (.test .s8 rm (.imm imm8.toUInt64), (p2 + 1) - off)
    else if regBits == 2 then pure (.unary .not .s8 rm, p2 - off)
    else if regBits == 3 then pure (.unary .neg .s8 rm, p2 - off)
    else none
  else if opN == 0xF7 then do
    let (regBits, rm, p2) ← decodeModRM code rex p1
    if regBits == 0 then do
      let imm32 ← readU32LE code p2
      pure (.test sz rm (.imm (sext32 imm32)), (p2 + 4) - off)
    else if regBits == 2 then pure (.unary .not sz rm, p2 - off)
    else if regBits == 3 then pure (.unary .neg sz rm, p2 - off)
    else if regBits == 4 then pure (.unary .mul sz rm, p2 - off)
    else if regBits == 5 then pure (.unary .imul1 sz rm, p2 - off)
    else none
  -- Group 5: indirect CALL / JMP / PUSH
  else if opN == 0xFF then do
    let (regBits, rm, p2) ← decodeModRM code rex p1
    if regBits == 2 then pure (.callInd rm, p2 - off)
    else if regBits == 4 then pure (.jmpInd rm, p2 - off)
    else if regBits == 6 then pure (.push rm, p2 - off)
    else none
  -- Standard 2-operand ALU encodings: 0x00..0x3F
  else if opN < 0x40 then do
    let aluCode := opN >>> 3
    let subCode := opN &&& 7
    let alu := AluOp.ofCode aluCode
    if subCode == 0 then do
      let (regBits, rm, p2) ← decodeModRM code rex p1
      guard (lowByte rm && (rex.present || regBits < 4))
      pure (.alu alu .s8 rm (.reg (regIdx rex.r regBits)), p2 - off)
    else if subCode == 1 then do
      let (regBits, rm, p2) ← decodeModRM code rex p1
      pure (.alu alu sz rm (.reg (regIdx rex.r regBits)), p2 - off)
    else if subCode == 2 then do
      let (regBits, rm, p2) ← decodeModRM code rex p1
      guard (lowByte rm && (rex.present || regBits < 4))
      pure (.alu alu .s8 (.reg (regIdx rex.r regBits)) rm, p2 - off)
    else if subCode == 3 then do
      let (regBits, rm, p2) ← decodeModRM code rex p1
      pure (.alu alu sz (.reg (regIdx rex.r regBits)) rm, p2 - off)
    else if subCode == 4 then do
      let imm8 ← byteAt? code p1
      pure (.alu alu .s8 (.reg .rax) (.imm imm8.toUInt64), (p1 + 1) - off)
    else if subCode == 5 then do
      let imm32 ← readU32LE code p1
      pure (.alu alu sz (.reg .rax) (.imm (sext32 imm32)), (p1 + 4) - off)
    else none
  else none

/-! ### Memory Layout, Permissions, and Constructive Admissibility -/

inductive Perm where
  | none | r | rw | rx
  deriving DecidableEq, Repr

def Perm.canRead : Perm → Bool
  | .r | .rw | .rx => true
  | .none => false

def Perm.canWrite : Perm → Bool
  | .rw => true
  | _ => false

def Perm.canExec : Perm → Bool
  | .rx => true
  | _ => false

/-- Reserve 1 MiB for local stack in every admissible x86-64 execution layout. -/
def stackReserveBytes : ℕ := 1024 * 1024

/-- Address assignment for every region of an ABI v1 x86-64 opcode call. -/
structure X86MemLayout (numIn numOut : ℕ) where
  imageBase       : ℕ
  paramsAddr      : ℕ
  inViewsDescAddr : ℕ
  outViewsDescAddr : ℕ
  inAddrs         : Fin numIn → ℕ
  outAddrs        : Fin numOut → ℕ
  scratchAddr     : ℕ
  coinsAddr       : ℕ
  statusAddr      : ℕ
  stackBase       : ℕ

/-- Two half-open byte intervals `[a, a+la)` and `[b, b+lb)` are disjoint. -/
def DisjointRange (a la b lb : ℕ) : Prop :=
  la = 0 ∨ lb = 0 ∨ a + la ≤ b ∨ b + lb ≤ a

def inRange (addr base len : ℕ) : Prop :=
  base ≤ addr ∧ addr < base + len

/-- Admissibility of a memory layout for an ABI v1 call. -/
structure AdmissibleLayout {numIn numOut : ℕ}
    (prog : X86Program)
    (paramCount : ℕ)
    (inSizes : Fin numIn → ℕ)
    (inAligns : Fin numIn → ℕ)
    (outSizes : Fin numOut → ℕ)
    (outAligns : Fin numOut → ℕ)
    (scratchBytes coinBytes : ℕ)
    (allowedAliases : List (Fin numIn × Fin numOut))
    (L : X86MemLayout numIn numOut) : Prop where
  -- Canonical user-space bounds and alignments
  image_lo       : 4096 ≤ L.imageBase
  image_hi       : L.imageBase + prog.totalSize < 2 ^ 47
  image_align    : L.imageBase % 4096 = 0
  params_lo      : 4096 ≤ L.paramsAddr
  params_hi      : L.paramsAddr + paramCount * 8 < 2 ^ 47
  params_align   : L.paramsAddr % 8 = 0
  inDesc_lo      : 4096 ≤ L.inViewsDescAddr
  inDesc_hi      : L.inViewsDescAddr + numIn * 16 < 2 ^ 47
  inDesc_align   : L.inViewsDescAddr % 8 = 0
  outDesc_lo     : 4096 ≤ L.outViewsDescAddr
  outDesc_hi     : L.outViewsDescAddr + numOut * 16 < 2 ^ 47
  outDesc_align  : L.outViewsDescAddr % 8 = 0
  in_bounds      : ∀ i, 4096 ≤ L.inAddrs i ∧ L.inAddrs i + inSizes i < 2 ^ 47 ∧ L.inAddrs i % inAligns i = 0
  out_bounds     : ∀ j, 4096 ≤ L.outAddrs j ∧ L.outAddrs j + outSizes j < 2 ^ 47 ∧ L.outAddrs j % outAligns j = 0
  scratch_lo     : 4096 ≤ L.scratchAddr
  scratch_hi     : L.scratchAddr + scratchBytes < 2 ^ 47
  scratch_align  : L.scratchAddr % 16 = 0
  coins_lo       : (coinBytes = 0 ∧ L.coinsAddr = 0) ∨ 4096 ≤ L.coinsAddr
  coins_hi       : L.coinsAddr + coinBytes < 2 ^ 47
  coins_align    : L.coinsAddr % 8 = 0
  status_lo      : 4096 ≤ L.statusAddr
  status_hi      : L.statusAddr + 4 < 2 ^ 47
  status_align   : L.statusAddr % 4 = 0
  stack_lo       : 4096 ≤ L.stackBase
  stack_hi       : L.stackBase + stackReserveBytes < 2 ^ 47
  stack_align    : L.stackBase % 16 = 0
  -- Pairwise disjointness of fixed system regions
  sys_disjoint :
    let fixed : List (ℕ × ℕ) := [
      (L.imageBase, prog.totalSize),
      (L.paramsAddr, paramCount * 8),
      (L.inViewsDescAddr, numIn * 16),
      (L.outViewsDescAddr, numOut * 16),
      (L.scratchAddr, scratchBytes),
      (L.coinsAddr, coinBytes),
      (L.statusAddr, 4),
      (L.stackBase, stackReserveBytes)
    ]
    (∀ a b, a < fixed.length → b < fixed.length → a ≠ b →
      DisjointRange (fixed[a]!).1 (fixed[a]!).2 (fixed[b]!).1 (fixed[b]!).2) ∧
    (∀ i, ∀ r ∈ fixed, DisjointRange (L.inAddrs i) (inSizes i) r.1 r.2) ∧
    (∀ j, ∀ r ∈ fixed, DisjointRange (L.outAddrs j) (outSizes j) r.1 r.2)
  -- Distinct outputs are always pairwise disjoint
  out_disjoint : ∀ j₁ j₂ : Fin numOut, j₁ ≠ j₂ →
    DisjointRange (L.outAddrs j₁) (outSizes j₁) (L.outAddrs j₂) (outSizes j₂)
  -- Inputs vs outputs: either disjoint, or exact allowed alias
  in_out_alias : ∀ (i : Fin numIn) (j : Fin numOut),
    DisjointRange (L.inAddrs i) (inSizes i) (L.outAddrs j) (outSizes j) ∨
    ((i, j) ∈ allowedAliases ∧ L.inAddrs i = L.outAddrs j ∧ inSizes i = outSizes j)

/-- Sequentially place `n` disjoint aligned buffers starting from `base`. -/
private def placeSeq (base : ℕ) : (n : ℕ) → (Fin n → ℕ) → (Fin n → ℕ) → (Fin n → ℕ) × ℕ
  | 0, _, _ => (Fin.elim0, base)
  | n + 1, sz, al =>
    let a0 := alignUp base (al 0)
    let next := a0 + sz 0
    let (rest, endAddr) := placeSeq next n (fun i => sz i.succ) (fun i => al i.succ)
    (Fin.cases a0 rest, endAddr)

private theorem placeSeq_spec (base : ℕ) :
    ∀ (n : ℕ) (sz al : Fin n → ℕ),
      (∀ i, 0 < al i) →
      let res := placeSeq base n sz al
      base ≤ res.2 ∧
      res.2 ≤ base + ∑ i : Fin n, (sz i + al i) ∧
      (∀ i, base ≤ res.1 i ∧ res.1 i + sz i ≤ res.2 ∧ res.1 i % al i = 0) ∧
      (∀ i j, i ≠ j → DisjointRange (res.1 i) (sz i) (res.1 j) (sz j))
  | 0, _, _, _ => by
    refine ⟨le_rfl, by simp [placeSeq], fun i => i.elim0, fun i => i.elim0⟩
  | n + 1, sz, al, hal => by
    have ih := placeSeq_spec (alignUp base (al 0) + sz 0) n
      (fun i => sz i.succ) (fun i => al i.succ) (fun i => hal i.succ)
    rcases ih with ⟨hge, hle, hbounds, hdisj⟩
    have ha0_ge : base ≤ alignUp base (al 0) := alignUp_ge base (al 0)
    have ha0_le : alignUp base (al 0) ≤ base + al 0 := alignUp_le base (al 0) (hal 0)
    have ha0_mod : alignUp base (al 0) % al 0 = 0 := alignUp_dvd base (al 0) (hal 0)
    simp only [placeSeq]
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_succ]
      omega
    · intro i
      refine Fin.cases ?_ ?_ i
      · simp only [Fin.cases_zero]
        exact ⟨ha0_ge, by omega, ha0_mod⟩
      · intro k
        simp only [Fin.cases_succ]
        have hk := hbounds k
        exact ⟨by omega, hk.2.1, hk.2.2⟩
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ k =>
          simp only [Fin.cases_zero, Fin.cases_succ]
          have hk := hbounds k
          exact Or.inr (Or.inr (Or.inl (by omega)))
      | succ k =>
        induction j using Fin.cases with
        | zero =>
          simp only [Fin.cases_zero, Fin.cases_succ]
          have hk := hbounds k
          exact Or.inr (Or.inr (Or.inr (by omega)))
        | succ m =>
          simp only [Fin.cases_succ]
          have hkm : k ≠ m := fun h => hij (by rw [h])
          exact hdisj k m hkm

/-- Constructive non-vacuity lemma: every `AbiLayout` satisfying `aligns_valid` and
    `footprint_fits` admits at least one concrete `X86MemLayout` satisfying `AdmissibleLayout`. -/
theorem exists_admissible_layout {In Out : Type}
    (prog : X86Program) (abi : AbiLayout In Out) :
    ∃ L : X86MemLayout abi.numInputs abi.numOutputs,
      AdmissibleLayout prog abi.paramCount abi.inSizes abi.inAligns
        abi.outSizes abi.outAligns abi.scratchBytes abi.coinBytes abi.allowedAliases L := by
  set b0 := 4096 -- imageBase (4096-aligned)
  set b1 := alignUp (b0 + prog.totalSize) 8 -- paramsAddr
  set b2 := alignUp (b1 + abi.paramCount * 8) 8 -- inViewsDescAddr
  set b3 := alignUp (b2 + abi.numInputs * 16) 8 -- outViewsDescAddr
  set b4 := alignUp (b3 + abi.numOutputs * 16) 16 -- scratchAddr
  set b5 := alignUp (b4 + abi.scratchBytes) 8 -- coinsAddr
  set b6 := alignUp (b5 + abi.coinBytes) 4 -- statusAddr
  set b7 := alignUp (b6 + 4) 16 -- stackBase
  set b8 := b7 + stackReserveBytes
  set inPlaced := placeSeq b8 abi.numInputs abi.inSizes abi.inAligns
  set b9 := inPlaced.2
  set outPlaced := placeSeq b9 abi.numOutputs abi.outSizes abi.outAligns
  set b10 := outPlaced.2
  have hInPos : ∀ i, 0 < abi.inAligns i := fun i => by have := (abi.aligns_valid.1 i).1; omega
  have hOutPos : ∀ j, 0 < abi.outAligns j := fun j => by have := (abi.aligns_valid.2 j).1; omega
  have hInSpec := placeSeq_spec b8 abi.numInputs abi.inSizes abi.inAligns hInPos
  have hOutSpec := placeSeq_spec b9 abi.numOutputs abi.outSizes abi.outAligns hOutPos
  change b8 ≤ b9 ∧ b9 ≤ b8 + ∑ i, (abi.inSizes i + abi.inAligns i) ∧
    (∀ i, b8 ≤ inPlaced.1 i ∧ inPlaced.1 i + abi.inSizes i ≤ b9 ∧ inPlaced.1 i % abi.inAligns i = 0) ∧
    (∀ i j, i ≠ j → DisjointRange (inPlaced.1 i) (abi.inSizes i) (inPlaced.1 j) (abi.inSizes j)) at hInSpec
  change b9 ≤ b10 ∧ b10 ≤ b9 + ∑ j, (abi.outSizes j + abi.outAligns j) ∧
    (∀ j, b9 ≤ outPlaced.1 j ∧ outPlaced.1 j + abi.outSizes j ≤ b10 ∧ outPlaced.1 j % abi.outAligns j = 0) ∧
    (∀ i j, i ≠ j → DisjointRange (outPlaced.1 i) (abi.outSizes i) (outPlaced.1 j) (abi.outSizes j)) at hOutSpec
  have h1_ge : b0 + prog.totalSize ≤ b1 := alignUp_ge _ 8
  have h1_le : b1 ≤ b0 + prog.totalSize + 8 := alignUp_le _ 8 (by decide)
  have h2_ge : b1 + abi.paramCount * 8 ≤ b2 := alignUp_ge _ 8
  have h2_le : b2 ≤ b1 + abi.paramCount * 8 + 8 := alignUp_le _ 8 (by decide)
  have h3_ge : b2 + abi.numInputs * 16 ≤ b3 := alignUp_ge _ 8
  have h3_le : b3 ≤ b2 + abi.numInputs * 16 + 8 := alignUp_le _ 8 (by decide)
  have h4_ge : b3 + abi.numOutputs * 16 ≤ b4 := alignUp_ge _ 16
  have h4_le : b4 ≤ b3 + abi.numOutputs * 16 + 16 := alignUp_le _ 16 (by decide)
  have h5_ge : b4 + abi.scratchBytes ≤ b5 := alignUp_ge _ 8
  have h5_le : b5 ≤ b4 + abi.scratchBytes + 8 := alignUp_le _ 8 (by decide)
  have h6_ge : b5 + abi.coinBytes ≤ b6 := alignUp_ge _ 4
  have h6_le : b6 ≤ b5 + abi.coinBytes + 4 := alignUp_le _ 4 (by decide)
  have h7_ge : b6 + 4 ≤ b7 := alignUp_ge _ 16
  have h7_le : b7 ≤ b6 + 4 + 16 := alignUp_le _ 16 (by decide)
  have hB8LeB9 : b8 ≤ b9 := hInSpec.1
  have hB9LeB10 : b9 ≤ b10 := hOutSpec.1
  have hTotalMax : b10 < 2 ^ 47 := by
    have hfp := abi.footprint_fits
    have hprog := prog.hTotalBound
    have hInEnd : b9 ≤ b8 + ∑ i, (abi.inSizes i + abi.inAligns i) := hInSpec.2.1
    have hOutEnd : b10 ≤ b9 + ∑ j, (abi.outSizes j + abi.outAligns j) := hOutSpec.2.1
    have hMax : maxImageBytes = 64 * 1024 * 1024 := rfl
    have hStack : stackReserveBytes = 1024 * 1024 := rfl
    have hMul : (abi.numInputs + abi.numOutputs) * 16 = abi.numInputs * 16 + abi.numOutputs * 16 :=
      Nat.add_mul _ _ _
    omega
  refine ⟨{
    imageBase := b0, paramsAddr := b1, inViewsDescAddr := b2, outViewsDescAddr := b3,
    inAddrs := inPlaced.1, outAddrs := outPlaced.1, scratchAddr := b4, coinsAddr := b5,
    statusAddr := b6, stackBase := b7
  }, ?_⟩
  refine {
    image_lo := le_rfl
    image_hi := by dsimp; omega
    image_align := by dsimp [b0]
    params_lo := by dsimp; omega
    params_hi := by dsimp; omega
    params_align := alignUp_dvd _ 8 (by decide)
    inDesc_lo := by dsimp; omega
    inDesc_hi := by dsimp; omega
    inDesc_align := alignUp_dvd _ 8 (by decide)
    outDesc_lo := by dsimp; omega
    outDesc_hi := by dsimp; omega
    outDesc_align := alignUp_dvd _ 8 (by decide)
    in_bounds := fun i => by
      have hi := hInSpec.2.2.1 i
      exact ⟨by dsimp; omega, by dsimp; omega, hi.2.2⟩
    out_bounds := fun j => by
      have hj := hOutSpec.2.2.1 j
      exact ⟨by dsimp; omega, by dsimp; omega, hj.2.2⟩
    scratch_lo := by dsimp; omega
    scratch_hi := by dsimp; omega
    scratch_align := alignUp_dvd _ 16 (by decide)
    coins_lo := Or.inr (by dsimp; omega)
    coins_hi := by dsimp; omega
    coins_align := alignUp_dvd _ 8 (by decide)
    status_lo := by dsimp; omega
    status_hi := by dsimp; omega
    status_align := alignUp_dvd _ 4 (by decide)
    stack_lo := by dsimp; omega
    stack_hi := by dsimp; omega
    stack_align := alignUp_dvd _ 16 (by decide)
    sys_disjoint := by
      refine ⟨?_, ?_, ?_⟩
      · intro a b ha hb hne
        have ha8 : a < 8 := ha
        have hb8 : b < 8 := hb
        interval_cases a <;> interval_cases b <;>
          first
          | exact absurd rfl hne
          | exact Or.inr (Or.inr (Or.inl (by simp; omega)))
          | exact Or.inr (Or.inr (Or.inr (by simp; omega)))
      · intro i r hr
        have hi := hInSpec.2.2.1 i
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact Or.inr (Or.inr (Or.inr (by dsimp; omega)))
      · intro j r hr
        have hj := hOutSpec.2.2.1 j
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact Or.inr (Or.inr (Or.inr (by dsimp; omega)))
    out_disjoint := hOutSpec.2.2.2
    in_out_alias := fun i j => by
      have hi := hInSpec.2.2.1 i
      have hj := hOutSpec.2.2.1 j
      exact Or.inl (Or.inr (Or.inr (Or.inl (by dsimp; omega))))
  }

/-! ### Relational Execution Semantics -/

structure X86State where
  regs  : Reg64 → UInt64
  rip   : UInt64
  flags : RFlags
  mem   : UInt64 → UInt8

def readMemLE (mem : UInt64 → UInt8) (addr : UInt64) : ℕ → UInt64
  | 0 => 0
  | n + 1 =>
    (mem addr).toUInt64 ||| ((readMemLE mem (addr + 1) n) <<< 8)

def writeMemLE (mem : UInt64 → UInt8) (addr val : UInt64) : ℕ → (UInt64 → UInt8)
  | 0 => mem
  | n + 1 =>
    let mem' := fun a => if a == addr then (val &&& 0xFF).toUInt8 else mem a
    writeMemLE mem' (addr + 1) (val >>> 8) n

def readMemBytes (mem : UInt64 → UInt8) (addr : UInt64) (len : ℕ) : ByteArray :=
  ByteArray.mk (Array.ofFn fun i : Fin len => mem (addr + UInt64.ofNat i.val))

/-- Permission predicate for every byte address in an admissible layout. -/
def isWritableAddr {numIn numOut : ℕ}
    (outSizes : Fin numOut → ℕ) (scratchBytes : ℕ)
    (L : X86MemLayout numIn numOut) (a : ℕ) : Prop :=
  (∃ j : Fin numOut, inRange a (L.outAddrs j) (outSizes j)) ∨
  inRange a L.scratchAddr scratchBytes ∨
  inRange a L.statusAddr 4 ∨
  inRange a L.stackBase stackReserveBytes

def isExecAddr {numIn numOut : ℕ} (prog : X86Program)
    (L : X86MemLayout numIn numOut) (a : ℕ) : Prop :=
  inRange a (L.imageBase + prog.textOffset) prog.text.size

def isReadableAddr {numIn numOut : ℕ} (prog : X86Program)
    (paramCount : ℕ) (inSizes : Fin numIn → ℕ) (outSizes : Fin numOut → ℕ)
    (scratchBytes coinBytes : ℕ) (L : X86MemLayout numIn numOut) (a : ℕ) : Prop :=
  isWritableAddr outSizes scratchBytes L a ∨
  isExecAddr prog L a ∨
  inRange a (L.imageBase + prog.rodataOffset) prog.rodata.size ∨
  inRange a L.paramsAddr (paramCount * 8) ∨
  inRange a L.inViewsDescAddr (numIn * 16) ∨
  inRange a L.outViewsDescAddr (numOut * 16) ∨
  inRange a L.coinsAddr coinBytes ∨
  (∃ i : Fin numIn, inRange a (L.inAddrs i) (inSizes i))

def canReadRange {numIn numOut : ℕ} (prog : X86Program)
    (paramCount : ℕ) (inSizes : Fin numIn → ℕ) (outSizes : Fin numOut → ℕ)
    (scratchBytes coinBytes : ℕ) (L : X86MemLayout numIn numOut)
    (addr : UInt64) (n : ℕ) : Prop :=
  ∀ k < n, isReadableAddr prog paramCount inSizes outSizes scratchBytes coinBytes L (addr.toNat + k)

def canWriteRange {numIn numOut : ℕ}
    (outSizes : Fin numOut → ℕ) (scratchBytes : ℕ) (L : X86MemLayout numIn numOut)
    (addr : UInt64) (n : ℕ) : Prop :=
  ∀ k < n, isWritableAddr outSizes scratchBytes L (addr.toNat + k)

def evalMemAddr (s : X86State) (nextRip : UInt64) (m : MemOp) : UInt64 :=
  let b := if m.ripRel then nextRip else match m.base with | some r => s.regs r | none => 0
  let i := match m.index with | some (r, sc) => s.regs r * UInt64.ofNat sc | none => 0
  b + i + m.disp

def maskSize (sz : OpSize) (v : UInt64) : UInt64 :=
  match sz with
  | .s8  => v &&& 0xFF
  | .s16 => v &&& 0xFFFF
  | .s32 => v &&& 0xFFFFFFFF
  | .s64 => v

def signBit (sz : OpSize) (v : UInt64) : Bool :=
  match sz with
  | .s8  => (v &&& 0x80) != 0
  | .s16 => (v &&& 0x8000) != 0
  | .s32 => (v &&& 0x80000000) != 0
  | .s64 => (v &&& 0x8000000000000000) != 0

def signExtend (srcSz dstSz : OpSize) (v : UInt64) : UInt64 :=
  let m := maskSize srcSz v
  let extended :=
    if signBit srcSz m then
      match srcSz with
      | .s8  => m ||| 0xFFFFFFFFFFFFFF00
      | .s16 => m ||| 0xFFFFFFFFFFFF0000
      | .s32 => m ||| 0xFFFFFFFF00000000
      | .s64 => m
    else m
  maskSize dstSz extended

def updateReg (regs : Reg64 → UInt64) (sz : OpSize) (r : Reg64) (v : UInt64) : Reg64 → UInt64 :=
  fun r' =>
    if r' == r then
      match sz with
      | .s8  => (regs r &&& 0xFFFFFFFFFFFFFF00) ||| (v &&& 0xFF)
      | .s16 => (regs r &&& 0xFFFFFFFFFFFF0000) ||| (v &&& 0xFFFF)
      | .s32 => v &&& 0xFFFFFFFF -- 32-bit register writes zero-extend to 64 bits
      | .s64 => v
    else regs r'

def computeAlu (op : AluOp) (sz : OpSize) (a b : UInt64) (cfIn : Bool) : UInt64 × RFlagsUpdate :=
  let bits := sz.bits
  let modN := 2 ^ bits
  let ma := (maskSize sz a).toNat
  let mb := (maskSize sz b).toNat
  let cin : ℕ := if cfIn then 1 else 0
  match op with
  | .add =>
    let sum := ma + mb
    let res := maskSize sz (UInt64.ofNat sum)
    let sa := signBit sz a; let sb := signBit sz b; let sr := signBit sz res
    (res, { cf := .exact (sum ≥ modN), zf := .exact (res == 0), sf := .exact sr,
            of := .exact (sa == sb && sr != sa) })
  | .adc =>
    let sum := ma + mb + cin
    let res := maskSize sz (UInt64.ofNat sum)
    let sa := signBit sz a; let sb := signBit sz b; let sr := signBit sz res
    (res, { cf := .exact (sum ≥ modN), zf := .exact (res == 0), sf := .exact sr,
            of := .exact (sa == sb && sr != sa) })
  | .sub | .cmp =>
    let diff := (ma + modN - mb) % modN
    let res := maskSize sz (UInt64.ofNat diff)
    let sa := signBit sz a; let sb := signBit sz b; let sr := signBit sz res
    (res, { cf := .exact (ma < mb), zf := .exact (res == 0), sf := .exact sr,
            of := .exact (sa != sb && sr != sa) })
  | .sbb =>
    let diff := (ma + 2 * modN - (mb + cin)) % modN
    let res := maskSize sz (UInt64.ofNat diff)
    let sa := signBit sz a; let sb := signBit sz b; let sr := signBit sz res
    (res, { cf := .exact (ma < mb + cin), zf := .exact (res == 0), sf := .exact sr,
            of := .exact (sa != sb && sr != sa) })
  | .and =>
    let res := maskSize sz (a &&& b)
    (res, { cf := .exact false, zf := .exact (res == 0), sf := .exact (signBit sz res), of := .exact false })
  | .or =>
    let res := maskSize sz (a ||| b)
    (res, { cf := .exact false, zf := .exact (res == 0), sf := .exact (signBit sz res), of := .exact false })
  | .xor =>
    let res := maskSize sz (a ^^^ b)
    (res, { cf := .exact false, zf := .exact (res == 0), sf := .exact (signBit sz res), of := .exact false })

def computeShift (op : ShiftOp) (sz : OpSize) (val : UInt64) (rawCount : UInt8) (f : RFlags) :
    UInt64 × RFlagsUpdate :=
  let mask : ℕ := if sz == .s64 then 63 else 31
  let cnt := rawCount.toNat &&& mask
  let bits := sz.bits
  let v := maskSize sz val
  if cnt == 0 then
    (v, RFlagsUpdate.preserve f)
  else
    match op with
    | .shl =>
      let res := maskSize sz (UInt64.ofNat (v.toNat <<< cnt))
      let lastBit := if cnt ≤ bits then ((v.toNat >>> (bits - cnt)) &&& 1) == 1 else false
      let cf := if cnt ≤ bits then FlagVal.exact lastBit else .undef
      let of := if cnt == 1 then FlagVal.exact (signBit sz res != lastBit) else .undef
      (res, { cf, zf := .exact (res == 0), sf := .exact (signBit sz res), of })
    | .shr =>
      let res := maskSize sz (UInt64.ofNat (v.toNat >>> cnt))
      let lastBit := if cnt ≤ bits then ((v.toNat >>> (cnt - 1)) &&& 1) == 1 else false
      let cf := if cnt ≤ bits then FlagVal.exact lastBit else .undef
      let of := if cnt == 1 then FlagVal.exact (signBit sz v) else .undef
      (res, { cf, zf := .exact (res == 0), sf := .exact (signBit sz res), of })
    | .sar =>
      let neg := signBit sz v
      let shifted := v.toNat >>> cnt
      let fill := if neg then ((2 ^ bits - 1) - (if cnt < bits then 2 ^ (bits - cnt) - 1 else 0)) else 0
      let res := maskSize sz (UInt64.ofNat (shifted ||| fill))
      let lastBit := if cnt ≤ bits then ((v.toNat >>> (cnt - 1)) &&& 1) == 1 else neg
      let cf := if cnt ≤ bits then FlagVal.exact lastBit else .undef
      let of := if cnt == 1 then FlagVal.exact false else .undef
      (res, { cf, zf := .exact (res == 0), sf := .exact (signBit sz res), of })
    | .rol =>
      let rcnt := cnt % bits
      let res :=
        if rcnt == 0 then v
        else maskSize sz (UInt64.ofNat ((v.toNat <<< rcnt) ||| (v.toNat >>> (bits - rcnt))))
      let lsb := (res.toNat &&& 1) == 1
      let of := if cnt == 1 then FlagVal.exact (signBit sz res != lsb) else .undef
      (res, { cf := .exact lsb, zf := .exact f.zf, sf := .exact f.sf, of })
    | .ror =>
      let rcnt := cnt % bits
      let res :=
        if rcnt == 0 then v
        else maskSize sz (UInt64.ofNat ((v.toNat >>> rcnt) ||| (v.toNat <<< (bits - rcnt))))
      let msb := signBit sz res
      let msb1 := ((res.toNat >>> (bits - 2)) &&& 1) == 1
      let of := if cnt == 1 then FlagVal.exact (msb != msb1) else .undef
      (res, { cf := .exact msb, zf := .exact f.zf, sf := .exact f.sf, of })

/-- Read operand value with memory permission check. -/
def readOperand {numIn numOut : ℕ} (prog : X86Program)
    (paramCount : ℕ) (inSizes : Fin numIn → ℕ) (outSizes : Fin numOut → ℕ)
    (scratchBytes coinBytes : ℕ) (L : X86MemLayout numIn numOut)
    (s : X86State) (nextRip : UInt64) (sz : OpSize) (opd : Operand) (val : UInt64) : Prop :=
  match opd with
  | .reg r => val = maskSize sz (s.regs r)
  | .imm v => val = maskSize sz v
  | .mem m =>
    let addr := evalMemAddr s nextRip m
    canReadRange prog paramCount inSizes outSizes scratchBytes coinBytes L addr sz.bytes ∧
    val = readMemLE s.mem addr sz.bytes

/-- Write operand value with memory permission check. -/
def writeOperand {numIn numOut : ℕ}
    (outSizes : Fin numOut → ℕ) (scratchBytes : ℕ) (L : X86MemLayout numIn numOut)
    (s : X86State) (nextRip : UInt64) (sz : OpSize) (opd : Operand) (val : UInt64)
    (regs' : Reg64 → UInt64) (mem' : UInt64 → UInt8) : Prop :=
  match opd with
  | .reg r => regs' = updateReg s.regs sz r val ∧ mem' = s.mem
  | .mem m =>
    let addr := evalMemAddr s nextRip m
    canWriteRange outSizes scratchBytes L addr sz.bytes ∧
    regs' = s.regs ∧ mem' = writeMemLE s.mem addr val sz.bytes
  | .imm _ => False

/-- Single-step relational semantics for Stage 1 x86-64 instructions. -/
def X86Step {numIn numOut : ℕ} (prog : X86Program)
    (paramCount : ℕ) (inSizes : Fin numIn → ℕ) (outSizes : Fin numOut → ℕ)
    (scratchBytes coinBytes : ℕ) (L : X86MemLayout numIn numOut)
    (s s' : X86State) : Prop :=
  inRange (s.regs .rsp).toNat L.stackBase stackReserveBytes ∧
  let textStart := L.imageBase + prog.textOffset
  textStart ≤ s.rip.toNat ∧ s.rip.toNat < textStart + prog.text.size ∧
  let off := s.rip.toNat - textStart
  ∃ instr len,
    decodeInstr prog.text off = some (instr, len) ∧
    off + len ≤ prog.text.size ∧
    let nextRip := s.rip + UInt64.ofNat len
    match instr with
    | .nop =>
      s' = { s with rip := nextRip }
    | .mov sz dst src =>
      ∃ v, readOperand prog paramCount inSizes outSizes scratchBytes coinBytes L s nextRip sz src v ∧
           writeOperand outSizes scratchBytes L s nextRip sz dst v s'.regs s'.mem ∧
           s'.rip = nextRip ∧ s'.flags = s.flags
    | .movzx srcSz dstSz dst src =>
      ∃ v, readOperand prog paramCount inSizes outSizes scratchBytes coinBytes L s nextRip srcSz src v ∧
           writeOperand outSizes scratchBytes L s nextRip dstSz dst (maskSize srcSz v) s'.regs s'.mem ∧
           s'.rip = nextRip ∧ s'.flags = s.flags
    | .movsx srcSz dstSz dst src =>
      ∃ v, readOperand prog paramCount inSizes outSizes scratchBytes coinBytes L s nextRip srcSz src v ∧
           writeOperand outSizes scratchBytes L s nextRip dstSz dst (signExtend srcSz dstSz v) s'.regs s'.mem ∧
           s'.rip = nextRip ∧ s'.flags = s.flags
    | .lea sz dst m =>
      let addr := evalMemAddr s nextRip m
      s'.regs = updateReg s.regs sz dst addr ∧ s'.mem = s.mem ∧
      s'.rip = nextRip ∧ s'.flags = s.flags
    | .push src =>
      let newRsp := s.regs .rsp - 8
      ∃ v, readOperand prog paramCount inSizes outSizes scratchBytes coinBytes L s nextRip .s64 src v ∧
           canWriteRange outSizes scratchBytes L newRsp 8 ∧
           inRange newRsp.toNat L.stackBase stackReserveBytes ∧
           inRange (newRsp.toNat + 7) L.stackBase stackReserveBytes ∧
           s'.regs = updateReg s.regs .s64 .rsp newRsp ∧
           s'.mem = writeMemLE s.mem newRsp v 8 ∧
           s'.rip = nextRip ∧ s'.flags = s.flags
    | .pop dst =>
      let oldRsp := s.regs .rsp
      canReadRange prog paramCount inSizes outSizes scratchBytes coinBytes L oldRsp 8 ∧
      inRange oldRsp.toNat L.stackBase stackReserveBytes ∧
      inRange (oldRsp.toNat + 7) L.stackBase stackReserveBytes ∧
      let v := readMemLE s.mem oldRsp 8
      let r1 := updateReg s.regs .s64 .rsp (oldRsp + 8)
      s'.regs = updateReg r1 .s64 dst v ∧ s'.mem = s.mem ∧
      s'.rip = nextRip ∧ s'.flags = s.flags
    | .alu op sz dst src =>
      ∃ va vb,
        readOperand prog paramCount inSizes outSizes scratchBytes coinBytes L s nextRip sz dst va ∧
        readOperand prog paramCount inSizes outSizes scratchBytes coinBytes L s nextRip sz src vb ∧
        let (res, fupd) := computeAlu op sz va vb s.flags.cf
        (if op == .cmp then s'.regs = s.regs ∧ s'.mem = s.mem
         else writeOperand outSizes scratchBytes L s nextRip sz dst res s'.regs s'.mem) ∧
        s'.rip = nextRip ∧ fupd.allows s'.flags
    | .test sz lhs rhs =>
      ∃ va vb,
        readOperand prog paramCount inSizes outSizes scratchBytes coinBytes L s nextRip sz lhs va ∧
        readOperand prog paramCount inSizes outSizes scratchBytes coinBytes L s nextRip sz rhs vb ∧
        let res := maskSize sz (va &&& vb)
        let fupd : RFlagsUpdate := {
          cf := .exact false, zf := .exact (res == 0),
          sf := .exact (signBit sz res), of := .exact false
        }
        s'.regs = s.regs ∧ s'.mem = s.mem ∧ s'.rip = nextRip ∧ fupd.allows s'.flags
    | .unary .not sz opd =>
      ∃ v, readOperand prog paramCount inSizes outSizes scratchBytes coinBytes L s nextRip sz opd v ∧
           writeOperand outSizes scratchBytes L s nextRip sz opd (maskSize sz (~~~v)) s'.regs s'.mem ∧
           s'.rip = nextRip ∧ s'.flags = s.flags
    | .unary .neg sz opd =>
      ∃ v, readOperand prog paramCount inSizes outSizes scratchBytes coinBytes L s nextRip sz opd v ∧
           let (res, fupd) := computeAlu .sub sz 0 v false
           writeOperand outSizes scratchBytes L s nextRip sz opd res s'.regs s'.mem ∧
           s'.rip = nextRip ∧ fupd.allows s'.flags
    | .unary .mul sz opd =>
      ∃ v, readOperand prog paramCount inSizes outSizes scratchBytes coinBytes L s nextRip sz opd v ∧
           let a := (maskSize sz (s.regs .rax)).toNat
           let b := (maskSize sz v).toNat
           let prod := a * b
           let bits := sz.bits
           let lo := maskSize sz (UInt64.ofNat prod)
           let hi := maskSize sz (UInt64.ofNat (prod >>> bits))
           let ov := hi != 0
           let r1 := updateReg s.regs sz .rax lo
           let r2 := updateReg r1 sz .rdx hi
           let fupd : RFlagsUpdate := { cf := .exact ov, zf := .undef, sf := .undef, of := .exact ov }
           s'.regs = r2 ∧ s'.mem = s.mem ∧ s'.rip = nextRip ∧ fupd.allows s'.flags
    | .unary .imul1 sz opd =>
      ∃ v, readOperand prog paramCount inSizes outSizes scratchBytes coinBytes L s nextRip sz opd v ∧
           let bits := sz.bits
           let modN : ℕ := 2 ^ bits
           let mod2N : ℕ := modN * modN
           let toSigned (x : UInt64) : Int :=
             let n := (maskSize sz x).toNat
             if signBit sz x then (n : Int) - (modN : Int) else (n : Int)
           let prod := toSigned (s.regs .rax) * toSigned v
           let uprod : ℕ := Int.toNat (prod % (mod2N : Int) + (mod2N : Int)) % mod2N
           let lo := maskSize sz (UInt64.ofNat uprod)
           let hi := maskSize sz (UInt64.ofNat (uprod >>> bits))
           let loSigned := toSigned lo
           let ov := prod != loSigned
           let r1 := updateReg s.regs sz .rax lo
           let r2 := updateReg r1 sz .rdx hi
           let fupd : RFlagsUpdate := { cf := .exact ov, zf := .undef, sf := .undef, of := .exact ov }
           s'.regs = r2 ∧ s'.mem = s.mem ∧ s'.rip = nextRip ∧ fupd.allows s'.flags
    | .imul2 sz dst src =>
      ∃ va vb,
        readOperand prog paramCount inSizes outSizes scratchBytes coinBytes L s nextRip sz dst va ∧
        readOperand prog paramCount inSizes outSizes scratchBytes coinBytes L s nextRip sz src vb ∧
        let bits := sz.bits
        let modN : ℕ := 2 ^ bits
        let toSigned (x : UInt64) : Int :=
          let n := (maskSize sz x).toNat
          if signBit sz x then (n : Int) - (modN : Int) else (n : Int)
        let prod := toSigned va * toSigned vb
        let resNat : ℕ := Int.toNat (prod % (modN : Int) + (modN : Int)) % modN
        let res := maskSize sz (UInt64.ofNat resNat)
        let ov := prod != toSigned res
        let fupd : RFlagsUpdate := { cf := .exact ov, zf := .undef, sf := .undef, of := .exact ov }
        writeOperand outSizes scratchBytes L s nextRip sz dst res s'.regs s'.mem ∧
        s'.rip = nextRip ∧ fupd.allows s'.flags
    | .imul3 sz dst src imm =>
      ∃ vb,
        readOperand prog paramCount inSizes outSizes scratchBytes coinBytes L s nextRip sz src vb ∧
        let bits := sz.bits
        let modN : ℕ := 2 ^ bits
        let toSigned (x : UInt64) : Int :=
          let n := (maskSize sz x).toNat
          if signBit sz x then (n : Int) - (modN : Int) else (n : Int)
        let prod := toSigned vb * toSigned imm
        let resNat : ℕ := Int.toNat (prod % (modN : Int) + (modN : Int)) % modN
        let res := maskSize sz (UInt64.ofNat resNat)
        let ov := prod != toSigned res
        let fupd : RFlagsUpdate := { cf := .exact ov, zf := .undef, sf := .undef, of := .exact ov }
        writeOperand outSizes scratchBytes L s nextRip sz dst res s'.regs s'.mem ∧
        s'.rip = nextRip ∧ fupd.allows s'.flags
    | .shift op sz dst cntOpt =>
      ∃ v,
        readOperand prog paramCount inSizes outSizes scratchBytes coinBytes L s nextRip sz dst v ∧
        let cnt := match cntOpt with | some k => k | none => (s.regs .rcx &&& 0xFF).toUInt8
        let (res, fupd) := computeShift op sz v cnt s.flags
        writeOperand outSizes scratchBytes L s nextRip sz dst res s'.regs s'.mem ∧
        s'.rip = nextRip ∧ fupd.allows s'.flags
    | .jcc c rel =>
      let target := if c.eval s.flags then nextRip + rel else nextRip
      s' = { s with rip := target }
    | .setcc c dst =>
      let v : UInt64 := if c.eval s.flags then 1 else 0
      writeOperand outSizes scratchBytes L s nextRip .s8 dst v s'.regs s'.mem ∧
      s'.rip = nextRip ∧ s'.flags = s.flags
    | .cmovcc c sz dst src =>
      ∃ v, readOperand prog paramCount inSizes outSizes scratchBytes coinBytes L s nextRip sz src v ∧
           (if c.eval s.flags then
              writeOperand outSizes scratchBytes L s nextRip sz dst v s'.regs s'.mem
            else match dst with
              | .reg r => s'.regs = updateReg s.regs sz r (s.regs r) ∧ s'.mem = s.mem
              | _ => False) ∧
           s'.rip = nextRip ∧ s'.flags = s.flags
    | .jmpRel rel =>
      s' = { s with rip := nextRip + rel }
    | .jmpInd target =>
      ∃ v, readOperand prog paramCount inSizes outSizes scratchBytes coinBytes L s nextRip .s64 target v ∧
           s' = { s with rip := v }
    | .callRel rel =>
      let newRsp := s.regs .rsp - 8
      canWriteRange outSizes scratchBytes L newRsp 8 ∧
      inRange newRsp.toNat L.stackBase stackReserveBytes ∧
      inRange (newRsp.toNat + 7) L.stackBase stackReserveBytes ∧
      s'.regs = updateReg s.regs .s64 .rsp newRsp ∧
      s'.mem = writeMemLE s.mem newRsp nextRip 8 ∧
      s'.rip = nextRip + rel ∧ s'.flags = s.flags
    | .callInd target =>
      let newRsp := s.regs .rsp - 8
      ∃ v, readOperand prog paramCount inSizes outSizes scratchBytes coinBytes L s nextRip .s64 target v ∧
           canWriteRange outSizes scratchBytes L newRsp 8 ∧
           inRange newRsp.toNat L.stackBase stackReserveBytes ∧
           inRange (newRsp.toNat + 7) L.stackBase stackReserveBytes ∧
           s'.regs = updateReg s.regs .s64 .rsp newRsp ∧
           s'.mem = writeMemLE s.mem newRsp nextRip 8 ∧
           s'.rip = v ∧ s'.flags = s.flags
    | .ret =>
      let oldRsp := s.regs .rsp
      canReadRange prog paramCount inSizes outSizes scratchBytes coinBytes L oldRsp 8 ∧
      inRange oldRsp.toNat L.stackBase stackReserveBytes ∧
      inRange (oldRsp.toNat + 7) L.stackBase stackReserveBytes ∧
      let retTarget := readMemLE s.mem oldRsp 8
      s'.regs = updateReg s.regs .s64 .rsp (oldRsp + 8) ∧
      s'.mem = s.mem ∧ s'.rip = retTarget ∧ s'.flags = s.flags

/-- Inductive safe termination predicate: every nondeterministic execution path terminates
    at `retAddr` with SysV AMD64 invariants, framing, `rax = 0`, and exact `(status, outViews)`. -/
inductive X86SafeExec {numIn numOut : ℕ} (prog : X86Program)
    (paramCount : ℕ) (inSizes : Fin numIn → ℕ) (outSizes : Fin numOut → ℕ)
    (scratchBytes coinBytes : ℕ) (L : X86MemLayout numIn numOut)
    (retAddr initRsp : UInt64) (initRegs : Reg64 → UInt64) (initMem : UInt64 → UInt8)
    (status : UInt32) (outViews : Fin numOut → ByteArray) : X86State → Prop
  | done (s : X86State)
      (hRip : s.rip = retAddr)
      (hRsp : s.regs .rsp = initRsp + 8)
      (hRetSlot : readMemLE s.mem initRsp 8 = retAddr)
      (hRax : s.regs .rax = 0)
      (hCallee : ∀ r : Reg64, r.isCalleeSaved = true → s.regs r = initRegs r)
      (hFrame : ∀ a : UInt64, ¬ isWritableAddr outSizes scratchBytes L a.toNat → s.mem a = initMem a)
      (hStatus : readMemLE s.mem (UInt64.ofNat L.statusAddr) 4 = status.toUInt64)
      (hOut : ∀ j : Fin numOut, readMemBytes s.mem (UInt64.ofNat (L.outAddrs j)) (outSizes j) = outViews j) :
      X86SafeExec prog paramCount inSizes outSizes scratchBytes coinBytes L
        retAddr initRsp initRegs initMem status outViews s
  | step (s : X86State)
      (hNotDone : s.rip ≠ retAddr)
      (hExists : ∃ s', X86Step prog paramCount inSizes outSizes scratchBytes coinBytes L s s')
      (hAll : ∀ s', X86Step prog paramCount inSizes outSizes scratchBytes coinBytes L s s' →
        X86SafeExec prog paramCount inSizes outSizes scratchBytes coinBytes L
          retAddr initRsp initRegs initMem status outViews s') :
      X86SafeExec prog paramCount inSizes outSizes scratchBytes coinBytes L
        retAddr initRsp initRegs initMem status outViews s

/-- Initial memory consistency predicate for an ABI v1 x86-64 opcode invocation. -/
def InitMemValid {numIn numOut : ℕ} (prog : X86Program)
    (params : List UInt64) (inViews : Fin numIn → ByteArray)
    (coins : ByteArray) (outSizes : Fin numOut → ℕ)
    (L : X86MemLayout numIn numOut) (initRsp retAddr : UInt64)
    (mem : UInt64 → UInt8) : Prop :=
  -- Image text and rodata mapped at exact relative offsets
  (∀ k (hk : k < prog.text.size),
    mem (UInt64.ofNat (L.imageBase + prog.textOffset + k)) = prog.text.data[k]'hk) ∧
  (∀ k (hk : k < prog.rodata.size),
    mem (UInt64.ofNat (L.imageBase + prog.rodataOffset + k)) = prog.rodata.data[k]'hk) ∧
  -- Scalar params array
  (∀ k (hk : k < params.length),
    readMemLE mem (UInt64.ofNat (L.paramsAddr + k * 8)) 8 = params[k]'hk) ∧
  -- Input view descriptors (16 bytes each: ptr u64, len u64) and input byte buffers
  (∀ i : Fin numIn,
    readMemLE mem (UInt64.ofNat (L.inViewsDescAddr + i.val * 16)) 8 = UInt64.ofNat (L.inAddrs i) ∧
    readMemLE mem (UInt64.ofNat (L.inViewsDescAddr + i.val * 16 + 8)) 8 = UInt64.ofNat (inViews i).size ∧
    ∀ k (hk : k < (inViews i).size),
      mem (UInt64.ofNat (L.inAddrs i + k)) = (inViews i).data[k]'hk) ∧
  -- Output view descriptors (16 bytes each: ptr u64, len u64)
  (∀ j : Fin numOut,
    readMemLE mem (UInt64.ofNat (L.outViewsDescAddr + j.val * 16)) 8 = UInt64.ofNat (L.outAddrs j) ∧
    readMemLE mem (UInt64.ofNat (L.outViewsDescAddr + j.val * 16 + 8)) 8 = UInt64.ofNat (outSizes j)) ∧
  -- Fair-coin byte buffer
  (∀ k (hk : k < coins.size),
    mem (UInt64.ofNat (L.coinsAddr + k)) = coins.data[k]'hk) ∧
  -- Status initialized to 0
  readMemLE mem (UInt64.ofNat L.statusAddr) 4 = 0 ∧
  -- Return address stored at [initRsp]
  readMemLE mem initRsp 8 = retAddr

/-- Trusted relational x86-64 semantics (ABI v1, `launch = none`). -/
def x86Semantics : RelationalSemantics X86Program where
  decode := decodeImage
  Terminates := fun prog launch params numIn numOut inViews inAligns coins
                    outSizes outAligns scratchBytes allowedAliases status outViews =>
    launch = none ∧
    ∀ (L : X86MemLayout numIn numOut),
      AdmissibleLayout prog params.length (fun i => (inViews i).size) inAligns
        outSizes outAligns scratchBytes coins.size allowedAliases L →
      let initRsp := UInt64.ofNat (L.stackBase + stackReserveBytes - 8)
      ∀ (retAddr : UInt64),
        (retAddr.toNat < 2 ^ 47 ∨ 2 ^ 64 - 2 ^ 47 ≤ retAddr.toNat) →
        ¬ isReadableAddr prog params.length (fun i => (inViews i).size) outSizes
            scratchBytes coins.size L retAddr.toNat →
        ∀ (initRegs : Reg64 → UInt64) (initFlags : RFlags) (initMem : UInt64 → UInt8),
          InitMemValid prog params inViews coins outSizes L initRsp retAddr initMem →
          let entryRegs : Reg64 → UInt64 := fun r =>
            match r with
            | .rdi => UInt64.ofNat L.paramsAddr
            | .rsi => UInt64.ofNat L.inViewsDescAddr
            | .rdx => UInt64.ofNat L.outViewsDescAddr
            | .rcx => UInt64.ofNat L.scratchAddr
            | .r8  => UInt64.ofNat L.coinsAddr
            | .r9  => UInt64.ofNat L.statusAddr
            | .rsp => initRsp
            | _    => initRegs r
          let initState : X86State := {
            regs := entryRegs
            rip := UInt64.ofNat (L.imageBase + prog.textOffset + prog.entryOffset)
            flags := initFlags
            mem := initMem
          }
          X86SafeExec prog params.length (fun i => (inViews i).size) outSizes
            scratchBytes coins.size L retAddr initRsp entryRegs initMem status outViews initState

/-! ### Symbolic Execution Proof Helpers -/

theorem X86SafeExec.step_det {numIn numOut : ℕ} {prog : X86Program}
    {paramCount : ℕ} {inSizes : Fin numIn → ℕ} {outSizes : Fin numOut → ℕ}
    {scratchBytes coinBytes : ℕ} {L : X86MemLayout numIn numOut}
    {retAddr initRsp : UInt64} {initRegs : Reg64 → UInt64} {initMem : UInt64 → UInt8}
    {status : UInt32} {outViews : Fin numOut → ByteArray} {s s₁ : X86State}
    (hNotDone : s.rip ≠ retAddr)
    (hStep : X86Step prog paramCount inSizes outSizes scratchBytes coinBytes L s s₁)
    (hUnique : ∀ s', X86Step prog paramCount inSizes outSizes scratchBytes coinBytes L s s' → s' = s₁)
    (hNext : X86SafeExec prog paramCount inSizes outSizes scratchBytes coinBytes L
      retAddr initRsp initRegs initMem status outViews s₁) :
    X86SafeExec prog paramCount inSizes outSizes scratchBytes coinBytes L
      retAddr initRsp initRegs initMem status outViews s :=
  .step s hNotDone ⟨s₁, hStep⟩ (fun s' hs' => by rw [hUnique s' hs']; exact hNext)

end SigabaNeo.Hardware.X86

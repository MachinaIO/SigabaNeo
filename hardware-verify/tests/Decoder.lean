import SigabaNeoHardware.X86
import SigabaNeoHardware.PTX
open SigabaNeo.Hardware SigabaNeo.Hardware.X86

-- Form selection uses the external decoder. Execution and instruction
-- length are checked by the machine, including faults on truncated operands.
private def select (bytes : Array UInt8) : Option X86.Syntax.Form :=
  (X86.Decode.selectForm ⟨false, true, true, true, false, false⟩ ⟨bytes⟩).toOption

private def checks (bytes : Array UInt8) (expected : X86.Syntax.Form) : Bool :=
  select bytes == some expected && permitted bytes.toList

#guard checks #[0x4f,0x8d,0x54,0xec,0xf8] .LEA_GPRv_AGEN
#guard checks #[0x48,0x8b,5,0xfc,0xff,0xff,0xff] .MOV_GPRv_MEMv_1
#guard checks #[0x4c,0x8b,4,0x25,0,1,0,0] .MOV_GPRv_MEMv_1
#guard checks #[0x48,0x83,0xd0,0xff] .ADC_GPRv_IMMb
#guard checks #[0x49,0xf7,0xe1] .MUL_GPRv
#guard checks #[0x48,0x0f,0xaf,0xc2] .IMUL_GPRv_GPRv
#guard checks #[0x48,0x6b,0xc2,0xfe] .IMUL_GPRv_GPRv_IMMb
#guard checks #[0x48,0xc1,0xc8,7] .ROR_GPRv_IMMb
#guard checks #[0x48,0xd3,0xf8] .SAR_GPRv_CL
#guard checks #[0x48,0x85,0xd2] .TEST_GPRv_GPRv
#guard checks #[0x75,0xfc] .JNZ_RELBRb_0
#guard checks #[0x40,0x0f,0x94,0xc4] .SETZ_GPR8
#guard checks #[0x48,0x0f,0x4f,0xc2] .CMOVNLE_GPRv_GPRv
#guard checks #[0x41,0xff,0xd2] .CALL_NEAR_GPRv
#guard checks #[0x41,0xff,0xe3] .JMP_GPRv
#guard checks #[0xc3] .RET_NEAR
#guard checks #[0x41,0x57] .PUSH_GPRv_50_0
#guard checks #[0x41,0x5f] .POP_GPRv_58_0
#guard checks #[0x48,0x0f,0xb6,0xc4] .MOVZX_GPRv_GPR8
#guard checks #[0x48,0x63,0xc2] .MOVSXD_GPRv_GPRz

#guard (#[#[], #[0x0f], #[0x48], #[0x48,0x8b]] : Array (Array UInt8)).all fun bs =>
  (select bs).isNone

-- These valid instructions were outside the previous subset.
#guard (#[#[0x7a,0], #[0x7b,0], #[0x0f,0x9a,0xc0], #[0x0f,0x4b,0xc0],
          #[0x41,0x90], #[0x88,0xe0], #[0x0f,0xb6,0xc4]] : Array (Array UInt8)).all fun bs =>
  (select bs).isSome

-- The machine executes these user-mode instructions, but the entry assumptions
-- fix state they expose, they change flags the caller relies on, or processors
-- disagree on their meaning.
#guard (#[#[0x8c,0xd8], #[0x48,0x8c,0xc8], #[0x0f,0xa2], #[0x9d], #[0x66,0x9d], #[0x9c],
          #[0xd9,0x30], #[0x0f,0xae,0], #[0x0f,1,0xe0], #[0xff,0x18], #[0x41,0xff,0x28],
          #[0x0f,0xa0], #[0x0f,2,0xc0], #[0xcb], #[0x48,0xcf],
          #[0x66,0xc3], #[0x66,0xeb,0], #[0x66,0x74,0], #[0xf3,0x41,0x90]] : Array (Array UInt8)).all fun bs =>
  (select bs).isSome && !permitted bs.toList

private def elf (file : ByteArray) := decodeImage ⟨.x86_64, "test", file⟩
private def image := buildImage ⟨#[0xcc, 0xc3]⟩ ⟨#[0x2a]⟩ 1

#guard (elf image).any fun p => p.entryOffset == 1 && p.textOffset == 4096 &&
  p.rodataOffset == 8192 && p.totalSize == 12288 && p.text == ⟨#[0xcc,0xc3]⟩ &&
  p.rodata == ⟨#[0x2a]⟩
#guard (elf (buildImage ⟨#[]⟩)).isNone
#guard (elf (buildImage ⟨#[0xc3]⟩ ⟨#[]⟩ 1)).isNone
#guard (elf (image.extract 0 8192)).isNone
#guard (elf ⟨Array.replicate 8192 0⟩).isNone
#guard (decodeImage ⟨.ptx, "test", image⟩).isNone
#guard ([(0,0), (4,1), (5,2), (6,0), (7,8), (8,1), (16,2), (18,3), (20,2),
          (24,2), (25,0), (32,65), (48,1), (52,63), (54,64), (56,0), (56,3),
          (64,2), (68,7), (72,1), (73,0), (81,0), (96,0), (104,3), (113,32),
          (120,3), (124,5), (129,16), (137,16), (39,255), (87,255), (159,255)] :
          List (Nat × UInt8)).all fun (i, b) => (elf (image.set! i b)).isNone
-- File offsets and virtual addresses need not coincide. The trailing bytes
-- are metadata, outside the loaded segments.
#guard (elf ((((image.set! 25 32).set! 81 32).set! 137 64) ++ ⟨#[1,2]⟩)).any fun p =>
  p.textOffset == 8192 && p.rodataOffset == 16384 && p.entryOffset == 1 &&
    p.totalSize == 20480 && p.rodata == ⟨#[0x2a]⟩

private def ptx (ty : String) (count : Nat) : BackendArtifact :=
  let ps := (List.range count).map fun i => s!".param .{ty} arg{i}"
  let text := ".version 8.0\n.target sm_80\n.address_size 64\n.visible .entry zero(" ++
    String.intercalate ", " ps ++ ") { ret; }\n"
  ⟨.ptx, "zero", text.toUTF8⟩

#guard (PTX.decodePtx (ptx "u64" 6)).isSome
#guard (PTX.decodePtx (ptx "u64" 5)).isNone
#guard (PTX.decodePtx (ptx "s64" 6)).isNone
#guard (PTX.decodePtx (ptx "f64" 6)).isNone
#guard (PTX.decodePtx ⟨.ptx, "zero",
  (".version 8.0\n.target sm_80\n.address_size 64\n.global .u32 g;\n" ++
   ".visible .entry zero(.param .u64 a, .param .u64 b, .param .u64 c, " ++
   ".param .u64 d, .param .u64 e, .param .u64 f) { ret; }\n").toUTF8⟩).isNone

-- Model negative control. A relation reporting status two on every input cannot
-- witness deterministic or randomized equivalence, even if raw safety permits it.
private def fault : RelationalSemantics Unit where
  decode := fun _ => some ()
  Terminates := fun _ _ _ _ _ _ _ _ _ _ _ _ status _ => status = 2

section
variable (tm : Unit → SigabaNeo.Machine 0) (enc : Unit → Unit → List Bool)
    (out : Unit → OpcodeOutcome Unit → List Bool)
    (i : ∀ p, True → Function.Injective (enc p))
    (j : ∀ p, True → Function.Injective (out p))
    (abi : Unit → AbiLayout Unit Unit) (a : BackendArtifact)

example : ¬ DetEquiv (In := fun _ => Unit) (Out := fun _ => Unit)
    fault (fun _ => True) tm enc enc i i abi (fun _ => []) (fun _ => none) a := by
  rintro ⟨_, _, _, _, _, valid⟩
  obtain ⟨_, _, h, _⟩ := (valid () trivial).2 ()
  exact absurd (show (0 : UInt32) = 2 from h) (by decide)

example : ¬ RandEquiv (In := fun _ => Unit) (Out := fun _ => Unit)
    fault (fun _ => True) tm enc out i j abi (fun _ => []) (fun _ => none) a := by
  rintro ⟨_, _, _, valid⟩
  obtain ⟨_, h, _⟩ := (valid () trivial).2 ()
  obtain ⟨status, _, h2, hresult⟩ :=
    h (bytesOfFn (n := (abi ()).coinBytes) (fun _ => 0)) (by simp)
  change status = 2 at h2
  rcases hresult with ⟨h0, _⟩ | ⟨h1, _⟩ <;> subst status <;> contradiction
end

-- Launch allocation indices, alias initialization, and descriptor byte order.
private def layout : PTX.PtxHeapLayout 2 1 :=
  ⟨4096, 8192, 12288, fun i => if i.val == 0 then 16384 else 20480,
    fun _ => 16384, 24576, 28672, 32768⟩
private def launch := PTX.abiLaunch ⟨1,1,1,1,1,1,0,false⟩ [0x1234]
  (fun i => if i.val == 0 then ⟨#[0xaa]⟩ else ⟨#[0xbb]⟩)
  ⟨#[0xcc]⟩ (fun _ => 1) 1 layout (fun _ => some 42) (fun _ _ => some 17)
private def byte (k off : Nat) := launch.allocs[k]?.bind (·.init off)
#guard launch.allocs.length == 8
#guard launch.args == [4096,8192,12288,24576,28672,32768]
#guard byte 0 0 == some 0x34 && byte 0 1 == some 0x12
#guard byte 1 1 == some 0x40 && byte 1 8 == some 1 && byte 1 17 == some 0x50
#guard byte 2 1 == some 0x40 && byte 2 8 == some 1
#guard byte 3 0 == some 42 && byte 4 0 == some 0xcc
#guard (List.range 4).all fun i => byte 5 i == some 0
#guard byte 6 0 == some 0xaa && byte 7 0 == some 0xbb
#guard (List.range 8).filter (PTX.isWritableAllocIdx 1) == [3,5,6]

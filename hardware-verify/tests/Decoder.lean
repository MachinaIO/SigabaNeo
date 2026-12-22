import SigabaNeoHardware.X86
import SigabaNeoHardware.PTX
open SigabaNeo.Hardware SigabaNeo.Hardware.X86

-- Encodings in Intel operand order, including nonzero decoder offsets.
private def checks (bytes : Array UInt8) (expected : X86Instr) : Bool :=
  decodeInstr ⟨#[0xcc] ++ bytes⟩ 1 == some (expected, bytes.size)

#guard checks #[0x4f,0x8d,0x54,0xec,0xf8] (.lea .s64 .r10 ⟨some .r12, some (.r13,8), -8, false⟩)
#guard checks #[0x48,0x8b,5,0xfc,0xff,0xff,0xff] (.mov .s64 (.reg .rax) (.mem ⟨none,none,-4,true⟩))
#guard checks #[0x4c,0x8b,4,0x25,0,1,0,0] (.mov .s64 (.reg .r8) (.mem ⟨none,none,256,false⟩))
#guard checks #[0x48,0x83,0xd0,0xff] (.alu .adc .s64 (.reg .rax) (.imm (-1)))
#guard checks #[0x49,0xf7,0xe1] (.unary .mul .s64 (.reg .r9))
#guard checks #[0x48,0x0f,0xaf,0xc2] (.imul2 .s64 (.reg .rax) (.reg .rdx))
#guard checks #[0x48,0x6b,0xc2,0xfe] (.imul3 .s64 (.reg .rax) (.reg .rdx) (-2))
#guard checks #[0x48,0xc1,0xc8,7] (.shift .ror .s64 (.reg .rax) (some 7))
#guard checks #[0x48,0xd3,0xf8] (.shift .sar .s64 (.reg .rax) none)
#guard checks #[0x48,0x85,0xd2] (.test .s64 (.reg .rdx) (.reg .rdx))
#guard checks #[0x75,0xfc] (.jcc .ne (-4))
#guard checks #[0x40,0x0f,0x94,0xc4] (.setcc .e (.reg .rsp))
#guard checks #[0x48,0x0f,0x4f,0xc2] (.cmovcc .g .s64 (.reg .rax) (.reg .rdx))
#guard checks #[0x41,0xff,0xd2] (.callInd (.reg .r10))
#guard checks #[0x41,0xff,0xe3] (.jmpInd (.reg .r11))
#guard checks #[0xc3] .ret
#guard checks #[0x41,0x57] (.push (.reg .r15))
#guard checks #[0x41,0x5f] (.pop .r15)
#guard checks #[0x48,0x0f,0xb6,0xc4] (.movzx .s8 .s64 (.reg .rax) (.reg .rsp))
#guard checks #[0x48,0x63,0xc2] (.movsx .s32 .s64 (.reg .rax) (.reg .rdx))
#guard (#[#[0x7a,0], #[0x7b,0], #[0x0f,0x9a,0xc0], #[0x0f,0x4b,0xc0],
          #[0x41,0x90], #[0x88,0xe0], #[0x0f,0xb6,0xc4], #[0x48,0x8b,4]] :
          Array (Array UInt8)).all fun bs => (decodeInstr ⟨bs⟩ 0).isNone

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

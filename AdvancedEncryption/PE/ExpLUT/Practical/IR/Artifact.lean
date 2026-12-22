import PE.ExpLUT.Practical.IR.Refine

/-! Bind the checked-in graph file using definitional equality and the general text round trip. -/
namespace ExpLUTIR
set_option autoImplicit false

/-- The bytes of the checked-in, LF-terminated graph as Lean text. -/
def source := include_str "../../../../../gpu/explut_pe/ir/protocol.peir"

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem source_eq : source = emitText exportProgram := by rfl

theorem source_supported : supported source := by
  rw [source_eq,supports_iff,roundtrip]

theorem source_loaded : readText source = some program := recognized source_supported

end ExpLUTIR

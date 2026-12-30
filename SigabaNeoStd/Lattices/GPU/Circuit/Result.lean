import SigabaNeoStd.Lattices.GPU.Circuit.Vector

/-! Projection from a deterministic subcircuit to one little-endian ABI word. -/
namespace SigabaNeo.Lattices.GPU

open Fixed Hardware

variable {Γ : List Ty} {m k n a : ℕ} {hm : 0 < m} {hk : 0 < k} {hn : 0 < n}
  {art : Artifact} {order : ExecutionOrder}

def wordResult {w : Width} (s : Subcircuit Γ [.uint w]) (x : Env Γ) (i : ℕ) : UInt64 :=
  Unsigned.wordAt ((s.circuit.run x 0).get .here).data i

theorem unary_result {make : ByteArray → Call a} {f : Words → Words}
    {s : Subcircuit [port m hm] [port n hn]} (h : (unaryWith hm hn art make f).Correct s order)
    (x : BitVec (64*m)) {i : ℕ} (hi : i < n) :
    wordResult s (.cons ⟨x⟩ .nil) i = f (Unsigned.wordAt x) i := by
  unfold wordResult
  rw [← h.agreement.noTape rfl]
  change Unsigned.wordAt (packWords n (f (PtxSym.wordAt (buffer x)))) i = _
  rw [read_packWords _ _ hi, funext (wordAt_buffer x)]

theorem binary_result {make : ByteArray → ByteArray → Call a} {f : Words → Words → Words}
    {s : Subcircuit [port m hm, port k hk] [port n hn]}
    (h : (binaryWith hm hk hn art make f).Correct s order)
    (x : BitVec (64*m)) (y : BitVec (64*k)) {i : ℕ} (hi : i < n) :
    wordResult s (.cons ⟨x⟩ (.cons ⟨y⟩ .nil)) i = f (Unsigned.wordAt x) (Unsigned.wordAt y) i := by
  unfold wordResult
  rw [← h.agreement.noTape rfl]
  change Unsigned.wordAt (packWords n (f (PtxSym.wordAt (buffer x)) (PtxSym.wordAt (buffer y)))) i = _
  rw [read_packWords _ _ hi, funext (wordAt_buffer x), funext (wordAt_buffer y)]

end SigabaNeo.Lattices.GPU

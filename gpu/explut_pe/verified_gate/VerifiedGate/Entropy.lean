import VerifiedGate.Trials

/-! External MSB-first tapes, exact replay and statistical transfer from a byte source. -/
namespace VerifiedGate
open Lachesis Lachesis.Front
open AdvancedEncryption.ExpLUT.Practical
open AdvancedEncryption.ExpLUT.Practical.CoinLoader
open SigabaNeo Cslib
open Cslib.Probability
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

namespace Entropy
open SigabaNeo.Encode SigabaNeo.Tape.Reject

/-- Index by byte in big-endian bit order. A value of this type is a
whole input tape, even if an early sampler consumes only a prefix. -/
abbrev Source (n : Nat) := Fin n → Fin (2^8)

def payload {n : Nat} (x : Source n) : ByteArray :=
  ((List.finRange n).map fun i => UInt8.ofNat (x i).val).toByteArray

def bits (raw : ByteArray) :=
  raw.data.toList.flatMap fun a => msbBits 8 a.toNat

theorem payload_size {n} (x : Source n) : (payload x).size = n := by
  change (payload x).data.size = n
  rw [← Array.length_toList,payload,List.toList_data_toByteArray,List.length_map,List.length_finRange]

theorem length (raw : ByteArray) : (bits raw).length = raw.size * 8 := by
  have h (l : List UInt8) :
      (l.flatMap fun a => msbBits 8 a.toNat).length = l.length * 8 := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,length_msbBits]
      omega
  rw [bits,h,Array.length_toList]
  rfl

theorem payload_bits {n} (x : Source n) :
    bits (payload x) = ((msbEnc 8).«fun» (α := Fin n)).enc x := by
  have hu (v : Fin (2^8)) : (UInt8.ofNat v.val).toNat = v.val := Nat.mod_eq_of_lt v.isLt
  simp only [bits, payload, List.toList_data_toByteArray, FixedEnc.«fun»,
    FixedEnc.encList, Enum.list, List.flatMap_map, hu]
  rfl

noncomputable def ideal (n : Nat) : PMF ByteArray :=
  (PMF.uniformOfFintype (Source n)).map payload

theorem fair (n : Nat) :
    (ideal n).map bits = BitString.uniformList (n * 8) := by
  let e := (msbEnc 8).«fun» (α := Fin n)
  have hc : Fintype.card (Source n) = 2^((Enum.list (α := Fin n)).length*8) := by
    simp [Source,Enum.list,pow_mul, Nat.mul_comm n 8]
  rw [ideal, PMF.map_comp,show bits ∘ payload (n := n) = e.enc from funext payload_bits]
  refine (uniform_map_enc e hc).trans (congrArg BitString.uniformList ?_)
  simp [Enum.list]

/-- Stage reservations in bits. They are passed to the executable so it
never needs to evaluate a distribution or an ideal sampler. -/
structure Budget where
  setup : Nat
  key : Nat
  enc : Nat

def Budget.total (d : Budget) := d.setup + (d.key + d.enc)

def carve (d : Budget) (t : List Bool) : _root_.ExpLUT.Coins :=
  let rest := t.drop d.setup
  ⟨t.take d.setup,rest.take d.key,rest.drop d.key⟩

/-- Reject partial or overlong input before issuing a single packet. A
protocol abort is represented by empty words *inside* the transcript. -/
def process {M : Type → Type} [Monad M] (send : Packet → M Nat) (d : Budget)
    (B : Bundle) (i : _root_.ExpLUT.Inputs) (raw : ByteArray) :
    M (Option _root_.ExpLUT.Transcript) := do
  if raw.size * 8 != d.total then return none
  let z ← pipeline send B i (carve d (bits raw))
  return some z

def run (path : System.FilePath) (d : Budget) (B : Bundle) (i : _root_.ExpLUT.Inputs)
    (raw : ByteArray) : IO _root_.ExpLUT.Transcript := do
  let some z ← withDriver path fun send => process send d B i raw
    | throw (IO.userError "invalid PE tape length")
  return z

/-- Read an exact reservation from an external byte source. The caller
chooses the source. Short reads, EOF and transport errors are IO errors. -/
def readExact (h : IO.FS.Handle) (n : Nat) : IO ByteArray := do
  let mut raw := ByteArray.empty
  for _ in [:n] do
    if raw.size == n then break
    let b ← h.read (min (n - raw.size) 65536).toUSize
    if b.isEmpty then throw (IO.userError "end of PE tape")
    raw := raw ++ b
  unless raw.size == n do throw (IO.userError "wrong byte count")
  return raw

def runFrom (path : System.FilePath) (d : Budget) (B : Bundle) (i : _root_.ExpLUT.Inputs)
    (h : IO.FS.Handle) : IO _root_.ExpLUT.Transcript := do
  unless d.total % 8 == 0 do throw (IO.userError "unaligned PE tape")
  let raw ← readExact h (d.total / 8)
  run path d B i raw

variable {p : Params} (C : Core p)

def budget : Budget := ⟨C.setup.coinCount,C.keyGen.coinCount,C.enc.coinCount⟩

theorem reserved : (budget C).total = C.tapeLength := rfl

noncomputable section

variable {C} (G : Correctness.Gates C) (w : Core.Wiring) (hw : w.Valid C)

def result (raw : ByteArray) : Option _root_.ExpLUT.Transcript :=
  if raw.size * 8 != C.tapeLength then none else
    _root_.ExpLUT.execute (device G) w.inputs (C.coins (bits raw))

include hw

theorem path (a : Address) (raw : ByteArray) (z) :
    process (executeAt a) (budget C) (bundle G) w.inputs raw z ↔
      z = result G w raw := by
  unfold process result
  rw [reserved]
  by_cases h : raw.size * 8 != C.tapeLength
  · rw [ite_eq_left h, ite_eq_left h]
    rfl
  · rw [ite_eq_right h,ite_eq_right h]
    change (∃ t, pipeline (executeAt a) (bundle G) w.inputs (C.coins (bits raw)) t ∧
      z = some t) ↔ _
    have hl := (length raw).trans (by simpa using h)
    rw [exact_dispatch G w hw (bits raw) hl]
    simp only [exact_execution G w hw a (bits raw) hl, exists_eq_left]

theorem distribution (n : Nat) (hn : n * 8 = C.tapeLength) :
    (ideal n).map (result G w) = (G.machines.joint w).map (some ∘ Core.record) := by
  rw [← (exact_joint G w hw).1, Core.gpuJoint, ← hn, ← fair,PMF.map_comp]
  apply PMF.map_congr_on_support
  intro b h
  rw [ideal,PMF.mem_support_map_iff] at h
  obtain ⟨x,_,rfl⟩ := h
  simp only [result,payload_size,hn,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
  rfl

theorem transfer (n : Nat) (hn : n * 8 = C.tapeLength) (a : Address)
    (out : ByteArray → Option _root_.ExpLUT.Transcript)
    (ho : ∀ b, process (executeAt a) (budget C) (bundle G) w.inputs b (out b))
    {q : PMF ByteArray} {δ : ENNReal} (h : CloseTo q (ideal n) δ) :
    CloseTo (q.map out) ((G.machines.joint w).map (some ∘ Core.record)) δ := by
  have he : out = result G w := funext fun b => (path G w hw a b _).mp (ho b)
  rw [he,← distribution G w hw n hn]
  exact h.map _

#print axioms path
#print axioms distribution
#print axioms transfer
end
end Entropy

end VerifiedGate

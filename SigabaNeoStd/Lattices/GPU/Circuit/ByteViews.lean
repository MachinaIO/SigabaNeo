import SigabaNeoStd.Lattices.GPU.Circuit.Draw
import SigabaNeoStd.Lattices.GPU.Run.CoinTile
import SigabaNeoStd.Lattices.GPU.Run.LiftRun
import SigabaNeoStd.Lattices.GPU.Run.ThresholdRun

/-! # Padded bit views and the uniform one-byte tile

The original ABI represents each logical bit by one byte. The two
deterministic statements cover every buffer of the stated length, including
every padded view and every noncanonical byte string. -/
namespace SigabaNeo.Lattices.GPU.WordOps

open Fixed Hardware Hardware.PTX PtxSym
open Fixed.Unsigned (Context Word)

abbrev ScalarParams := Vector UInt64 9

abbrev bytePort (n : ℕ) (h : 0 < n) := Ty.uint (byteWidth n h)

variable {n : ℕ}

def view (x : BitVec (8*n)) := tapeBytes x.toFin

theorem view_injective (n : ℕ) : Function.Injective (@view n) := by
  intro x y h
  exact BitVec.eq_of_toNat_eq (congrArg Fin.val
    (digitsLE_injective n (bytesOfFn_injective h)))

theorem byte_slice (x : BitVec (8*n)) (i : ℕ) (hi : i < n) :
    (byteAt (view x) i).toBitVec = x.extractLsb' (8*i) 8 := by
  apply BitVec.eq_of_toNat_eq
  rw [UInt8.toNat_toBitVec, byteAt, view, tapeBytes_get x.toFin i hi,
    BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  rfl

def paddedCall (p : ScalarParams) (hn : 0 < n) (outSize : ℕ) (x : Env [bytePort n hn]) : Call 1 :=
  ⟨singleThreadPtxConfig, p.toList, fun _ => view (n := n) (x.get .here).data, fun _ => outSize, 0⟩

theorem padded_fits (p : ScalarParams) (hn : 0 < n) (x : Env [bytePort n hn])
    (hi : n < 2^45) (m : ℕ) (hm : m ≤ n) : (paddedCall p hn m x).Fits 0 := by
  simp [paddedCall, Call.Fits, view]
  omega

def liftToConstPoly (hn : 0 < n) :=
  Unsigned.oneInput ⟨"LiftToConstPoly", by decide⟩ (byteWidth n hn) (Unsigned.input (byteWidth n hn))

def liftToConstPolyGPU (p : ScalarParams) (hn : 0 < n) :
    Kernel 1 [bytePort n hn] [bytePort n hn] where
  image := liftArt
  call := paddedCall p hn n
  coinBytes := 0
  run x _ := x
  encode x := ⟨0, fun _ => view (n := n) (x.get .here).data⟩
  faithful := by
    intro x y h
    match x, y with
    | .cons ⟨x⟩ .nil, .cons ⟨y⟩ .nil =>
      have e : x = y := view_injective n (congrArg Reply.view h)
      rw [e]

theorem liftToConstPoly_correct (p : ScalarParams) (hn : 0 < n) (hi : n < 2^45) :
    (liftToConstPolyGPU p hn).Correct (liftToConstPoly hn) := by
  refine ⟨⟨_, lift_ptx_decoded, fun x => ⟨padded_fits p hn x hi _ le_rfl, ?_⟩⟩,rfl,?_⟩
  · intro b hb
    rw [empty_of_size hb]
    let a := view (n := n) (x.get .here).data
    have hs : a.size = n := tapeBytes_size _
    have ht := lift_terminates p.toList a (by omega) (by omega)
    rw [hs] at ht
    exact ht
  · intro x _
    match x with
    | .cons ⟨a⟩ .nil => rfl

def flagWidth : Width := ⟨1,by decide⟩

def thresholdNet {C : Context} (n : ℕ) (u : Word C (8*n)) : Word C 1 :=
  let first := (u.slice (8*0) 8).eq (.constant 8 0)
  let last := (u.slice (8*(n-1)) 8).eq (.constant 8 2)
  Word.choose (last.or first) (.constant 1 1) (.constant 1 0)

def thresholdDecode (hn : 0 < n) :=
  Unsigned.oneInput ⟨"ThresholdDecode", by decide⟩ flagWidth
    (thresholdNet n (Unsigned.input (byteWidth n hn)))

def thresholdValue (b : ByteArray) : BitVec 1 :=
  if byteAt b (b.size-1) = 2 ∨ byteAt b 0 = 0 then 1 else 0

def flagReply (x : Env [.uint flagWidth]) : Reply 1 :=
  ⟨0, fun _ => oneByte (UInt8.ofNat (x.get .here).data.toNat)⟩

theorem flagReply_injective : Function.Injective flagReply := by
  intro a b h
  match a,b with
  | .cons ⟨x⟩ .nil, .cons ⟨y⟩ .nil =>
    have e : (UInt8.ofNat x.toNat).toNat = (UInt8.ofNat y.toNat).toNat :=
      congrArg (fun r : Reply 1 => (byteAt r.view 0).toNat) h
    have hx : x.toNat < 2 := x.isLt
    have hy : y.toNat < 2 := y.isLt
    simp only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (show x.toNat < 2^8 by omega),
      Nat.mod_eq_of_lt (show y.toNat < 2^8 by omega)] at e
    rw [BitVec.eq_of_toNat_eq e]

def thresholdDecodeGPU (p : ScalarParams) (hn : 0 < n) :
    Kernel 1 [bytePort n hn] [.uint flagWidth] where
  image := thresholdArt
  call := paddedCall p hn 1
  coinBytes := 0
  run x _ := .cons ⟨thresholdValue (view (n := n) (x.get .here).data)⟩ .nil
  encode := flagReply
  faithful := flagReply_injective

theorem threshold_value (hn : 0 < n) {C : Context} (u : Word C (8*n)) (x : C.Input) :
    thresholdValue (view (u.bits x)) = (thresholdNet n u).bits x := by
  have hs : (view (u.bits x)).size = n := tapeBytes_size _
  simp only [thresholdValue, hs, thresholdNet, Word.bits_choose, Unsigned.Flag.test_or,
    Word.test_eq, Word.bits_constant, Word.bits_slice, ← byte_slice _ 0 hn,
    ← byte_slice _ (n-1) (by omega : n-1 < n), Bool.or_eq_true, decide_eq_true_eq]
  have he (a c : UInt8) : a.toBitVec = c.toBitVec ↔ a = c := by
    constructor
    · intro h
      exact UInt8.toNat_inj.mp (congrArg BitVec.toNat h)
    · exact congrArg _
  simp only [show BitVec.ofNat 8 2 = (2 : UInt8).toBitVec from rfl,
    show BitVec.ofNat 8 0 = (0 : UInt8).toBitVec from rfl, he]
  rfl

theorem thresholdDecode_correct (p : ScalarParams) (hn : 0 < n) (hi : n < 2^45) :
    (thresholdDecodeGPU p hn).Correct (thresholdDecode hn) := by
  refine ⟨⟨_, threshold_ptx_decoded, fun x => ⟨padded_fits p hn x hi 1 hn, ?_⟩⟩,rfl,?_⟩
  · intro b hb
    rw [empty_of_size hb]
    let a := view (n := n) (x.get .here).data
    have hs : a.size = n := tapeBytes_size _
    have he : UInt8.ofNat (thresholdValue a).toNat =
        thresholdByte (byteAt a 0) (byteAt a (a.size-1)) := by
      unfold thresholdValue thresholdByte
      split <;> rfl
    have ht := threshold_terminates p.toList a (by omega)
    rw [← he] at ht
    exact ht
  · intro x _
    exact congrArg (fun t => Bundle.cons (Val.mk (t := .uint flagWidth) t) .nil)
      (threshold_value hn (Unsigned.input (byteWidth n hn)) (x.get .here).data)

def octetReply (x : Env [.uint octet]) : Reply 1 := ⟨0, fun _ => oneByte ⟨(x.get .here).data⟩⟩

theorem octetReply_injective : Function.Injective octetReply := by
  intro a b h
  match a,b with
  | .cons ⟨x⟩ .nil, .cons ⟨y⟩ .nil =>
    have e : x = y := congrArg (fun r : Reply 1 => (byteAt r.view 0).toBitVec) h
    rw [e]

/-- The audited upstream profile copies one uniform byte, over [0, 256). -/
def uniformIntervalSample :=
  draw ⟨"UniformIntervalSample", by decide⟩ (c := 1) (by decide) octet (fun u => u)

def byteTileGPU (art : Artifact) :=
  sampler octet art [] 1 1 (fun b => .cons ⟨(byteAt b 0).toBitVec⟩ .nil)
    octetReply octetReply_injective

set_option maxRecDepth 8192

theorem byteTile_correct {art : Artifact} {prog : PtxProgram} {a b c d e f : String}
    (dec : decodePtx art = some prog)
    (ok : KernelOk prog.decoded coinTile_kernel.body a b c d e f) :
    (byteTileGPU art).Correct uniformIntervalSample := by
  unfold byteTileGPU uniformIntervalSample
  refine sampler_correct dec (by decide) ?_ ?_
  · intro b hb
    have h := coinTile_run ok b hb
    rw [show ((fun _ : Fin 0 => 8) : Fin 0 → ℕ) = Fin.elim0 from funext fun i => i.elim0] at h
    exact h
  · intro C u x
    have h : (byteAt (tapeBytes (n := 1) (u.bits x).toFin) 0).toBitVec = u.bits x :=
      (byte_slice (n := 1) _ 0 (by decide)).trans (BitVec.extractLsb'_eq_cast (by decide))
    exact congrArg (fun v => Bundle.cons (Val.mk (t := .uint octet) v) .nil) h

def uniformIntervalSampleGPU := byteTileGPU coinTileArt

theorem uniformIntervalSample_correct :
    uniformIntervalSampleGPU.Correct uniformIntervalSample :=
  byteTile_correct coinTile_ptx_decoded coinTileOk

theorem uniformIntervalSample_distribution (x : Env []) :
    (uniformCoinBytes 1).map (uniformIntervalSampleGPU.run x) =
      uniformIntervalSample.circuit.law x :=
  uniformIntervalSample_correct.distribution x

end SigabaNeo.Lattices.GPU.WordOps

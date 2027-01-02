import SigabaNeoStd.GPU.Readback
import SigabaNeoStd.GPU.ReplyCodec
import SigabaNeoStd.Lattices.GPU.Runtime.Ports
import SigabaNeoStd.Circuit.Unsigned.Random
import SigabaNeoStd.Lattices.GPU.Runtime.LanesCircuit

namespace SigabaNeo.Lattices.GPU.Runtime.Sample
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

open SigabaNeo.Fixed

/-! The ABI supplies a single uniform byte array. Split its bits into
little-endian words including every unused suffix of a lane's allocation. -/

def readWords {n : ℕ} (r : Tape (8*(8*n))) (i : ℕ) :=
  r.val / 2^(8*(8*i)) % 2^64

def buffer (n : ℕ) (x : ℕ → ℕ) : Buffer := ⟨8,n,x⟩

theorem buffer_eq {n : ℕ} (r : Tape (8*(8*n))) :
    (buffer n (readWords r)).encode = tapeBytes r := by
  let v := buffer n (readWords r)
  have hs : v.encode.size = 8*n := v.size_encode
  apply ByteArray.ext
  apply Array.ext (hs.trans (tapeBytes_size r).symm)
  intro j ja jb
  have hj : j < 8*n := lt_of_lt_of_eq ja hs
  have h : (v.encode.data.getD j 0).toNat = ((tapeBytes r).data.getD j 0).toNat := by
    rw [tapeBytes_get _ _ hj]
    have i : j/8 < v.count := show j/8 < n by omega
    have k : j%8 < v.width := Nat.mod_lt _ (by decide)
    have e := Buffer.byte i k
    change (v.encode.data.getD (8*(j/8)+j%8) 0).toNat = _ at e
    rw [Nat.div_add_mod] at e
    rw [e]
    have word : r.val / 2^(8*(8*(j/8))) % 2^(8*8) = v.get (j/8) :=
      (Nat.mod_mod _ _).symm
    have u := Word.subword (w:=8) (o:=8*(j/8)) (i:=j%8) (q:=r.val) k word
    rw [Nat.div_add_mod] at u
    exact u.symm
  rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem (show j < v.encode.data.size from ja),
      Option.getD_some,Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem (show j < (tapeBytes r).data.size from jb),Option.getD_some] at h
  exact UInt8.toNat_inj.mp h

def Runs (c : Call 0) (n : ℕ) (prog : PtxProgram) (run : ByteArray → Reply 1) :=
  ∀ b : ByteArray, b.size = 8*n → c.Executes prog b (run b) .interleaved

/-- An actual readback function exists. Every such function has the same
joint law with the random tape as the word specification. An observation
can retain the status, the full output and any part of the shared tape. -/
def Law (c : Call 0) (n : ℕ) (art : Artifact) (spec : (ℕ → ℕ) → Reply 1) : Prop :=
  c.Fits (8*n) ∧ ∃ prog, decodePtx art = some prog ∧
    (∃ run, Runs c n prog run) ∧
    ∀ run, Runs c n prog run → ∀ {α : Type} (observe : ByteArray → Reply 1 → α),
      (uniformCoinBytes (8*n)).map (fun b => observe b (run b)) =
        SigabaNeo.Fixed.law (8*(8*n)) (fun r => observe (tapeBytes r) (spec (readWords r)))

/-- One word specification for the circuit, PTX launch and joint law. -/
structure Sampler where
  name : Unsigned.Title
  call : Call 0
  count : ℕ
  image : Artifact
  spec : (ℕ → ℕ) → Reply 1
  gates : {C : Unsigned.Context} → Bus C → Unsigned.Word C (32+8*call.outputBytes 0)

namespace Sampler

variable (s : Sampler)

def bytes := s.call.outputBytes 0

def outcome (r : BitVec (8*(8*s.count))) := s.spec (readWords r.toFin)

def Computes : Prop :=
  ∀ {C : Unsigned.Context} (x : Bus C) (r : C.Input),
    (s.gates x).bits r = ReplyCodec.join s.bytes (s.spec (Network.values x r))

def network := s.gates (Network.lane 8 (Unsigned.coins (8*(8*s.count))))

theorem bits_network (h : s.Computes) (r : BitVec (8*(8*s.count))) :
    s.network.bits r = ReplyCodec.join s.bytes (s.outcome r) := by
  have e : Network.values (Network.lane 8 (Unsigned.coins (8*(8*s.count)))) r =
      readWords r.toFin := by
    funext i
    unfold Network.values
    erw [Network.read_lane,readWords,Nat.mul_assoc]
    rfl
  exact (h (Network.lane 8 (Unsigned.coins (8*(8*s.count)))) r).trans
    (congrArg (fun w ↦ ReplyCodec.join s.bytes (s.spec w)) e)

def circuit : Subcircuit [] [.uint (ReplyCodec.width s.bytes)] :=
  Unsigned.fromTape s.name (ReplyCodec.width s.bytes) (8*(8*s.count)) s.network

def kernel : Kernel 0 [] [.uint (ReplyCodec.width s.bytes)] where
  image := s.image
  call _ := s.call
  coinBytes := 8*s.count
  run _ b := ReplyCodec.env s.bytes (s.outcome (ReplyCodec.read (8*s.count) b))
  encode := ReplyCodec.encode s.bytes
  faithful := ReplyCodec.faithful _

theorem agreement (h : s.Computes) : Agreement s.circuit s.kernel.coinBytes s.kernel.run := by
  have e : s.circuit.circuit.coins = 8*(8*s.count) :=
    Unsigned.fromTape_coins (out:=ReplyCodec.width s.bytes) s.name s.network
  refine ⟨e,?_⟩
  intro x r
  change ReplyCodec.env s.bytes (s.outcome (ReplyCodec.read (8*s.count) (tapeBytes (r.cast e).toFin))) = _
  rw [ReplyCodec.read_tape]
  have he := Unsigned.fromTape_run (out:=ReplyCodec.width s.bytes) s.name s.network x r
  erw [s.bits_network h] at he
  exact he.symm

theorem certify (hg : s.Computes) (size : ∀ x, (s.spec x).view.size = s.bytes)
    (h : ∀ x, s.call.Fits (buffer s.count x).encode.size ∧
      ∃ prog, decodePtx s.image = some prog ∧
        s.call.Executes prog (buffer s.count x).encode (s.spec x) .interleaved) :
    s.kernel.Correct s.circuit .interleaved ∧ Law s.call s.count s.image s.spec := by
  obtain ⟨fit,prog,dec,_⟩ := h (fun _ => 0)
  rw [Buffer.size_encode] at fit
  have exec (r : Tape (8*(8*s.count))) :
      s.call.Executes prog (tapeBytes r) (s.spec (readWords r)) .interleaved := by
    obtain ⟨_,p,e,run⟩ := h (readWords r)
    cases Option.some.inj (dec.symm.trans e)
    rwa [buffer_eq] at run
  have run (b : ByteArray) (hb : b.size = 8*s.count) :
      s.call.Executes prog b (s.outcome (ReplyCodec.read (8*s.count) b)) .interleaved := by
    have e := exec (ReplyCodec.read (8*s.count) b).toFin
    rw [ReplyCodec.tape_read b hb] at e
    exact e
  refine ⟨⟨⟨prog,dec,fun _ => ⟨fit,?_⟩⟩,s.agreement hg⟩,
    fit,prog,dec,⟨_,run⟩,?_⟩
  · intro b hb
    change s.call.Executes prog b (ReplyCodec.encode s.bytes (ReplyCodec.env s.bytes (s.spec _))) _
    rw [ReplyCodec.exact_reply (size _)]
    exact run b hb
  · intro impl hr α observe
    rw [tapeBytes_map]
    apply congrArg (SigabaNeo.Fixed.law (8*(8*s.count)))
    funext r
    have he := Call.interleaved_unique (by rw [tapeBytes_size];exact fit)
      (hr _ (tapeBytes_size r)) (exec r)
    exact congrArg (observe _) he

end Sampler
end SigabaNeo.Lattices.GPU.Runtime.Sample

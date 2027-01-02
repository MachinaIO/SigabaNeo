import SigabaNeoStd.Lattices.GPU.Runtime.Network
import SigabaNeoStd.Circuit.Unsigned.Interface

/-! # One deterministic circuit for every assignment of the input buffers -/

namespace SigabaNeo.Lattices.GPU.Runtime

open SigabaNeo.Fixed SigabaNeo.Hardware
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

open SigabaNeo.Fixed.Unsigned

/-- Physical invocation and its logical output words. -/
structure Action (a : ℕ) where
  invocation : Invocation a
  value : Words
  status : UInt32 := 0

variable {a : ℕ}

def Action.reply (u : Action a) : Reply 1 :=
  .single u.status (u.invocation.output u.value).encode

/-- The public shape, parameters and entry are fixed. The two arguments
are raw input words in ABI order. Unary operators ignore the second. -/
structure Operator (a : ℕ) where
  name : Unsigned.Title
  image : Artifact
  apply : Words → Words → Action a
  gates : {C : Context} → Bus C → Bus C →
    Word C (32+8*((apply 0 0).invocation.width * (apply 0 0).invocation.count))

namespace Operator

variable (op : Operator a)

def frame := (op.apply 0 0).invocation

def port (i : ℕ) : Buffer :=
  if h : i < a then op.frame.inputs ⟨i,h⟩ else .empty

def bytes := op.frame.width * op.frame.count

def input : Width := ⟨max 1 (8*((op.port 0).size + (op.port 1).size)),by omega⟩

def output := ReplyCodec.width op.bytes

/-- Word zero of the first input occupies the low bits. The second
input, when present, starts just above the last byte of the first. -/
def words (v : Buffer) (start z : ℕ) : Words := fun i =>
  if i < v.count then z / 2^(8*(start+v.width*i)) % 2^(8*v.width) else 0

def eval (x : BitVec op.input.n) : Action a :=
  op.apply (words (op.port 0) 0 x.toNat) (words (op.port 1) (op.port 0).size x.toNat)

def readPort (v : Buffer) (start : ℕ) {C : Context} {n : ℕ} (z : Word C n) : Bus C :=
  fun i ↦ if i < v.count then .ofWord (z.slice (8*(start+v.width*i)) (8*v.width)) else .lit 0

theorem readPort_eq (v : Buffer) (start : ℕ) {C : Context} {n : ℕ} (z : Word C n) (r : C.Input) :
    Network.values (readPort v start z) r = words v start (z.bits r).toNat := by
  funext i
  simp only [Network.values,readPort,words]
  split
  · rw [NatWire.read_ofWord,Word.bits_slice,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
  · exact NatWire.read_lit ..

def net : Word (unary op.input) op.output.n :=
  op.gates (readPort (op.port 0) 0 (Unsigned.input op.input))
    (readPort (op.port 1) (op.port 0).size (Unsigned.input op.input))

def circuit : Subcircuit [.uint op.input] [.uint op.output] :=
  Unsigned.oneInput op.name op.output op.net

/-- A separate gate proof is required in addition to the PTX execution proof. -/
def Computes : Prop := ∀ {C : Context} (x y : Bus C) (r : C.Input),
  (op.gates x y).bits r =
    ReplyCodec.join op.bytes (op.apply (Network.values x r) (Network.values y r)).reply

def kernel : Kernel a [.uint op.input] [.uint op.output] where
  image := op.image
  call x := (op.eval (x.get .here).data).invocation.call
  coinBytes := 0
  run x _ := ReplyCodec.env op.bytes (op.eval (x.get .here).data).reply
  encode := ReplyCodec.encode op.bytes
  faithful := ReplyCodec.faithful _

theorem agreement (hg : op.Computes) : Agreement op.circuit op.kernel.coinBytes op.kernel.run := by
  refine ⟨rfl,?_⟩
  intro x r
  cases x
  rename_i v vs
  cases vs
  change Bundle.cons (F:=Val) (t:=.uint op.output) (Γ:=[])
      ⟨ReplyCodec.join op.bytes (op.eval v.data).reply⟩ .nil =
    .cons ⟨op.net.bits v.data⟩ .nil
  have eq := hg (readPort (op.port 0) 0 (Unsigned.input op.input))
    (readPort (op.port 1) (op.port 0).size (Unsigned.input op.input)) v.data
  erw [readPort_eq,readPort_eq] at eq
  erw [net,eq]
  rfl

/-- All allocations and the tape budget must be independent of the data. -/
def sizes (p : Invocation a) :=
  (p.params.length,p.scratch,p.width*p.count,p.tape.size,fun i => (p.inputs i).size)

private theorem transfer {p q : Invocation a} (e : sizes p = sizes q) (fit : q.Fits) :
    p.Fits := by
  simp only [sizes,Prod.mk.injEq] at e
  obtain ⟨params,scratch,out,tape,ins⟩ := e
  simp only [Invocation.Fits,Invocation.call,Call.Fits,Buffer.size_encode,params,scratch,out,
    tape,show ∀ i, (p.inputs i).size = (q.inputs i).size from congrFun ins] at fit ⊢
  exact fit

theorem certify {ref : Invocation a} (fit : ref.Fits) (det : ref.tape.size = 0)
    (hg : op.Computes)
    (fixed : ∀ x y, sizes (op.apply x y).invocation = sizes ref)
    (run : ∀ x y, (op.apply x y).invocation.Fits →
      (op.apply x y).invocation.Correct op.image (op.apply x y).value (op.apply x y).status) :
    op.kernel.Correct op.circuit .interleaved := by
  refine ⟨?_,op.agreement hg⟩
  obtain ⟨_,prog,dec,_⟩ := run 0 0 (transfer (fixed 0 0) fit)
  refine ⟨prog,dec,?_⟩
  intro x
  let z : BitVec op.input.n := (x.get .here).data
  let X := words (op.port 0) 0 z.toNat
  let Y := words (op.port 1) (op.port 0).size z.toNat
  let u := op.apply X Y
  obtain ⟨fits,p,h,exec⟩ := run X Y (transfer (fixed X Y) fit)
  cases Option.some.inj (dec.symm.trans h)
  have sz : sizes u.invocation = sizes ref := fixed X Y
  have noTape : u.invocation.tape.encode = ByteArray.empty := by
    apply empty_of_size
    rw [Buffer.size_encode]
    exact (congrArg (fun v => v.2.2.2.1) sz).trans det
  have out : u.reply.view.size = op.bytes := by
    change (u.invocation.output u.value).encode.size = _
    rw [Buffer.size_encode]
    exact congrArg (fun v => v.2.2.1) (sz.trans (fixed 0 0).symm)
  change u.invocation.call.Fits u.invocation.tape.encode.size at fits
  rw [noTape] at fits
  refine ⟨fits,?_⟩
  intro b hb
  change u.invocation.call.Executes prog b (ReplyCodec.encode op.bytes (ReplyCodec.env op.bytes u.reply)) _
  rw [empty_of_size hb,ReplyCodec.exact_reply out,← noTape]
  exact exec

end Operator

end SigabaNeo.Lattices.GPU.Runtime

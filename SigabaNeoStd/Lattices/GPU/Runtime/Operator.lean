import SigabaNeoStd.GPU.ReplyCodec
import SigabaNeoStd.Lattices.GPU.Runtime.Ports
import SigabaNeoStd.Circuit.Unsigned.Finite

/-! # One deterministic circuit for every assignment of the input buffers -/

namespace SigabaNeo.Lattices.GPU.Runtime

open SigabaNeo.Fixed SigabaNeo.Hardware
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

abbrev Words := ℕ → ℕ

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

def circuit : Subcircuit [.uint op.input] [.uint op.output] :=
  Unsigned.oneInput op.name op.output ((Unsigned.input op.input).applyFn fun x =>
    ReplyCodec.join op.bytes (op.eval x).reply)

def kernel : Kernel a [.uint op.input] [.uint op.output] where
  image := op.image
  call x := (op.eval (x.get .here).data).invocation.call
  coinBytes := 0
  run x _ := ReplyCodec.env op.bytes (op.eval (x.get .here).data).reply
  encode := ReplyCodec.encode op.bytes
  faithful := ReplyCodec.faithful _

theorem agreement : Agreement op.circuit op.kernel.coinBytes op.kernel.run := by
  refine ⟨rfl,?_⟩
  intro x r
  cases x
  rename_i v vs
  cases vs
  let f := fun x => ReplyCodec.join op.bytes (op.eval x).reply
  change Bundle.cons (F:=Val) (t:=.uint op.output) (Γ:=[]) ⟨f v.data⟩ .nil =
    .cons ⟨((Unsigned.input op.input).applyFn f).bits v.data⟩ .nil
  erw [Unsigned.Word.bits_applyFn]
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
    (fixed : ∀ x y, sizes (op.apply x y).invocation = sizes ref)
    (run : ∀ x y, (op.apply x y).invocation.Fits →
      (op.apply x y).invocation.Correct op.image (op.apply x y).value (op.apply x y).status) :
    op.kernel.Correct op.circuit .interleaved := by
  refine ⟨?_,op.agreement⟩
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

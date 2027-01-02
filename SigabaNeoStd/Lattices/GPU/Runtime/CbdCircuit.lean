import SigabaNeoStd.Lattices.GPU.Runtime.SampleOutput
import SigabaNeoStd.Lattices.GPU.Runtime.Cbd

namespace SigabaNeo.Lattices.GPU.Runtime
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

open Sample Network NatWire
local notation "B" => (2^64 : ℕ)

namespace Cbd

variable {C : Context}

/-- Balanced addition tree. A subtree of depth d has 2^d input bits
and needs at most d+1 output bits. -/
private def countBits (a : NatWire C) : ℕ → ℕ → NatWire C
  | 0, i => (a.shr i).clip 1
  | d+1, i => (countBits a d i).add (countBits a d (i+2^d))

private theorem countBits_eq (a : NatWire C) (r : C.Input) (d i : ℕ) :
    (countBits a d i).read r =
      ((List.range' i (2^d)).filter (a.read r).testBit).length := by
  induction d generalizing i with
  | zero =>
    rw [countBits,read_clip,read_shr,pow_one,← Nat.toNat_testBit,pow_zero]
    cases h : (a.read r).testBit i <;> simp [List.range',h]
  | succ d ih =>
    rw [countBits,read_add,ih,ih,pow_succ,Nat.mul_two,← List.range'_append,
      one_mul,List.filter_append,List.length_append]

private def population (a : NatWire C) :=
  a.share (lit 0) fun z _ ↦ countBits z 6 0

private theorem population_eq (a : NatWire C) (r : C.Input) :
    (population a).read r = popCount (a.read r) := by
  apply read_share
  intro D s z _ hz _
  rw [countBits_eq,hz,popCount,List.range_eq_range']
  rfl

/-- The CBD cursor positions depend only on eta. The buffered bits and
running population count are wires. -/
private structure Pass (C : Context) where
  used : ℕ
  avail : ℕ
  buf : NatWire C
  count : NatWire C

private def Pass.cursor (a : Pass C) (r : C.Input) : Cursor :=
  ⟨a.used,a.avail,a.buf.read r⟩

private def Pass.view (a : Pass C) (r : C.Input) : Acc := ⟨a.cursor r,a.count.read r⟩

private def step (a : Pass C) (y : NatWire C) (w j : ℕ) : Pass C :=
  let b := if a.avail < w then (y.shl a.avail).add a.buf else a.buf
  let t := ((population (b.clip w)).add a.count).clip ((64*(j+1)).log2+1)
  if a.avail < w then ⟨a.used+1,64-(w-a.avail),y.shr (w-a.avail),t⟩
  else ⟨a.used,a.avail-w,a.buf.shr w,t⟩

private def passGates (v : Input) (x : Bus C) (i : ℕ) (init : Pass C) : ℕ → Pass C
  | 0 => {init with count := lit 0}
  | j+1 =>
    let a := passGates v x i init j
    step a (Network.load x 8 (i*v.words+a.used)) (v.width j) j

private theorem pass_eq (v : Input) (x : Bus C) (i : ℕ) (init : Pass C) (j : ℕ) (r : C.Input) :
    (passGates v x i init j).view r =
      Input.pass {v with x := values x r} i (init.cursor r) j := by
  let u := {v with x := values x r}
  induction j with
  | zero => simp only [passGates,Pass.view,read_lit]; rfl
  | succ j ih =>
    have h := (total_le u i (init.cursor r) (j+1)).trans_lt Nat.lt_log2_self
    change _ = u.pass i (init.cursor r) j at ih
    change _ = u.pass i (init.cursor r) (j+1)
    rw [passGates,Input.pass,← ih]
    rw [Input.pass,← ih] at h
    let a := passGates v x i init j
    let y := Network.load x 8 (i*v.words+a.used)
    change (step a y (u.width j) j).view r = _
    have hy : y.read r = u.xs i a.used := read_load ..
    by_cases e : a.avail < u.width j <;>
      simp only [step,Pass.view,Pass.cursor,Cursor.after,Cursor.take,Cursor.source,e,
        ite_false,ite_true,population_eq,read_clip,read_add,read_shl,read_shr,hy,
        Nat.mul_comm (u.xs i a.used),a] at h ⊢ <;>
      rw [Nat.mod_eq_of_lt h]

private def wordGates (v : Input) (x : Bus C) (i : ℕ) :=
  let a := passGates v x i ⟨0,0,lit 0,lit 0⟩ v.rounds
  let b := passGates v x i a v.rounds
  ((a.count.add (lit B)).sub b.count).clip 64

private theorem wordGates_eq (v : Input) (x : Bus C) (i : ℕ) (r : C.Input) :
    (wordGates v x i).read r = Input.word {v with x := values x r} i := by
  let u := {v with x := values x r}
  let a := passGates v x i ⟨0,0,lit 0,lit 0⟩ v.rounds
  have ha : a.view r = u.positive i := by
    have e := pass_eq v x i ⟨0,0,lit 0,lit 0⟩ v.rounds r
    simp only [Pass.cursor,read_lit] at e
    exact e
  have hb : (passGates v x i a v.rounds).view r = u.negative i := by
    rw [pass_eq,Input.negative,← ha]; rfl
  change (((a.count.add (lit B)).sub (passGates v x i a v.rounds).count).clip 64).read r = u.word i
  rw [read_clip,read_sub,read_add,read_lit,Input.word,← hb,← ha]; rfl

def Input.reply (v : Input) : Reply 1 :=
  .single 0 (v.call.output v.value).encode

def sampler (v : Input) : Sampler where
  name := ⟨"CbdSample",by decide⟩
  call := v.call.call
  count := v.call.tape.count
  image := cbdSampleArt
  spec x := Input.reply {v with x := x}
  gates x := format v.fmt (wordGates v x)

theorem computes (v : Input) (h : Valid v) : (sampler v).Computes := by
  intro C x r
  let u := {v with x := values x r}
  change (format v.fmt (wordGates v x)).bits r =
    ReplyCodec.join (v.fmt.width*v.fmt.count) (.single 0
      (v.fmt.call.output (v.fmt.value u.word)).encode)
  have e := format_eq v.fmt h.shape (wordGates v x) r u.word (fun _ ↦ false)
  rw [Sample.success] at e
  apply e _ (word_lt u)
  intro i _
  have plain (j : ℕ) : Sample.packed j false = j := rfl
  rw [plain]
  exact wordGates_eq v x i r

private theorem certified (v : Input) (h : Valid v) (fits : v.call.Fits) :
    (sampler v).kernel.Correct (sampler v).circuit .interleaved ∧
    Law v.call.call v.call.tape.count cbdSampleArt (fun x => Input.reply {v with x := x}) := by
  apply Sampler.certify _ (computes v h)
  · intro x
    exact (Invocation.output (Input.call {v with x := x}) (Input.value {v with x := x})).size_encode
  · intro x
    exact correct {v with x := x} ⟨h.shape,h.eta,h.limitEta⟩ fits

theorem kernel_correct (v : Input) (h : Valid v) (fits : v.call.Fits) :
    (sampler v).kernel.Correct (sampler v).circuit .interleaved :=
  (certified v h fits).1

theorem distribution (v : Input) (h : Valid v) (fits : v.call.Fits) :
    Law v.call.call v.call.tape.count cbdSampleArt (fun x => Input.reply {v with x := x}) :=
  (certified v h fits).2


end Cbd

end SigabaNeo.Lattices.GPU.Runtime

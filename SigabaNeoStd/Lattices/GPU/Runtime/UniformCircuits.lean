import SigabaNeoStd.Lattices.GPU.Runtime.SampleOutput
import SigabaNeoStd.Lattices.GPU.Runtime.UniformResidue
import SigabaNeoStd.Lattices.GPU.Runtime.UniformInterval

namespace SigabaNeo.Lattices.GPU.Runtime
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

open Sample Network NatWire
local notation "B" => (2^64 : ℕ)

namespace Uniform
variable {C : Context}

/-- Search the supplied words in order. The extra bit distinguishes a miss.
Only the selected word needs a modular reduction. -/
private def selectWord (q : ℕ) (x : Bus C) : ℕ → ℕ → NatWire C
  | _, 0 => lit B
  | j, n+1 =>
    let a := load x 8 j
    mux (a.lt (lit (B%q))) (selectWord q x (j+1) n) a

private theorem selected (q : ℕ) (x : Bus C) (r : C.Input) (j n : ℕ) :
    (selectWord q x j n).read r =
      (draw q (fun l ↦ values x r l%B) j n).getD B := by
  induction n generalizing j with
  | zero => rw [selectWord,read_lit,draw]; rfl
  | succ n ih =>
    simp only [selectWord,read_mux,test_lt,read_load,read_lit,ih,decide_eq_true_eq,draw]
    change (if values x r j%B < B%q then _ else values x r j%B) = _
    split <;> rfl

def sampleWord (q first n : ℕ) (x : Bus C) (i : ℕ) :=
  (selectWord q (fun j ↦ x (i*n+j)) 0 n).share (lit (first%B)) fun a f ↦
    mux (a.eq (lit B)) (lit B) ((f.add (a.rem q)).clip 64)

theorem sampleWord_eq (q first n : ℕ) (x : Bus C) (i : ℕ) (r : C.Input) :
    (sampleWord q first n x i).read r =
      match draw q (coin (values x r) n i) 0 n with
      | none => B
      | some a => (first+a%q)%B := by
  apply read_share
  intro D s a f ha hf
  rw [selected] at ha
  change a.read s = (draw q (coin (values x r) n i) 0 n).getD B at ha
  rw [read_lit] at hf
  simp only [read_mux,NatWire.test_eq,ha,read_lit,decide_eq_true_eq,read_clip,
    read_add,hf,read_rem]
  cases e : draw q (coin (values x r) n i) 0 n with
  | none => rfl
  | some y =>
    have hy := bounded _ (coin_lt _ _ _) e
    rw [Option.getD_some,ite_eq_right hy.ne,Nat.mod_add_mod]

end Uniform

namespace UniformResidue

def Input.reply (v : Input) : Reply 1 :=
  .single (status v.s.count v.bad) (v.call.output v.value).encode

def sampler (v : Input) : Sampler where
  name := ⟨"UniformResidueSample",by decide⟩
  call := v.call.call
  count := v.call.tape.count
  image := uniformResidueSampleArt
  spec x := Input.reply {v with x := x}
  gates x := publish v.s.count v.s.width v.s.count
    (fun i ↦ Uniform.sampleWord (v.s.q i) 0 v.trials x i) (fun y ↦ y)

theorem computes (v : Input) : (sampler v).Computes := by
  intro C x r
  let u := {v with x := values x r}
  apply publish_eq _ _ _ u.value u.bad u.value
  · intro i _
    rw [Uniform.sampleWord_eq]
    change (match u.choice i with | none => B | some a => (0+a%u.s.q i)%B) = _
    rw [Input.value,Input.bad]
    cases e : u.choice i with
    | none => simp [packed]
    | some y =>
      have lt := Uniform.bounded _ (coin_lt _ _ _) e
      simp only [packed,Option.isNone_some,Bool.false_eq_true,ite_false,Option.getD_some,
        Nat.zero_add,Nat.mod_eq_of_lt ((Nat.mod_le y (u.s.q i)).trans_lt lt)]
  · intro i _
    rw [Input.value]
    apply (Nat.mod_le ..).trans_lt
    cases e : u.choice i with
    | none => exact Nat.two_pow_pos _
    | some y => exact Uniform.bounded _ (coin_lt _ _ _) e
  · intro D s y hy
    exact hy

private theorem certified (v : Input) (h : Valid v) (fits : v.call.Fits) :
    (sampler v).kernel.Correct (sampler v).circuit .interleaved ∧
    Law v.call.call v.call.tape.count uniformResidueSampleArt (fun x => Input.reply {v with x := x}) := by
  apply Sampler.certify _ (computes v)
  · intro x
    exact (Invocation.output (Input.call {v with x := x}) (Input.value {v with x := x})).size_encode
  · intro x
    exact correct {v with x := x} ⟨h.shape,h.pos,h.limit⟩ fits

theorem kernel_correct (v : Input) (h : Valid v) (fits : v.call.Fits) :
    (sampler v).kernel.Correct (sampler v).circuit .interleaved :=
  (certified v h fits).1

theorem distribution (v : Input) (h : Valid v) (fits : v.call.Fits) :
    Law v.call.call v.call.tape.count uniformResidueSampleArt (fun x => Input.reply {v with x := x}) :=
  (certified v h fits).2


end UniformResidue

namespace UniformInterval

def Input.reply (v : Input) : Reply 1 :=
  .single (status v.fmt.work v.bad) (v.call.output v.value).encode

def sampler (v : Input) : Sampler where
  name := ⟨"UniformIntervalSample",by decide⟩
  call := v.call.call
  count := v.call.tape.count
  image := uniformIntervalSampleArt
  spec x := Input.reply {v with x := x}
  gates x := format v.fmt (Uniform.sampleWord v.span v.first v.trials x)

theorem computes (v : Input) (h : Valid v) : (sampler v).Computes := by
  intro C x r
  let u := {v with x := values x r}
  apply format_eq u.fmt h.shape _ _ u.word u.bad _ (word_lt u)
  intro i _
  rw [Uniform.sampleWord_eq]
  change (match u.choice i with | none => B | some a => (u.first+a%u.span)%B) = _
  rw [Input.word,Input.bad]
  cases u.choice i <;> simp [packed]

private theorem certified (v : Input) (h : Valid v) (fits : v.call.Fits) :
    (sampler v).kernel.Correct (sampler v).circuit .interleaved ∧
    Law v.call.call v.call.tape.count uniformIntervalSampleArt (fun x => Input.reply {v with x := x}) := by
  apply Sampler.certify _ (computes v h)
  · intro x
    exact (Invocation.output (Input.call {v with x := x}) (Input.value {v with x := x})).size_encode
  · intro x
    exact correct {v with x := x} ⟨h.shape,h.trials,h.limitTrials,h.span,h.spanMax⟩ fits

theorem kernel_correct (v : Input) (h : Valid v) (fits : v.call.Fits) :
    (sampler v).kernel.Correct (sampler v).circuit .interleaved :=
  (certified v h fits).1

theorem distribution (v : Input) (h : Valid v) (fits : v.call.Fits) :
    Law v.call.call v.call.tape.count uniformIntervalSampleArt (fun x => Input.reply {v with x := x}) :=
  (certified v h fits).2


end UniformInterval

end SigabaNeo.Lattices.GPU.Runtime

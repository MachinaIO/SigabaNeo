import SigabaNeoStd.Lattices.GPU.Runtime.SampleLaw
import SigabaNeoStd.Lattices.GPU.Runtime.UniformResidue
import SigabaNeoStd.Lattices.GPU.Runtime.UniformInterval
import SigabaNeoStd.Lattices.GPU.Runtime.Cbd
import SigabaNeoStd.Lattices.GPU.Runtime.GaussianSample

namespace SigabaNeo.Lattices.GPU.Runtime
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

/-! # Joint finite-tape laws of the four runtime samplers

Rejection sampling retains the failure status, including insufficient tape
or attempts. No conditioning on successful calls is used here. -/
open Sample

namespace UniformResidue
def Input.reply (v : Input) : Reply 1 :=
  .single (status v.s.count v.bad) (v.call.output v.value).encode

def sampler (v : Input) : Sampler where
  name := ⟨"UniformResidueSample",by decide⟩
  call := v.call.call
  count := v.call.tape.count
  image := uniformResidueSampleArt
  spec x := Input.reply {v with x := x}

private theorem certified (v : Input) (h : Valid v) (fits : v.call.Fits) :
    (sampler v).kernel.Correct (sampler v).circuit .interleaved ∧
    Law v.call.call v.call.tape.count uniformResidueSampleArt (fun x => Input.reply {v with x := x}) := by
  apply Sampler.certify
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

private theorem certified (v : Input) (h : Valid v) (fits : v.call.Fits) :
    (sampler v).kernel.Correct (sampler v).circuit .interleaved ∧
    Law v.call.call v.call.tape.count uniformIntervalSampleArt (fun x => Input.reply {v with x := x}) := by
  apply Sampler.certify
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

namespace Cbd
def Input.reply (v : Input) : Reply 1 :=
  .single 0 (v.call.output v.value).encode

def sampler (v : Input) : Sampler where
  name := ⟨"CbdSample",by decide⟩
  call := v.call.call
  count := v.call.tape.count
  image := cbdSampleArt
  spec x := Input.reply {v with x := x}

private theorem certified (v : Input) (h : Valid v) (fits : v.call.Fits) :
    (sampler v).kernel.Correct (sampler v).circuit .interleaved ∧
    Law v.call.call v.call.tape.count cbdSampleArt (fun x => Input.reply {v with x := x}) := by
  apply Sampler.certify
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

namespace GaussianSample
def Input.reply (v : Input) : Reply 1 :=
  .single (status v.fmt.work v.bad) (v.call.output v.value).encode

def sampler (v : Input) : Sampler where
  name := ⟨"GaussianSample",by decide⟩
  call := v.call.call
  count := v.call.tape.count
  image := gaussianSampleArt
  spec x := Input.reply {v with x := x}

private theorem certified (v : Input) (h : Valid v) (fits : v.call.Fits) :
    (sampler v).kernel.Correct (sampler v).circuit .interleaved ∧
    Law v.call.call v.call.tape.count gaussianSampleArt (fun x => Input.reply {v with x := x}) := by
  apply Sampler.certify
  · intro x
    exact (Invocation.output (Input.call {v with x := x}) (Input.value {v with x := x})).size_encode
  · intro x
    exact correct {v with x := x} ⟨h.shape,h.posNum,h.numerator,h.precision,h.bound,h.center,h.centerMax,h.capacity,h.attempts,h.trials⟩ fits

theorem kernel_correct (v : Input) (h : Valid v) (fits : v.call.Fits) :
    (sampler v).kernel.Correct (sampler v).circuit .interleaved :=
  (certified v h fits).1

theorem distribution (v : Input) (h : Valid v) (fits : v.call.Fits) :
    Law v.call.call v.call.tape.count gaussianSampleArt (fun x => Input.reply {v with x := x}) :=
  (certified v h fits).2

end GaussianSample

end SigabaNeo.Lattices.GPU.Runtime

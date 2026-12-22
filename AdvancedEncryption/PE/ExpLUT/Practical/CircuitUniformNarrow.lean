import PE.ExpLUT.Practical.CircuitUniformKeyGrowth

/-! The reduced precision compiler accepts a proved bound on exceptional
steps, or charges every pivot without any further hypothesis. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open FinitePE BlockSampler SpectralSampler
namespace Public
variable (D : Public) (c : D.Certificate) {h b : ℕ}
  (e : Precision.Condition (D.input c).profile h b)
include e in
theorem narrowWidths :
    let k := Precision.precision D.p D.data.bits h b
    ExpLUTSaved.KeyNet.Limits (D.input c).profile k ∧ ExpLUTSaved.KeyNet.WideEnough D.p k :=
  Precision.limits c.fits (D.init c) (D.input c).cert.roots (D.input c).cert.bits.ge e

private theorem narrow_transfer {P Q : Profile D.p} (z : Initialized P D.table) (y : Initialized Q D.table)
    (h : P = Q) (s : Schedule) : D.specCore c P z s = D.specCore c Q y s := by
  cases h
  rfl

def narrowKey : Image :=
  let z := D.init c
  let q := narrowWidths D c e
  match D.schedule with
  | .classical w => Image.build (KeyNet.classicalFile c.fits z (fun i => w[i]) q.1 q.2)
  | .indexed a r => Image.build (KeyNet.Indexed.indexedFile c.fits q.1 q.2 z a r)
  | .retry a r => Image.build (KeyNet.Indexed.retryFile c.fits q.1 q.2 z a r)

def narrow : StageId → Image
  | .setup => Image.build (setupFile c.fits D.weights)
  | .keyGen => D.narrowKey c e
  | .enc => Image.build (encFile c.fits D.weights)
  | .dec => Image.build (decFile c.fits)

theorem narrow_key : (D.narrowKey c e).Realizes (D.target c).keyGen := by
  let z := D.init c
  have q := narrowWidths D c e
  have e : (D.input c).profile = c.spec.out := (D.input c).eq
  rw [target,← narrow_transfer D c z c.initialized e]
  unfold narrowKey
  cases D.schedule with
  | classical w => exact (KeyNet.classical_valid c.fits z (fun i => w[i]) q.1 q.2).realizes
  | indexed a r => exact (KeyNet.Indexed.indexed_valid c.fits q.1 q.2 z a r).realizes
  | retry a r => exact (KeyNet.Indexed.retry_valid c.fits q.1 q.2 z a r).realizes

theorem narrow_correct (j : StageId) : (D.narrow c e j).Realizes (select (D.target c) j) := by
  cases j with
  | keyGen => exact D.narrow_key c e
  | setup =>
    unfold narrow target weights
    cases D.schedule <;> exact (setup_valid c.fits _).realizes
  | enc =>
    unfold narrow target weights
    cases D.schedule <;> exact (enc_valid c.fits _).realizes
  | dec =>
    unfold narrow target
    cases D.schedule <;> exact (dec_valid c.fits).realizes

def compact := D.narrow c (Precision.unconditional (D.input c).profile)
theorem compact_correct (j : StageId) :
    (D.compact c j).Realizes (select (D.target c) j) :=
  D.narrow_correct c (Precision.unconditional _) j

end Public
end ExpLUTSaved.Uniform

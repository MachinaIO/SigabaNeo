import PE.ExpLUT.Practical.CircuitUniformClock
import PE.ExpLUT.Practical.CircuitUniformStatic

/-! Invoke the same machine for each stage. The first phase constructs a
finite book from public data. No program or wiring is part of Public.
The bit complexity of the second phase is measured on the encoded book. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open Batch FinitePE BlockSampler SpectralSampler PreimageSampling
namespace Public
variable (D : Public) (c : D.Certificate)

def keyCall : Schedule → Call
  | .classical w => classic c.fits (D.init c) (fun i => w[i])
  | .indexed a r => indexedCall c.fits a (D.init c) r
  | .retry a r => rowsCall c.fits a (D.init c) r

def prepare : StageId → Call
  | .keyGen => D.keyCall c D.schedule
  | .setup => single (Image.build (setupFile c.fits D.weights))
  | .enc => single (Image.build (encFile c.fits D.weights))
  | .dec => single (Image.build (decFile c.fits))

theorem prepareKey_ok (s : Schedule) : Computes (D.keyCall c s)
    (D.specCore c (D.input c).profile (D.init c) s).keyGen := by
  cases s with
  | classical w => exact classic_ok c.fits (D.init c) (fun i => w[i])
  | indexed a r => exact indexed_ok c.fits a (D.init c) r
  | retry a r => exact rows_ok c.fits a (D.init c) r

private theorem transport {P Q : Profile D.p} (z : Initialized P D.table) (y : Initialized Q D.table)
    (h : P = Q) (s : Schedule) : D.specCore c P z s = D.specCore c Q y s := by
  cases h
  rfl

theorem prepare_ok (j : StageId) : Computes (D.prepare c j) (select (D.target c) j) := by
  cases j with
  | keyGen =>
    rw [target,←transport D c (D.init c) c.initialized (D.input c).eq]
    exact D.prepareKey_ok c _
  | setup => exact single_ok (D.correct c .setup)
  | enc => exact single_ok (D.correct c .enc)
  | dec => exact single_ok (D.correct c .dec)

def request (j : StageId) := Macro.encCall (D.prepare c j)
def response (j : StageId) := codeword (D.prepare c j)

end Public

theorem dispatch :
    ∃ (k : ℕ) (S : Type) (_ : Finite S) (tm : MultiTapeTM k Bool S) (b d : ℕ),
      let run := fun n => Machine.ofTM tm (b*(n+1)^d)
      (∀ n, (run n).Deterministic) ∧ (∀ n, (run n).descLen = (run 0).descLen) ∧
      PolyCost (fun n => (run n).cost) d ∧
      ∀ (D : Public) (c : D.Certificate) (j : StageId) (n : ℕ),
        (D.request c j).length ≤ n →
        (run n).run (D.request c j) = PMF.pure (D.response c j) ∧
        ∀ a w, w.length = (select (D.target c) j).coinCount →
          PMF.map (fun b => eval a (Assembler.decode b).gates w)
            ((run n).run (D.request c j)) = PMF.pure ((select (D.target c) j).eval a w) := by
  obtain ⟨k,S,hS,tm,b,d,det,desc,cost,g⟩ := Batch.universal
  refine ⟨k,S,hS,tm,b,d,det,desc,cost,?_⟩
  intro D c j n hn
  have e := g (D.prepare c j) n hn
  refine ⟨e,?_⟩
  intro a w l
  rw [Public.request,e,PMF.pure_map]
  exact congrArg PMF.pure (D.prepare_ok c j a w l)

end ExpLUTSaved.Uniform

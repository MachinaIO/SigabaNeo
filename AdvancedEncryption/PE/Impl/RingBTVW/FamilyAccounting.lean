import PE.Impl.RingBTVW.FamilyReductionCost

/-! Cost information shared by the three compiled reduction stages. -/

namespace AdvancedEncryption.RingBTVW.Family

open Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.XProg
open AdvancedEncryption.PE.Generic AdvancedEncryption.PE.Gates.BPWord AdvancedEncryption.RingBTVW.Prog

/-- Erase the games from a stage after their handler programs and word lengths have been fixed. -/
structure HandlerData where
  instanceBits : ℕ
  secretBits : ℕ
  answer : ℕ
  setup : XProg 256
  pub : XProg 256
  key : XProg 256
  challenge : XProg 256

namespace HandlerData

def start (z : HandlerData) := max (z.instanceBits+1) (1+nA+(z.instanceBits+z.secretBits)+3)
def sigSize (z : HandlerData) := z.start - (1+nA+3)
noncomputable def output (p : XProg 256) (a b : ℕ) := lenBoundT p (io2 (R := 254) a b 0) 0
noncomputable def clock (p : XProg 256) (a b : ℕ) := timeBoundT p (io2 (R := 254) a b 0)
noncomputable def packedBits (z : HandlerData) := output z.setup z.start nA
noncomputable def code (z : HandlerData) := 2*(z.setup.size+z.pub.size)+z.key.size+authBPX.size+z.challenge.size
noncomputable def words (z : HandlerData) :=
  1+z.packedBits+output z.pub z.packedBits 0+output z.key z.sigSize bpLen+1+
    output z.challenge z.sigSize 1+(z.instanceBits+1)+(z.instanceBits+z.secretBits)+bpLen+z.answer
noncomputable def time (z : HandlerData) :=
  clock z.setup z.start nA + clock z.pub z.packedBits 0 + clock z.key z.sigSize bpLen +
    clock authBPX bpLen nA + clock z.challenge z.sigSize 1

end HandlerData

variable {n : ℕ} {I J : Type} [Nonempty I] {iLen jLen : ℕ} {ie : FixedEnc I iLen} {je : FixedEnc J jLen}
variable {setup : PUniv.Attr → PMF J} {view : I → J → PK (digit_capacity n) (config n) × CT (digit_capacity n) (config n)}
variable {sd : I → J → SimData (digit_capacity n) (config n)}

noncomputable def Stage.data (s : Stage n ie je setup view sd) : HandlerData :=
  ⟨iLen, jLen, s.bundle.L, setupCode s.setup, s.pub, keyCode n s.keyInput, s.challenge⟩

theorem Stage.bound_data (s : Stage n ie je setup view sd) (P : Machine) :
    let slope := 11*s.data.time+2^26*(s.data.words*s.data.words)
    s.bundle.const P ≤ compBoundG 128 1 515 P.states P.time P.tapes 254 s.data.code bpLen slope (P.time+slope) :=
  bundle_bound s.bundle P

structure Analyzed (z : ℕ → HandlerData) : Prop where
  instanceBits : PolynomiallyBounded (fun n => (z n).instanceBits)
  secretBits : PolynomiallyBounded (fun n => (z n).secretBits)
  answer : PolynomiallyBounded (fun n => (z n).answer)
  states : PolynomiallyBounded (fun n => (z n).code)
  setup {a : ℕ → ℕ} : PolynomiallyBounded a →
    PolynomiallyBounded (fun n => HandlerData.clock (z n).setup (a n) nA) ∧
    PolynomiallyBounded (fun n => HandlerData.output (z n).setup (a n) nA)
  pub {a : ℕ → ℕ} : PolynomiallyBounded a →
    PolynomiallyBounded (fun n => HandlerData.clock (z n).pub (a n) 0) ∧
    PolynomiallyBounded (fun n => HandlerData.output (z n).pub (a n) 0)
  key {a : ℕ → ℕ} : PolynomiallyBounded a →
    PolynomiallyBounded (fun n => HandlerData.clock (z n).key (a n) bpLen) ∧
    PolynomiallyBounded (fun n => HandlerData.output (z n).key (a n) bpLen)
  challenge {a : ℕ → ℕ} : PolynomiallyBounded a →
    PolynomiallyBounded (fun n => HandlerData.clock (z n).challenge (a n) 1) ∧
    PolynomiallyBounded (fun n => HandlerData.output (z n).challenge (a n) 1)

theorem Analyzed.resources {z : ℕ → HandlerData} (h : Analyzed z) :
    PolynomiallyBounded (fun n => (z n).time) ∧ PolynomiallyBounded (fun n => (z n).words) := by
  have hi := h.instanceBits
  have hj := h.secretBits
  have ha := h.answer
  have h0 : PolynomiallyBounded (fun n => (z n).start) := by unfold HandlerData.start; fun_prop
  have h1 : PolynomiallyBounded (fun n => (z n).sigSize) := h0.tsub _
  obtain ⟨st, sl⟩ := h.setup h0
  have hs : PolynomiallyBounded (fun n => (z n).packedBits) := sl
  obtain ⟨pt, pl⟩ := h.pub hs
  obtain ⟨kt, kl⟩ := h.key h1
  obtain ⟨ct, cl⟩ := h.challenge h1
  constructor
  · unfold HandlerData.time; fun_prop
  · unfold HandlerData.words; fun_prop

theorem polynomial_of_handlers {cost : ℕ → ℕ} {z : ℕ → HandlerData} (h : Analyzed z) (P : ℕ → Machine)
    (hstates : PolynomiallyBounded (fun n => (P n).states)) (htime : PolynomiallyBounded (fun n => (P n).time))
    (tapes : ∀ n, (P n).tapes = 14)
    (bound : ∀ n, let s := 11*(z n).time+2^26*((z n).words*(z n).words)
      cost n ≤ compBoundG 128 1 515 (P n).states (P n).time (P n).tapes 254 (z n).code bpLen s ((P n).time+s)) :
    PolynomiallyBounded cost := by
  apply ReductionResources.polynomial
  exact { tapeCount := 14, states := fun n => (P n).states, decoderTime := fun n => (P n).time,
          codeSize := fun n => (z n).code, cut := fun _ => bpLen, compTime := fun n => (z n).time,
          words := fun n => (z n).words, statesPoly := hstates, decoderPoly := htime, codePoly := h.states,
          cutPoly := .const _, compPoly := h.resources.1, wordsPoly := h.resources.2,
          bound := fun n => by simpa only [tapes] using bound n }

end AdvancedEncryption.RingBTVW.Family

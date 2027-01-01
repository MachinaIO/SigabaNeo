import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Propose
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.OnlineInput

/-!
# The compiled sampling loop on the Fixed subcircuit's tape

Each continuation describes the admissible inputs to the next launch.
Status 4 consumes a new proposal window. Status 0 passes the stored
draw and public product to the online phase. No other status can cause
another draw. Exhaustion exposes the same zero payload as a failed
circuit output, including when all 128 proposals are rejected.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sampler
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Cslib Gates SigabaNeo.Lattices.Trapdoor.MP12 Profile
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile

noncomputable section

variable {b w : ℕ} {pub : Public w} {t : Secret w} {u : Target} {f : Tape}

/-- Entry selection for one CUDA build. The public product needs a
separate merge launch only for a split proposal. All uses of the same
transform or matrix product share one entry. -/
structure Decoded (b w : ℕ)
    (white lift forward product combine inverse norm first init advance dot refill gadget finish :
      Artifact) : Prop where
  draw : decodeEntry white = some (White.kernel b w)
  residues : decodeEntry lift = some (Lift.kernel b w)
  ntt : decodeEntry forward = some ntt_forward_kernel
  multiply : decodeEntry product = some raw_matrix_mul_kernel
  merge : Lifting.components b ≠ 1 → decodeEntry combine = some (Combine.Grid.kernel b)
  restore : decodeEntry inverse = some ntt_inverse_kernel
  measure : decodeEntry norm = some (Sum.NormV.selected b w)
  decide : decodeEntry first = some (Sum.DecisionFirst.kernel b w)
  digits : decodeEntry init = some (Digits.Init.kernel b w)
  update : decodeEntry advance = some (Digits.Advance.kernel b w)
  inner : decodeEntry dot = some (Sum.Dot.kernel b w)
  refine : decodeEntry refill = some (Sum.Refill.kernel b w)
  online : decodeEntry gadget = some (Gadget.kernel b w)
  publish : decodeEntry finish = some (Finish.kernel b w)

theorem archived : Decoded 2 31 whiteArt liftArt ntt_forwardArt raw_matrix_mulArt combineArt
    ntt_inverseArt norm_vArt decision_firstArt init_digitsArt advanceArt dotArt
    decision_refillArt gadgetArt finishArt := by
  refine ⟨?_,Lift.binary_decoded,ntt_forward_ptx_decoded,raw_matrix_mul_ptx_decoded,
    fun h => (h (by decide)).elim,ntt_inverse_ptx_decoded,?_,?_,?_,?_,?_,?_,Gadget.decoded,?_⟩
  · rw [White.binary, white_ptx_decoded]
  · rw [Sum.NormV.selected, ite_eq_left (by decide), Sum.NormV.binary, norm_v_ptx_decoded]
  · rw [Sum.DecisionFirst.binary, decision_first_ptx_decoded]
  · rw [Digits.Init.binary, init_digits_ptx_decoded]
  · rw [Digits.Advance.binary, advance_ptx_decoded]
  · rw [Sum.Dot.binary, dot_ptx_decoded]
  · rw [Sum.Refill.binary, decision_refill_ptx_decoded]
  · rw [Finish.binary, finish_ptx_decoded]

def proposal (b w : ℕ) (v : Tape) := Layout.proposal b w (v.window 0 (Layout.perturbWords b w))

def cleared (w : ℕ) : Correction.Output w := Layout.encode (w := w) none

/-- The cached product and the signed proposal reach the gadget launch.
The other inputs are its layout, fresh suffix, target and cleared
output status. The accepted status comes from the last decision word. -/
def Complete (b : ℕ) (t : Secret w) (u : Target) (f : Tape) (out : Correction.Output w)
    (src : Buffer) (M : Mem) (cache : Buffer) (N : Mem) (last : Buffer) (Y : Mem) :=
  ∀ (draw target coins work dst : Buffer) (blocks : ℕ) (heap : List Alloc),
    let p : Gadget.Entry.Params := ⟨b,w,draw,target,coins,work,dst,blocks,heap⟩
    Online.Input p f u →
    src.Feeds M p.draw (Gadget.Entry.machine p).init 8 ((136+w)*1024) 0 0 →
    cache.Feeds N p.draw (Gadget.Entry.machine p).init 4 1024 0 (WorkLayout.ap w) →
    last.Feeds Y p.draw (Gadget.Entry.machine p).init 4 1
      (WorkLayout.drawStatus w) (WorkLayout.drawStatus w) →
    Online.Executes p t out

/-- The host dispatches only on reached statuses. A failure before
the online phase models the two clears in `sample_pre`. -/
def Loop (b : ℕ) (pub : Public w) (t : Secret w) (u : Target) (f : Tape) (out : Correction.Output w) :
    (n : ℕ) → (Fin n → Tape) → Prop
  | 0, _ => out = cleared w
  | n+1, a => ∀ p : White.Entry.Params, Propose.Input b w p (a 0) →
      Propose.Executes pub t (proposal b w (a 0)) p (fun src M cache N last Y flag =>
        if flag = 4 then Loop b pub t u f out n (Fin.tail a)
        else if flag = 0 then Complete b t u f out src M cache N last Y
        else out = cleared w)

def answer (gen : Generated b pub t) (u : Target) (f : Tape) :
    Option (Generated.Coordinates w) → Correction.Output w
  | none => cleared w
  | some x => Layout.encode (Run.finish gen u x (Gadget.RadixTrace.online b w f))

theorem loop (gen : Generated b pub t) (u : Target) (f : Tape) (n : ℕ) (a : Fin n → Tape) :
    Loop b pub t u f (answer gen u f (Run.first (Run.proposal gen) n (proposal b w ∘ a)).join) n a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Loop,Run.first]
    intro p ready
    apply Propose.run (r := proposal b w (a 0)) gen ready rfl
    intro x src M words cache N product flag matched last Y word
    simp only [Function.comp_apply]
    rcases matched with ⟨yes,rfl⟩ | ⟨short,rfl⟩ | ⟨retry,rfl⟩
    · rw [yes]
      simp only [↓reduceIte, show ¬(0:ℕ) = 4 by decide, Option.join_some]
      intro draw target coins work dst blocks heap params input feed link flag
      obtain ⟨v,h,o,hp⟩ := Online.handoff input
        (flag.read (i := 0) (by decide) word) words feed product link
      exact Online.run gen h o hp
    · rw [short]
      rfl
    · rw [retry]
      exact ih (Fin.tail a)

def Executes (pub : Public w) (t : Secret w) (u : Target) (b : ℕ)
    (v : ByteArray) (out : Correction.Output w) : Prop :=
  Loop b pub t u (Finish.onlineTape b w v) out 128 (Finish.proposalTape b w v)

theorem onTapes (gen : Generated b pub t) (u : Target) (a : Fin 128 → Tape)
    (f : Tape) (r : Run.Tape b w)
    (head : proposal b w ∘ a = r.1) (tail : Gadget.RadixTrace.online b w f = r.2) :
    Loop b pub t u f (Layout.encode (Run.samplePre gen u r)) 128 a := by
  have agree : Layout.encode (Run.samplePre gen u r) =
      answer gen u f (Run.perturb gen r.1) := by
    rw [Run.samplePre,← tail]
    cases Run.perturb gen r.1 <;> rfl
  rw [agree,Run.perturb,← head]
  exact loop gen u f 128 a

/-- Every little-endian tape, including those ending in an abort. -/
theorem onBytes (gen : Generated b pub t) (u : Target) (v : ByteArray) :
    Executes pub t u b v (Layout.output gen u v) := by
  unfold Executes
  simp only [Layout.output,Layout.samplePre,Function.comp_apply]
  exact onTapes gen u _ _ _ (funext (Finish.proposal b w v)) (Finish.online b w v)

/-- Pointwise agreement with the Fixed subcircuit on all of its input bits. -/
theorem preimage (gen : Generated b pub t) (u : Target)
    (r : BitVec (preimageSample b w).circuit.coins) :
    Executes pub t u b (tapeBytes (r.cast (preimageSample_coins b w)).toFin)
      (readOutputBits (((preimageSample b w).circuit.run
        (preimageInput (some (pub,t)) u) r).get .here).data) := by
  rw [Finish.onTape gen u r]
  exact onBytes gen u _

/-- Equality of the laws of the visible status and every signed coefficient. -/
theorem distribution (gen : Generated b pub t) (u : Target) :
    (uniformCoinBytes (preimageBytes b w)).map (Layout.output gen u) =
      ((preimageSample b w).circuit.law (preimageInput (some (pub,t)) u)).map
        (fun y => readOutputBits (y.get .here).data) := by
  rw [← preimageSample_distribution gen u,PMF.map_comp]
  exact congrArg (fun z => (uniformCoinBytes (preimageBytes b w)).map z)
    (funext fun v => (readOutputBits_eq (Layout.output gen u v)).symm)

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sampler

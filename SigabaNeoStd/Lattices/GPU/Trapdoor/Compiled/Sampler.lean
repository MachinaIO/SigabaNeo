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

variable {pub : Public 31} {t : Secret 31} {u : Target} {f : Tape}

def proposal (v : Tape) := Layout.proposal 2 31 (v.window 0 (Layout.perturbWords 2 31))

def cleared : Online.Output := Layout.encode (w := 31) none

/-- The cached product and the signed proposal reach the gadget launch.
The other inputs are its layout, fresh suffix, target and cleared
output status. The accepted status comes from the last decision word. -/
def Complete (t : Secret 31) (u : Target) (f : Tape) (out : Online.Output)
    (src : Buffer) (M : Mem) (cache : Buffer) (N : Mem) (last : Buffer) (Y : Mem) :=
  ∀ p : Gadget.Entry.Params, Online.Input p f u →
    src.Feeds M p.draw (Gadget.Entry.machine p).init 8 171008 0 0 →
    cache.Feeds N p.draw (Gadget.Entry.machine p).init 4 1024 0 Gadget.Entry.apIndex →
    last.Feeds Y p.draw (Gadget.Entry.machine p).init 4 1
      Sum.DecisionFirst.drawStatus Gadget.Entry.statusIndex →
    Online.Executes p t out

/-- The host dispatches only on reached statuses. A failure before
the online phase models the two clears in `sample_pre`. -/
def Loop (pub : Public 31) (t : Secret 31) (u : Target) (f : Tape) (out : Online.Output) :
    (n : ℕ) → (Fin n → Tape) → Prop
  | 0, _ => out = cleared
  | n+1, a => ∀ p : White.Entry.Params, Propose.Input p (a 0) →
      Propose.Executes pub t (proposal (a 0)) p (fun src M cache N last Y flag =>
        if flag = 4 then Loop pub t u f out n (Fin.tail a)
        else if flag = 0 then Complete t u f out src M cache N last Y
        else out = cleared)

def answer (gen : Generated 2 pub t) (u : Target) (f : Tape) :
    Option (Generated.Coordinates 31) → Online.Output
  | none => cleared
  | some x => Layout.encode (Run.finish gen u x (Gadget.Column.online f))

theorem loop (gen : Generated 2 pub t) (u : Target) (f : Tape) (n : ℕ) (a : Fin n → Tape) :
    Loop pub t u f (answer gen u f (Run.first (Run.proposal gen) n (proposal ∘ a)).join) n a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Loop,Run.first]
    intro p ready
    apply Propose.run (r := proposal (a 0)) gen ready rfl
    intro x src M words cache N product flag matched last Y word
    simp only [Function.comp_apply]
    rcases matched with ⟨yes,rfl⟩ | ⟨short,rfl⟩ | ⟨retry,rfl⟩
    · rw [yes]
      simp only [↓reduceIte, show ¬(0:ℕ) = 4 by decide, Option.join_some]
      intro params input feed link flag
      obtain ⟨v,h,o,hp⟩ := Online.handoff input
        (flag.read (i := 0) (by decide) word) words feed product link
      exact Online.run gen h o hp
    · rw [short]
      rfl
    · rw [retry]
      exact ih (Fin.tail a)

def Executes (pub : Public 31) (t : Secret 31) (u : Target) (b : ℕ)
    (v : ByteArray) (out : Online.Output) : Prop :=
  Loop pub t u (Finish.onlineTape b 31 v) out 128 (Finish.proposalTape b 31 v)

theorem onTapes (gen : Generated 2 pub t) (u : Target) (a : Fin 128 → Tape)
    (f : Tape) (r : Run.Tape 2 31)
    (head : proposal ∘ a = r.1) (tail : Gadget.Column.online f = r.2) :
    Loop pub t u f (Layout.encode (Run.samplePre gen u r)) 128 a := by
  have agree : Layout.encode (Run.samplePre gen u r) =
      answer gen u f (Run.perturb gen r.1) := by
    rw [Run.samplePre,← tail]
    cases Run.perturb gen r.1 <;> rfl
  rw [agree,Run.perturb,← head]
  exact loop gen u f 128 a

/-- Every little-endian tape, including those ending in an abort. -/
theorem onBytes (gen : Generated 2 pub t) (u : Target) (v : ByteArray) :
    Executes pub t u 2 v (Layout.output gen u v) := by
  unfold Executes
  simp only [Layout.output,Layout.samplePre,Function.comp_apply]
  exact onTapes gen u _ _ _ (funext (Finish.proposal 2 31 v)) (Finish.online 2 31 v)

/-- Keep the base symbolic in the type of the large circuit tape. -/
theorem preimage {b : ℕ} (hb : b = 2) (gen : Generated b pub t) (u : Target)
    (r : BitVec (preimageSample b 31).circuit.coins) :
    Executes pub t u b (tapeBytes (r.cast (preimageSample_coins b 31)).toFin)
      (readOutputBits (((preimageSample b 31).circuit.run
        (preimageInput (some (pub,t)) u) r).get .here).data) := by
  have go : ∀ v, Executes pub t u b v (Layout.output gen u v) := by
    subst b
    exact onBytes gen u
  rw [← preimageSample_correct gen u r]
  let v := tapeBytes (r.cast (preimageSample_coins b 31)).toFin
  change Executes pub t u b v (readOutputBits (outputBits (Layout.output gen u v)))
  rw [readOutputBits_eq]
  exact go v

/-- Equality of the laws of the visible status and every signed coefficient. -/
theorem distribution (gen : Generated 2 pub t) (u : Target) :
    (uniformCoinBytes (preimageBytes 2 31)).map (Layout.output gen u) =
      ((preimageSample 2 31).circuit.law (preimageInput (some (pub,t)) u)).map
        (fun y => readOutputBits (y.get .here).data) := by
  rw [← preimageSample_distribution gen u,PMF.map_comp]
  exact congrArg (fun z => (uniformCoinBytes (preimageBytes 2 31)).map z)
    (funext fun v => (readOutputBits_eq (Layout.output gen u v)).symm)

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sampler

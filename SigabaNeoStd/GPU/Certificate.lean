import SigabaNeoStd.GPU.CoinTape
import SigabaNeoStd.GPU.PTX.Grid.Semantics
import SigabaNeoStd.GPU.PTX.Block.Semantics

/-! # Hardware refinement of fixed subcircuits

The machine conclusion refers to the artifact decoded from the actual PTX bytes.
It covers every legal memory placement and every initialization of writable storage.
There is an admissible placement even for the largest certified input.
-/
namespace SigabaNeo.Hardware

open Fixed PTX

/-- One ABI v1 invocation with disjoint buffers and explicit output sizes. -/
structure Call (arity : ℕ) (outputs : ℕ := 1) where
  launch : PtxLaunchConfig
  params : List UInt64
  inputs : Fin arity → ByteArray
  outputBytes : Fin outputs → ℕ
  scratchBytes : ℕ := 0

structure Reply (outputs : ℕ) where
  status : UInt32
  views : Fin outputs → ByteArray

def Reply.single (status : UInt32) (view : ByteArray) : Reply 1 := ⟨status, fun _ => view⟩

def Reply.view (r : Reply 1) := r.views 0

variable {a o : ℕ} {Γ Δ : List Ty}

def Call.Fits (c : Call a o) (coinBytes : ℕ) : Prop :=
  (∑ i, ((c.inputs i).size + 8)) + (∑ i, (c.outputBytes i + 8)) + (a + o) * 16 +
    c.params.length * 8 + c.scratchBytes + coinBytes + (68 * 1024 * 1024) < 2 ^ 47

theorem Call.admissible (c : Call a o) {n : ℕ} (h : c.Fits n) :
    ∃ L : PtxHeapLayout a o, AdmissiblePtxLayout c.params.length
      (fun i => (c.inputs i).size) (fun _ => 8) c.outputBytes (fun _ => 8)
      c.scratchBytes n [] L := by
  exact exists_admissible_layout {
    numInputs := a, numOutputs := o, paramCount := c.params.length
    inSizes := fun i => (c.inputs i).size, outSizes := c.outputBytes
    inAligns := fun _ => 8, outAligns := fun _ => 8
    scratchBytes := c.scratchBytes, coinBytes := n
    aligns_valid := ⟨fun _ => ⟨le_rfl, by decide, 3, rfl⟩, fun _ => ⟨le_rfl, by decide, 3, rfl⟩⟩
    aliases_compat := by simp
    footprint_fits := by simpa [Call.Fits] using h }

/-- The theorem statement records the order model used for the proof.
The default quantifies over all executions admitted by Lachesis. -/
inductive ExecutionOrder where
  | lachesis
  | grounded
  | interleaved

def ExecutionOrder.semantics : ExecutionOrder → RelationalSemantics PtxProgram
  | .lachesis => ptxSemantics
  | .grounded => PtxSym.Grid.semantics
  | .interleaved => PtxSym.Block.semantics

def Call.Executes (c : Call a o) (p : PtxProgram) (coins : ByteArray) (r : Reply o)
    (order : ExecutionOrder := .lachesis) : Prop :=
  order.semantics.Terminates p (some c.launch) c.params a o c.inputs (fun _ => 8)
    coins c.outputBytes (fun _ => 8) c.scratchBytes [] r.status r.views

/-- A word-level description of a particular artifact's observable function.
The encoding has to retain the entire typed result. -/
structure Kernel (a : ℕ) (Γ Δ : List Ty) (outputs : ℕ := 1) where
  image : Artifact
  call : Env Γ → Call a outputs
  coinBytes : ℕ
  run : Env Γ → ByteArray → Env Δ
  encode : Env Δ → Reply outputs
  faithful : Function.Injective encode

namespace Kernel

variable (k : Kernel a Γ Δ o) (s : Subcircuit Γ Δ)

/-- In particular, neither decoding nor the existence of an executable memory
layout can be assumed from the caller. -/
def Realizes (order : ExecutionOrder := .lachesis) : Prop :=
  ∃ p : PtxProgram, decodePtx k.image = some p ∧
    ∀ x, (k.call x).Fits k.coinBytes ∧
      ∀ b : ByteArray, b.size = k.coinBytes →
        (k.call x).Executes p b (k.encode (k.run x b)) order

/-- The machine obligation is instantiated by the entry point's calling convention. -/
structure Verified (realization : Prop) : Prop where
  machine : realization
  agreement : Agreement s k.coinBytes k.run

abbrev Correct (order : ExecutionOrder := .lachesis) :=
  k.Verified s (k.Realizes order)

variable {k s} {order : ExecutionOrder} {realization : Prop}

theorem Correct.execution (h : k.Correct s order) :
    ∃ p, decodePtx k.image = some p ∧ ∀ x (r : BitVec s.circuit.coins), (k.call x).Executes p
      (tapeBytes (r.cast h.agreement.coins).toFin) (k.encode (s.circuit.run x r)) order := by
  obtain ⟨p, hp, hm⟩ := h.machine
  refine ⟨p, hp, fun x r => ?_⟩
  rw [← h.agreement.refines x r]
  exact (hm x).2 _ (tapeBytes_size _)

theorem Correct.deterministic (h : k.Correct s order) (det : k.coinBytes = 0) :
    ∃ p, decodePtx k.image = some p ∧ ∀ x, (k.call x).Executes p
      ByteArray.empty (k.encode (s.circuit.run x 0)) order := by
  obtain ⟨p, hp, hm⟩ := h.machine
  refine ⟨p, hp, fun x => ?_⟩
  rw [← h.agreement.noTape det x]
  exact (hm x).2 _ det.symm

theorem Verified.distribution (h : k.Verified s realization) (x : Env Γ) :
    (uniformCoinBytes k.coinBytes).map (k.run x) = s.circuit.law x :=
  h.agreement.distribution x

theorem Verified.readbackLaw (h : k.Verified s realization) (x : Env Γ) :
    (uniformCoinBytes k.coinBytes).map (fun b => k.encode (k.run x b)) =
      (s.circuit.law x).map k.encode := by
  rw [← h.distribution, PMF.map_comp]
  rfl

theorem Verified.pageLaw (h : k.Verified s realization) (x : Env Γ) :
    (uniformCoinBytes k.coinBytes).map (fun b => result (k.run x b)) =
      Fixed.law s.circuit.coins (fun r =>
        s.page.body.eval (bindings x s.page.args s.circuit.coins r)) :=
  h.agreement.pageLaw x

end Kernel
end SigabaNeo.Hardware

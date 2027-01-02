import PE.ExpLUT
import SigabaNeoStd.GPU.Staged.Wiring
import SigabaNeoStd.Lattices.GPU.Runtime.Components

/-! Submission-level GPU refinement for all public indices, algorithms,
input words, and external replies. All arithmetic entries have their own
input and tape theorem. Table parsing belongs to this submission. -/

namespace AdvancedCryptography.ExpLUT.GPU

open SigabaNeo SigabaNeo.Hardware SigabaNeo.Lattices.GPU.Runtime
open SigabaNeo.Circuit.Direct.Compiler
open SigabaNeo.Circuit.Staged (Handles)
open SigabaNeo.Hardware.Staged (Service Entry)
open SigabaNeo.Circuit.RingOps
open Arch

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

def images : List Artifact := [selectArt,widenAddArt,windowDotArt,wideLtArt,bitCountArt]

private theorem hasImages : HasImages images := by
  exact ⟨.head _,.tail _ (.head _),.tail _ (.tail _ (.head _)),
    .tail _ (.tail _ (.tail _ (.head _))),.tail _ (.tail _ (.tail _ (.tail _ (.head _))))⟩

/-- Read public table fields and reject malformed encodings before the
device sees the arithmetic operands. -/
private def parse : Entry images where
  component := TableParse
  execute ps xs cs := .pure (TableParse.meaning ps xs cs)
  correct _ _ _ := Checked.value_pure _

def service : Service images where
  entries := parse :: Components.arithmetic hasImages ++ Hardware.Staged.wiring
  emitter := Event.encoder hasImages

private theorem coverage (s : ℕ) : SupportedProgram (explutCircuit s) (Handles service.library) := by
  simp only [SupportedProgram,Subprograms,explutCircuit,explutRaw,List.mem_cons,List.not_mem_nil,
    or_false,forall_eq_or_imp,forall_eq,Supported,SupportedList,and_true]
  repeat' constructor

noncomputable def backend : GrowingBackend ExpLUT.data.oracle.ops := service.family ExpLUT.data

theorem correct : GrowingCorrect ExpLUT.data backend images :=
  service.correct ExpLUT.data ExpLUT.1.1.2.2 (coverage _)

/-- Execution from the variable-length history of the submitted network. -/
theorem event (κ : ℕ) (name : String) (xs : List (List Bool)) :
    (service.respond (ops := ExpLUT.data.oracle.ops) ⟨ExpLUT.data.circuit,name,κ⟩ xs).plan.Executes
      (Circuit.eventCode (Circuit.Staged.next
        ((ExpLUT.data.network κ name).interact (ops := ExpLUT.data.oracle.ops)
          ⟨ExpLUT.data.circuit,name,κ⟩ (xs.headD [])) xs.tail)) := by
  rw [show (ExpLUT.data.network κ name).interact (ops := ExpLUT.data.oracle.ops)
    ⟨ExpLUT.data.circuit,name,κ⟩ = (Program.mk ExpLUT.data.circuit name κ).runOracle
    from correct.1 κ name]
  exact service.response_execution _ (coverage _) xs

/-- Execution for arbitrary raw frames, including malformed encodings. -/
theorem execution (κ : ℕ) (name : String) (n : ℕ) (x : Fixed.Env [Fixed.padded n]) :
    ((backend κ name).device n x).Executes (Circuit.Staged.signal
      ((ExpLUT.data.network κ name).interact (ops := ExpLUT.data.oracle.ops)
        ⟨ExpLUT.data.circuit,name,κ⟩) n (x.get .here).data) :=
  growing_execution correct κ name n x

theorem read (κ : ℕ) (name : String) (xs : List (List Bool)) :
    (backend κ name).read xs =
      Circuit.eventCode (Circuit.Staged.next
        ((ExpLUT.data.network κ name).interact (ops := ExpLUT.data.oracle.ops)
          ⟨ExpLUT.data.circuit,name,κ⟩ (xs.headD [])) xs.tail) :=
  growing_read correct κ name xs

/-- The single-pass transport and the submitted interaction are the same
tree before choosing a coin law or a stateful oracle. -/
theorem online (κ : ℕ) (name : String) (x : List Bool) :
    service.online (ops := ExpLUT.data.oracle.ops) ⟨ExpLUT.data.circuit,name,κ⟩ x =
      (ExpLUT.data.network κ name).interact (ops := ExpLUT.data.oracle.ops)
        ⟨ExpLUT.data.circuit,name,κ⟩ x :=
  congrFun (correct.2 κ name).2 x

theorem joint (κ : ℕ) (name : String) {σ : Type}
    (o : Fin ExpLUT.data.oracle.ops × List Bool → StateT σ PMF (List Bool))
    (x : List Bool) (s : σ) :
    Cslib.ProbOracleComp.runWith o
      (service.online (ops := ExpLUT.data.oracle.ops) ⟨ExpLUT.data.circuit,name,κ⟩ x) s =
      (Program.mk ExpLUT.data.circuit name κ (ops := ExpLUT.data.oracle.ops)).runWith o x s :=
  growing_joint correct κ name o x s

end AdvancedCryptography.ExpLUT.GPU

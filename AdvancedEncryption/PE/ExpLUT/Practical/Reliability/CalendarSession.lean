import PE.ExpLUT.Practical.Reliability.CalendarCall

/-! Calendar key attempts and extension retries tied to the three external packet stores. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Call
open SpectralSampler Correctness RadixTwo
set_option maxRecDepth 2200

structure Allocation (ns nk ne : ℕ) where
  s : Store ns
  k : Store nk
  e : Store ne

abbrev Buffers (r : ℕ) := Allocation setupWords (keyWords r) encWords

variable {r : ℕ} (g : Policy calendar) (F : FinitePE.BP calendar) (x : Attr calendar) (b : Bool)
    (z : Buffers r)

def input := tape (flatten z.s z.k z.e)

def master := Load.setup (List.ofFn z.s)

def emitted :=
  reply calendar_fits F (master z)
    (fun K T => onInput (g T) (Job.issue r (List.ofFn z.k) F K T))
    (Load.encryptStore (List.ofFn z.e) x b)

def admissible : Policy calendar := fun T => Source.Admitted calendarProfile T 21000
def all : Policy calendar := fun _ => True
def Good := ∀ K T, master z = some (K,T) → g T → admissible T

def body (r : ℕ) := restricted g (calendarBody r)
def machine (r : ℕ) := protocol calendar_fits (body g r)

theorem unfiltered (n : ℕ) : machine all n = calendarProtocol n := by
  exact congrArg (protocol calendar_fits) (unrestricted (calendarBody n))

theorem offsets : (input z).length = (machine g r).tapeLength ∧
    (machine g r).coins (input z) =
      ⟨tape (List.ofFn z.s),tape (List.ofFn z.k),tape (List.ofFn z.e)⟩ := by
  refine stages (C := machine g r) ?_ ?_ ?_ _ _ _
  · exact setup_size
  · exact total_size r
  · exact enc_size

theorem output (hz : Good g z) :
    emitted g F x b z = (machine g r).transcript (wiring calendar_fits F x b) (input z) := by
  have he := Call.transcript calendar_fits (body g r) F x b (input z)
  change (machine g r).transcript _ _ =
    reply _ _ (FinitePE.setup calendar factors ((machine g r).coins (input z)).setup)
      (fun K T => (body g r).run F K T ((machine g r).coins (input z)).keyGen)
      (fun K => enc factors x b K ((machine g r).coins (input z)).enc) at he
  rw [(offsets g z).2] at he
  rw [he,emitted]
  have hm : master z = FinitePE.setup calendar factors (tape (List.ofFn z.s)) :=
    Load.setup_eq _ (by rw [List.length_ofFn])
  rw [← hm]
  cases h : master z with
  | none => simp only [reply]
  | some a =>
    obtain ⟨K,T⟩ := a
    dsimp only [reply,body,restricted]
    rw [Load.enc_eq _ (by rw [List.length_ofFn])]
    by_cases hT : g T
    · rw [allow hT,allow hT,Job.issue_eq _ _ _ _ _ (by rw [List.length_ofFn]) (hz _ _ h hT)]
    · rw [reject hT,reject hT]

theorem checked :
    emitted admissible F x b z =
      (machine admissible r).transcript (wiring calendar_fits F x b) (input z) :=
  output _ _ _ _ _ fun _ _ _ h => h

theorem original (hz : ∀ K T, master z = some (K,T) → admissible T) :
    emitted all F x b z =
      (calendarProtocol r).transcript (wiring calendar_fits F x b) (input z) := by
  rw [← unfiltered]
  exact output _ _ _ _ _ fun K T h _ => hz K T h

theorem correct (hz : Good g z) (auth : F.result x = 0) :
    Verdict b (emitted g F x b z) := by
  rw [output g F x b z hz]
  exact (Correctness.verify calendar_fits (body g r) calendar_safe F x b auth).1 _

#print axioms checked
#print axioms original
#print axioms correct
end Call

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

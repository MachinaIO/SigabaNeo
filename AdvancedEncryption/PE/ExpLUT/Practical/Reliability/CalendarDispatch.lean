import PE.ExpLUT.Practical.Reliability.CalendarRowBlocks
import PE.ExpLUT.Practical.Reliability.CalendarPublicData
import PE.ExpLUT.Practical.Reliability.CalendarDeferred
import PE.ExpLUT.Practical.Reliability.CalendarOutcome

/-! End-to-end dispatch, reference equality and risk bounds for indexed sampling with active-lane queues. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Queued
open Call Correctness
set_option maxRecDepth 2600

def start (l : List Packet) := onInput (Preflight.publicOK l) (setup l)

def deliver (l : List Packet) (x : Attr calendar) (b : Bool) (K : PK calendar) :=
  (secret l).bind fun _ => onInput (Preflight.errorsOK l) (encrypt l x b K)

theorem eager {α : Type} {v : Option α} {p : Prop} (h : v.isSome → p) :
    onInput p v = v := by
  by_cases hp : p
  · exact allow hp
  rw [reject hp]
  cases hv : v with
  | none => rfl
  | some x => exact (hp (h (Option.isSome_iff_exists.mpr ⟨x,hv⟩))).elim

theorem start_eq (l : List Packet) : start l = Load.setup l := by
  rw [start,setup_eq]
  exact eager Preflight.public_of_setup

theorem prior {α β : Type} (v : Option α) (f : α → Option β) :
    (v.bind fun _ => v.bind f) = v.bind f := by
  cases v <;> rfl

theorem deliver_eq (l : List Packet) (x : Attr calendar) (b : Bool) (K : PK calendar) :
    deliver l x b K = Load.encryptStore l x b K := by
  rw [deliver,secret_eq,encrypt_eq,eager Preflight.errors_of_enc]
  rw [Load.encryptStore,Load.encryptFrom]
  exact prior _ _

variable {r : ℕ} (g : Policy calendar) (F : FinitePE.BP calendar) (x : Attr calendar) (b : Bool)
    (z : Buffers r)

/-- Includes eager validation of all deferred producers and the
per-batch active masks. Values at the ring interface are coefficients. -/
def dispatch :=
  reply calendar_fits F (start (List.ofFn z.s))
    (fun K T => onInput (g T) (issue r (List.ofFn z.k) F K T))
    (fun K => deliver (List.ofFn z.e) x b K)

theorem dispatch_eq : dispatch g F x b z = emitted g F x b z := by
  have hk : keyWords r ≤ (List.ofFn z.k).length := by rw [List.length_ofFn]
  simp only [dispatch,emitted,master,start_eq,issue_eq r _ _ _ _ hk,deliver_eq]

theorem exact_tape (hz : Good g z) :
    dispatch g F x b z = (machine g r).transcript (wiring calendar_fits F x b) (input z) :=
  (dispatch_eq g F x b z).trans (Call.output _ _ _ _ _ hz)

theorem joint (r : ℕ) :
    (fairBuffers r).map (dispatch admissible F x b) =
      (machine admissible r).tmJoint (wiring calendar_fits F x b) := by
  rw [← checked_joint,replyLaw]
  exact congrArg (fun f => (fairBuffers r).map f) (funext (dispatch_eq _ F x b))

theorem risk (hr : 23 ≤ r) (auth : F.result x = 0) :
    chance (fairBuffers r) (fun z => excluded z ∨ (dispatch Call.all F x b z).2.2.2 ≠ [b]) ≤
      ENNReal.ofReal (4391/10^18) := by
  simp only [dispatch_eq]
  exact observed_failure F x b hr auth

theorem comparison (r : ℕ) :
    CloseTo ((fairBuffers r).map (dispatch Call.all F x b)) (idealTranscript F x b r)
      (ENNReal.ofReal (304/10^7)) := by
  rw [funext (dispatch_eq (r := r) Call.all F x b)]
  exact observed_tv F x b r

#print axioms dispatch_eq
#print axioms exact_tape
#print axioms joint
#print axioms risk
#print axioms comparison
end Queued

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

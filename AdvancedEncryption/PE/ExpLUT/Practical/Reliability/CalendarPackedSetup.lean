import PE.ExpLUT.Practical.Reliability.CalendarEmbed
import PE.ExpLUT.Practical.Reliability.CalendarColumnBlocks

/-! Setup from the original packed trapdoor loop and projection, with all public producer offsets and preflight retained. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Block
open PackedRing Call
set_option maxRecDepth 3300

abbrev Embedder := Left calendar → Trap calendar → Fin calendar.mB → Big calendar → Big calendar

def publish (make : Embedder) (q : ℕ → Option (R calendar)) (Q : ℕ → Option (Big calendar))
    (T : Trap calendar) : Option (PK calendar × Trap calendar) := do
  let left : Left calendar ← gather fun i => q i.val
  let A : Anchor calendar ← gather fun r => gather fun j => do
    let u ← Q (calendar.mBar+2*(r.val*calendar.mB+j.val))
    return if r.val = 0 then make left T j u else u
  let a := calendar.mBar+4*calendar.mB
  let D : Fin 2 → R calendar ← gather fun j => q (a+j.val)
  let init : Fin 2 → Fin (m calendar) → R calendar ← gather fun r => gather fun j =>
    q (a+2+r.val*m calendar+j.val)
  let b := a+2+2*m calendar
  let helper : Fin 2 → Fin (helpers calendar) → R calendar ← gather fun r => gather fun j =>
    q (b+((j.val/m calendar)*2+r.val)*m calendar+j.val%m calendar)
  let c := b+2*helpers calendar
  let top : Inputs calendar ← gather fun j => q (c+j.val)
  let compact : Fin 2 → Fin (companions calendar) → Big calendar ← gather fun r => gather fun j =>
    Q (c+calendar.ell*m calendar+2*(r.val*companions calendar+j.val))
  return ((A,D,init,helper,top,compact),T)

def reference : Embedder := fun a T j u i =>
  u i + (calendar.p : ZMod calendar.Q) * ((desired a T j i - down calendar u i).val : ℕ)

theorem publish_eq {w : List Bool} {T : Trap calendar} (hm : master factors w = some T)
    (q : ℕ → Option (R calendar)) (Q : ℕ → Option (Big calendar)) :
    publish embedded q Q T = publish reference q Q T := by
  simp only [publish,embedded_eq _ T _ _ hm]
  rfl

variable (l : List Packet)

def masterDraw : Option (Trap calendar) := gather fun i => gather fun j =>
  Queued.noiseDraw l ((i.val*calendar.tau+j.val)*noise) calendar.q calendar.sigmaT none

theorem master_eq (hl : setupWords ≤ l.length) :
    masterDraw l = master factors (tape l) := by
  simp only [masterDraw,PackedRing.master,Queued.noise_eq]
  refine congrArg gather (funext fun i => congrArg gather (funext fun j => ?_))
  exact Load.trap_eq hl _ (by
    have hi : i.val < 265 := i.isLt
    have hj : j.val < 30 := j.isLt
    change i.val*30+j.val < 265*30
    omega)

def setup := (masterDraw l).bind (publish embedded
  (fun i => Queued.publicDraw l (left+i*narrowWords) calendar.q calendar.qPrimes)
  (fun i => Queued.publicDraw l (left+i*narrowWords) calendar.Q (calendar.qPrimes ++ calendar.pPrimes)))

theorem setup_eq (hl : setupWords ≤ l.length) : setup l = Queued.setup l := by
  let q := fun i => Queued.publicDraw l (left+i*narrowWords) calendar.q calendar.qPrimes
  let Q := fun i => Queued.publicDraw l (left+i*narrowWords) calendar.Q
    (calendar.qPrimes ++ calendar.pPrimes)
  change (masterDraw l).bind (publish embedded q Q) = (masterDraw l).bind (publish reference q Q)
  cases h : masterDraw l with
  | none => rw [Option.bind_none,Option.bind_none]
  | some T =>
    rw [Option.bind_some,Option.bind_some]
    rw [master_eq l hl] at h
    exact publish_eq h q Q

def start := onInput (Preflight.publicOK l) (setup l)

theorem start_eq (hl : setupWords ≤ l.length) : start l = FinitePE.setup calendar factors (tape l) := by
  rw [start,setup_eq l hl]
  exact (Queued.start_eq l).trans (Load.setup_eq l hl)

#print axioms publish_eq
#print axioms start_eq
end Block

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

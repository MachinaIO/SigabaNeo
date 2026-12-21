import PE.ExpLUT.Practical.Reliability.CalendarPrepare

/-! Setup, including every independently drawn helper and compressed block, read from a byte store. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Load
def setupFrom (trap q : ℕ → Option (R calendar)) (Q : ℕ → Option (Big calendar)) : Option (PK calendar × Trap calendar) := do
  let T : Trap calendar ← gather fun i => gather fun j =>
    trap (i.val*calendar.tau+j.val)
  let left : Left calendar ← gather fun i => q i.val
  let I : Input calendar := ⟨left,T,0⟩
  let B : Fin calendar.mB → R calendar := Fin.addCases left (right I)
  let A : Anchor calendar ← gather fun r => gather fun j => do
    let u ← Q (calendar.mBar+2*(r.val*calendar.mB+j.val))
    return if r.val = 0 then fun i =>
      u i + (calendar.p : ZMod calendar.Q) * ((B j i - down calendar u i).val : ℕ) else u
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

def setup (l : List Packet) :=
  setupFrom (trapDraw l) (publicNarrow l) (publicWide l)

theorem setup_eq (l : List Packet) (hl : setupWords ≤ l.length) :
    setup l = FinitePE.setup calendar factors (tape l) := by
  obtain ⟨hm,ht,hb,hj,hd,hi,hc⟩ := var_bounds
  have hu := helper_count
  simp (disch := (try simp only [hm,ht,hb,hj,hd,hc,hu]); omega) only
    [setup,setupFrom,trap_eq hl,narrow_eq hl,wide_eq hl,FinitePE.setup,publicBits]

#print axioms setup_eq
end Load

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

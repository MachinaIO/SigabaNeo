import PE.ExpLUT.Practical.Reliability.CalendarPrepare

/-! Enc, including all deferred error draws and the logical cutoff, read from a byte store. -/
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
def encryptFrom (secret : Option (Big calendar)) (err : ℕ → Option (R calendar))
    (bigErr : ℕ → Option (Big calendar)) (x : Attr calendar) (b : Bool) (K : PK calendar) : Option (CT calendar) := do
  let s : Big calendar ← secret
  let A ← gather fun i : Fin calendar.mB => bigErr i.val
  let msg ← err calendar.mB
  let init ← gather fun i : Fin (m calendar) => err (calendar.mB+1+i.val)
  let a := calendar.mB+1+m calendar
  let h ← gather fun i : Fin (helpers calendar) => err (a+i.val)
  let top ← gather fun i : Fin (calendar.ell*m calendar) => err (a+helpers calendar+i.val)
  let c ← gather fun i : Fin (companions calendar) => bigErr (a+helpers calendar+calendar.ell*m calendar+i.val)
  return encrypt K x b s (A,msg,init,h,top,c)

def encryptStore (l : List Packet) :=
  encryptFrom (secretPoly l) (sampleError l calendar.q) (sampleError l calendar.Q)

theorem enc_eq (l : List Packet) (hl : encWords ≤ l.length)
    (x : Attr calendar) (b : Bool) (K : PK calendar) :
    encryptStore l x b K = FinitePE.enc factors x b K (tape l) := by
  obtain ⟨hm,ht,hb,hj,hd,hi,hc⟩ := var_bounds
  have hu := helper_count
  have htj : calendar.ell*m calendar = 120 := rfl
  have hs : errors ≤ l.length := (by decide : errors ≤ encWords).trans hl
  simp (disch := (try simp only [hb,hj,hd,hc,hu]); omega) only
    [encryptStore,encryptFrom,secret_eq l hs,chi_eq hl,FinitePE.enc,encBitsAt]

#print axioms enc_eq
end Load

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

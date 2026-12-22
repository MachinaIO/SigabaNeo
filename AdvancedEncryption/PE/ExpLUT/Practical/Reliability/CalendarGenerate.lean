import PE.ExpLUT.Practical.Reliability.CalendarEvalRows

/-! Recover the deferred ciphertext descriptor from the indexed secret and error addresses before evaluating its packed producers. -/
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
open Call
set_option maxRecDepth 3200

def drawFrom (secret : Option (Big calendar)) (err : ℕ → Option (R calendar))
    (bigErr : ℕ → Option (Big calendar)) (x : Attr calendar) (b : Bool) : Option Query := do
  let s : Big calendar ← secret
  let A ← gather fun i : Fin calendar.mB => bigErr i.val
  let msg ← err calendar.mB
  let init ← gather fun i : Fin (m calendar) => err (calendar.mB+1+i.val)
  let a := calendar.mB+1+m calendar
  let h ← gather fun i : Fin (helpers calendar) => err (a+i.val)
  let top ← gather fun i : Fin (calendar.ell*m calendar) => err (a+helpers calendar+i.val)
  let c ← gather fun i : Fin (companions calendar) => bigErr (a+helpers calendar+calendar.ell*m calendar+i.val)
  return ⟨x,b,s,A,msg,init,h,top,c⟩

def draw (l : List Packet) := drawFrom (Queued.secret l)
  (fun i => Queued.noiseDraw l (errors+i*noise) calendar.q calendar.sigmaChi (some calendar.errorCutoff))
  (fun i => Queued.noiseDraw l (errors+i*noise) calendar.Q calendar.sigmaChi (some calendar.errorCutoff))

variable (l : List Packet) (x : Attr calendar) (b : Bool) (K : PK calendar)

/-- The first bind performs the secret draw. The error preflight covers even
deferred entries. Re-evaluating a draw uses its original addresses. -/
def query :=
  (Queued.secret l).bind fun _ => onInput (Preflight.errorsOK l) (draw l x b)

theorem draw_eq : (draw l x b).map (ct K) = Queued.encrypt l x b K := by
  simp only [draw,drawFrom,Queued.encrypt,Load.encryptFrom,bind,pure,
    Option.map_bind,Function.comp_def,Option.map_some,ct,PackedEval.ciphertext]

theorem gate_map {α β : Type} (p : Prop) (z : Option α) (f : α → β) :
    (onInput p z).map f = onInput p (z.map f) := by
  by_cases h : p
  · rw [allow h,allow h]
  · rw [reject h,reject h,Option.map_none]

theorem query_eq : (query l x b).map (ct K) = Queued.deliver l x b K := by
  simp only [query,Queued.deliver,Option.map_bind,Function.comp_def,gate_map,draw_eq]

theorem generated (hl : encWords ≤ l.length) :
    (query l x b).map (ct K) = FinitePE.enc factors x b K (tape l) := by
  rw [query_eq,Queued.deliver_eq,Load.enc_eq l hl]

#print axioms query_eq
#print axioms generated
end Block

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

import PE.ExpLUT.Practical.Reliability.CalendarSetup
import PE.ExpLUT.Practical.Reliability.CalendarEnc
import PE.ExpLUT.Practical.Reliability.CalendarKey
import PE.ExpLUT.Practical.Reliability.FastComparison

/-! The typed four-stage interface and the exact wire transcript, without an authorization premise. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
open Correctness SpectralSampler
namespace Call

/-- Serialize the complete reply. Encryption still runs when the key
is absent. Both successful and unauthorized queries use real decryption. -/
def serialize (H : Fits p) (F : FinitePE.BP p) (K : PK p) (T : Trap p)
    (k : Option (Key p)) (c : Option (CT p)) : Core.Transcript :=
  ((masterCode H).code.enc (K,T), (keyCode H).put k, (ctCode H).put c,
    match k, c with
    | some a, some z => [decrypt H K F a z]
    | _, _ => [])

def reply (H : Fits p) (F : FinitePE.BP p) (A : Option (PK p × Trap p))
    (key : PK p → Trap p → Option (Key p)) (cipher : PK p → Option (CT p)) : Core.Transcript :=
  match A with
  | none => ([],[],[],[])
  | some (K,T) => serialize H F K T (key K T) (cipher K)

section
variable (H : Fits p) (body : KeyBody p factors)
    (F : FinitePE.BP p) (x : Attr p) (b : Bool)

theorem decode (K : PK p) (T : Trap p) (k : Option (Key p)) (c : Option (CT p)) :
    (protocol H body).dec.eval ((wiring H F x b).decInput
      ((masterCode H).code.enc (K,T)) ((keyCode H).put k) ((ctCode H).put c)) [] =
      (serialize H F K T k c).2.2.2 := by
  have bad := dec_missing H body F x b ((masterCode H).code.enc (K,T)) _ _
    ((keyCode H).length_put k) ((ctCode H).length_put c)
  cases k with
  | none => exact bad (.inr (.inl rfl))
  | some k =>
    cases c with
    | none => exact bad (.inr (.inr rfl))
    | some c => exact dec_eval H body F x b K T k c

theorem dispatch (A : Option (PK p × Trap p)) (k c : List Bool) :
    play H body F x b ((masterCode H).put A) k c =
      reply H F A (fun K T => body.run F K T k) (fun K => enc factors x b K c) := by
  cases A with
  | none => exact no_master H body F x b k c
  | some z =>
    obtain ⟨K,T⟩ := z
    change play _ _ _ _ _ ((masterCode H).code.enc (K,T)) _ _ = _
    dsimp only [play]
    rw [key_eval,enc_eval,decode]
    rfl

theorem transcript (w : List Bool) :
    let a := ((protocol H body).coins w)
    (protocol H body).transcript (wiring H F x b) w =
      reply H F (FinitePE.setup p factors a.setup)
        (fun K T => body.run F K T a.keyGen) (fun K => enc factors x b K a.enc) := by
  let v := (protocol H body).coins w
  have e : (protocol H body).setup.eval [] v.setup =
      (masterCode H).put (FinitePE.setup p factors v.setup) :=
    stage_eval unitCode (masterCode H) (setupBits p) (fun _ => FinitePE.setup p factors) () v.setup
  change play H body F x b ((protocol H body).setup.eval [] v.setup) v.keyGen v.enc = _
  rw [e]
  exact dispatch H body F x b _ _ _
end

/-- An admission rule depends only on the input trapdoor.
It is evaluated before the first anchor computation. -/
abbrev Policy (p : Params) := Trap p → Prop

open Classical in
def onInput {α : Type} (test : Prop) (result : Option α) := if test then result else none

theorem allow {α : Type} {z : Option α} {test : Prop} (h : test) :
    onInput test z = z := by simp [onInput,h]

theorem reject {α : Type} {z : Option α} {test : Prop} (h : ¬test) :
    onInput test z = none := by simp [onInput,h]

def restricted (g : Policy p) (body : KeyBody p factors) : KeyBody p factors where
  bits := body.bits
  run F K T u := onInput (g T) (body.run F K T u)
  sound F K T w u k hs hk := by
    by_cases ht : g T
    · rw [allow ht] at hk
      exact body.sound F K T w u k hs hk
    · rw [reject ht] at hk
      cases hk

theorem unrestricted (body : KeyBody p factors) : restricted (fun _ => True) body = body := by
  cases body
  simp [restricted,onInput]

#print axioms transcript
#print axioms unrestricted
end Call

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

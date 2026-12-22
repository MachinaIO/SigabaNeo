import PE.ExpLUT.Practical.CircuitUniformShipment

/-! Decode the actual bytes emitted by the transducer to the finite
transition system it generated. Decoding is total. Its correctness
contract is for valid generated packets. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Wiring
open Batch (Query encQuery)
open Portable (Shape encShape)
open Turing.MultiTapeTM ComputableTidilyInPolyTime
variable {m n i j k r u : ℕ} {x y z : List Bool} {A : Type} {E : A ↪ List Bool}

def direction (a b : Bool) : SignType := if a then 1 else if b then 0 else -1
def output (a b : Bool) : Option (Option Bool) :=
  if a then some (some b) else if b then some none else none

def readScript : List Bool → Script
  | true :: a :: true :: b :: true :: c :: true :: d :: false :: r =>
    ⟨direction a b,output c d⟩ :: readScript r
  | _ => []

theorem read_one (q : Tick) (l : List Bool) :
    readScript (MultiTapeTM.frame (encTick q) ++ l) = q :: readScript l := by
  rcases q with ⟨_|_|_,_|(_|(_|_))⟩ <;> rfl

theorem read_all (q : Script) : readScript (encScript q) = q := by
  induction q with
  | nil => rfl
  | cons a t ih =>
    change readScript (MultiTapeTM.frame (encTick a) ++ encScript t) = _
    rw [read_one,ih]

def load (x : List Bool) := link (readScript (unframe x))
def payload (x : List Bool) := dropFrame x

theorem unpack (s : Shape) (x : Calibrated.Task) :
    load (shipment s x) = link (prepare s x).1 ∧ payload (shipment s x) = (prepare s x).2 := by
  simp only [load,payload,shipment,encPair_apply,unframe_frame_append,dropFrame_frame_append,
    encBits_apply,read_all,and_self]

theorem execute (s : Shape) (x : Calibrated.Task) :
    (load (shipment s x)).run (payload (shipment s x)) = PMF.pure (Portable.applyShape s x) := by
  rw [(unpack s x).1,(unpack s x).2]
  exact deploy _ _

end Wiring

namespace Public.Policy
variable {D : Public} {c : D.Certificate} (u : D.Policy c) (j : StageId)

def package := Wiring.shipment u.board (u.args j)

theorem checked :
    Wiring.load (u.package j) = u.machine j ∧ Wiring.payload (u.package j) = u.pins j := by
  have e := Wiring.unpack u.board (u.args j)
  rw [package,e.1,e.2]
  refine ⟨?_,rfl⟩
  rw [Wiring.prepare,Wiring.plan]
  dsimp only
  rw [Wiring.script_eq]
  have a : (Wiring.fields (u.args j)).length = Wiring.count u.layout D.fieldWidth (D.schedule.query j) :=
    Wiring.pin_length _ _
  dsimp only
  rw [a]
  rfl

theorem deployed :
    (Wiring.load (u.package j)).run (Wiring.payload (u.package j)) = PMF.pure (u.program j) := by
  rw [(u.checked j).1,(u.checked j).2,u.exact_run]

theorem package_length :
    (u.package j).length = 18*(u.machine j).time+1+(u.pins j).length := by
  have e := Wiring.package_size u.board (u.args j)
  have h := Wiring.unpack u.board (u.args j)
  rw [package,e,←h.1]
  rw [←package,(u.checked j).1]
  rfl

end Public.Policy
end ExpLUTSaved.Uniform

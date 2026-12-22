import PE.ExpLUT.Practical.CircuitUniformBlueprint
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

open RationalTape.Auto (Input encInput registers_pt)

def plan (s : Shape) (x : Calibrated.Task) : Blueprint :=
  (s,x.2.2.2.2,x.1,(fields x).length)

theorem fields_pt : ComputableTidilyInPolyTime fields Calibrated.encTask encBits := by
  have t := snd encUnary Variable.encTask
  have j := t.snd'.snd'.snd'.fst'
  exact j.snd'.cond (j.fst'.cond (const []) (Variable.concat_pt.comp t)) (Variable.active_pt.comp t)

theorem plan_pt {s : A → Shape} {x : A → Calibrated.Task}
    (a : ComputableTidilyInPolyTime s E encShape)
    (b : ComputableTidilyInPolyTime x E Calibrated.encTask) :
    ComputableTidilyInPolyTime (fun t => plan (s t) (x t)) E encBlueprint :=
  prod a (prod b.snd'.snd'.snd'.snd' (prod b.fst' (length_bits_comp (fields_pt.comp b))))

def prepare (s : Shape) (x : Calibrated.Task) :=
  (script (plan s x),fields x)

theorem prepare_pt {s : A → Shape} {x : A → Calibrated.Task}
    (a : ComputableTidilyInPolyTime s E encShape)
    (b : ComputableTidilyInPolyTime x E Calibrated.encTask) :
    ComputableTidilyInPolyTime (fun t => prepare (s t) (x t)) E (encPair encScript encBits) :=
  prod (script_pt.comp (plan_pt a b)) (fields_pt.comp b)

def shipment (s : Shape) (x : Calibrated.Task) :=
  encPair encScript encBits (prepare s x)

theorem compile_pt {s : A → Shape} {x : A → Calibrated.Task}
    (a : ComputableTidilyInPolyTime s E encShape)
    (b : ComputableTidilyInPolyTime x E Calibrated.encTask) :
    ComputableTidilyInPolyTime (fun t => shipment (s t) (x t)) E encBits :=
  (show ComputableTidilyInPolyTime (fun y => encPair encScript encBits y)
      (encPair encScript encBits) encBits from of_eq (fun _ => rfl)).comp (prepare_pt a b)

theorem fixed : Batch.Timed Portable.encSource
    (fun t : Portable.Source => shipment t.1 t.2) :=
  Batch.timed (compile_pt (fst _ _) (snd _ _))

theorem automatic : Batch.Timed (encPair encShape encInput)
    (fun t : Shape × Input => shipment t.1 (RationalTape.Auto.registers t.2)) :=
  Batch.timed (compile_pt (fst _ _) (registers_pt.comp (snd _ _)))

theorem deploy (s : Shape) (x : Calibrated.Task) :
    (link (prepare s x).1).run (prepare s x).2 = PMF.pure (Portable.applyShape s x) :=
  apply s x rfl

theorem package_size (s : Shape) (x : Calibrated.Task) :
    (shipment s x).length = 18*(link (prepare s x).1).time + 1 + (fields x).length := by
  rw [shipment,length_encPair,script_length,encBits_apply]
  change 2*(9*(prepare s x).1.length)+1+(prepare s x).2.length =
    18*(prepare s x).1.length+1+(prepare s x).2.length
  omega

end Wiring
end ExpLUTSaved.Uniform

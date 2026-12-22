import PE.ExpLUT.Practical.CircuitUniformRecoverTime

/-! A polynomial-time transducer producing the complete serialized
zero-work-tape controller from the reusable architecture, stage, schedule,
depth and public register count. No register values are needed. -/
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

abbrev Blueprint := Shape × Query × ℕ × ℕ
abbrev encBlueprint := encPair encShape (encPair encQuery (encPair encUnary encUnary))

def forwardQuery (q : Query) : Query :=
  if q.1.2 then q else (q.1,(false,false),q.2.2)

theorem forwardQuery_pt : ComputableTidilyInPolyTime forwardQuery encQuery encQuery := by
  have p := fst Batch.encMode (encPair Batch.encMode encUnary)
  exact p.snd'.cond id' (prod p (prod (const _) (by fun_prop)))

def renderer (b : Blueprint) := generate b.1 b.2.1 b.2.2.1

theorem render_eq (b : Blueprint) (x : List Bool) :
    renderer b x = Portable.applyShape b.1 (b.2.2.1,[],[],x,forwardQuery b.2.1) := by
  rcases b with ⟨s,⟨⟨_|_,_|_⟩,m,r⟩,t,n⟩ <;>
    simp only [renderer,forwardQuery,generate,Portable.applyShape,call,Portable.Key.call,
      Portable.Key.coins,Variable.active,Variable.concat,List.nil_append,Bool.false_eq_true,↓reduceIte]

theorem renderer_pt : ComputableTidilyInPolyTime
    (fun x : Blueprint × List Bool => renderer x.1 x.2) (encPair encBlueprint encBits) encBits := by
  simp only [render_eq]
  have a := fst encBlueprint encBits
  exact Portable.apply_pt a.fst' (prod a.snd'.snd'.fst'
    (prod (const []) (prod (const []) (prod (snd _ _) (forwardQuery_pt.comp a.snd'.fst')))))

def script (b : Blueprint) : Script :=
  (compiler b.1 b.2.1 b.2.2.1 b.2.2.2).pins.flatMap (getCode b.2.2.2)

def link (q : Script) : Machine := (hardware q).machine q.length

theorem script_pt : ComputableTidilyInPolyTime script encBlueprint encScript := by
  have eq : script = fun b => recover b.2.2.2 (renderer b) := by
    funext b
    exact (recovered (compiler b.1 b.2.1 b.2.2.1 b.2.2.2)).symm
  rw [eq]
  exact recover_pt (F := renderer) renderer_pt (by unfold Depth.Num; fun_prop)

theorem script_machine : Batch.Timed encBlueprint (fun b => encScript (script b)) :=
  Batch.timed ((show ComputableTidilyInPolyTime (fun s => encScript s) encScript encBits
    from of_eq (fun _ => rfl)).comp script_pt)

theorem script_eq (b : Blueprint) :
    link (script b) = engine b.1 b.2.1 b.2.2.1 b.2.2.2 := rfl

theorem script_size (b : Blueprint) :
    (encScript (script b)).length ≤
      9*(24000*(Meter.units b.1 b.2.1 b.2.2.1 b.2.2.2)^2 * (2*b.2.2.2+1)) := by
  rw [script_length]
  let w := compiler b.1 b.2.1 b.2.2.1 b.2.2.2
  let x := List.replicate b.2.2.2 false
  have h := w.time (x := x) (by simp [x])
  have v := Meter.serialized b.1 b.2.1 b.2.2.1 x
  rw [show x.length = b.2.2.2 by simp [x]] at v
  exact Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_right _ v))

end Wiring
end ExpLUTSaved.Uniform

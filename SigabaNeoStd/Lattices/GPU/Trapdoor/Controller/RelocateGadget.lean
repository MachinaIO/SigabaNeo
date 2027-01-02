import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Gadget

/-! # The online draws and their alignment do not depend on device addresses -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver.Sample

open PtxSym
open PtxSym.Block hiding Span
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled Area

set_option maxRecDepth 34000
set_option maxHeartbeats 5000000

variable {s : Shape} {u : Buffers} {B : Bank} {i j n z : ℕ} {t : Modulus}

open Compiled.Gadget

variable (s : Shape) (u v : Buffers) (t : Modulus) (i : ℕ)

private def move (b : Gadget.Stage (gadgetPlan s u t i)) :
    Gadget.Stage (gadgetPlan s v t i) :=
  ⟨b.row,b.i,b.v,b.height,b.scale⟩

private theorem draw_eq (b : Gadget.Stage (gadgetPlan s u t i)) (τ : WordTape) (n : ℕ) :
    (b.draw τ).run n = ((move s u v t i b).draw τ).run n := by
  induction n with
  | zero => funext k; rfl
  | succ n ih =>
    funext k
    rw [Gadget.Draw.run,Gadget.Draw.run,ih]
    rfl

private theorem digit_eq (b : Gadget.Stage (gadgetPlan s u t i)) (τ : WordTape) (k : ℕ) :
    b.digit τ k = (move s u v t i b).digit τ k := by
  unfold Gadget.Stage.digit Gadget.Draw.sample
  rw [draw_eq s u v t i]
  rfl

private theorem move_next (b : Gadget.Stage (gadgetPlan s u t i)) (x : ℕ) :
    move s u v t i (b.next x) = (move s u v t i b).next x := by
  rw [Gadget.Stage.next,Gadget.Stage.next]
  by_cases lt : b.i < (gadgetPlan s u t i).extras
  · have other : (move s u v t i b).i < (gadgetPlan s v t i).extras := lt
    rw [ite_eq_left lt,ite_eq_left other]
    rfl
  have other : ¬(move s u v t i b).i < (gadgetPlan s v t i).extras := lt
  rw [ite_eq_right lt,ite_eq_right other]
  by_cases eq : b.i = (gadgetPlan s u t i).extras
  · have e : (move s u v t i b).i = (gadgetPlan s v t i).extras := eq
    rw [ite_eq_left eq,ite_eq_left e]
    rfl
  · have e : (move s u v t i b).i ≠ (gadgetPlan s v t i).extras := eq
    rw [ite_eq_right eq,ite_eq_right e]
    rfl

private theorem run_eq (τ : WordTape) (n : ℕ) (b : Gadget.Stage (gadgetPlan s u t i))
    (k : ℕ) (f : ℕ → ℕ) :
    Gadget.Stage.run τ n b k f = Gadget.Stage.run τ n (move s u v t i b) k f := by
  induction n generalizing b k f with
  | zero => rfl
  | succ n ih =>
    rw [Gadget.Stage.run,Gadget.Stage.run,digit_eq s u v t i]
    cases (move s u v t i b).digit τ k with
    | none => rfl
    | some d =>
      dsimp only
      rw [ih,move_next]
      rfl

private theorem row_eq (d : Gadget.Data) :
    (gadgetPlan s u t i).row d = (gadgetPlan s v t i).row d := by
  funext k
  unfold Gadget.Plan.row Gadget.Plan.outcome Gadget.Plan.sample
  rw [run_eq s u v t i]
  rfl

private theorem gadget_base (size : u.size = v.size) : gadget s u t i = gadget s v t i := by
  have save : u.save = v.save := by unfold Buffers.save; rw [size]
  funext B
  have digits : (gadgetPlan s u t i).digitsOf (gadgetData s B) =
      (gadgetPlan s v t i).digitsOf (gadgetData s B) := by
    funext k; unfold Gadget.Plan.digitsOf; rw [row_eq s u v t i]
  have code : (gadgetPlan s u t i).code (gadgetData s B) =
      (gadgetPlan s v t i).code (gadgetData s B) := by
    funext k; unfold Gadget.Plan.code; rw [row_eq s u v t i]; rfl
  have edits : (gadgetPlan s u t i).edits (gadgetData s B) =
      (gadgetPlan s v t i).edits (gadgetData s B) := by
    funext k
    unfold Gadget.Plan.edits Gadget.Plan.updates Gadget.Plan.valueEdit Gadget.Plan.value
    have plane : (gadgetPlan s u t i).planeEdit (gadgetData s B) =
        (gadgetPlan s v t i).planeEdit (gadgetData s B) := by
      funext j k z
      unfold Gadget.Plan.planeEdit
      rw [digits]
      rfl
    rw [digits,plane]
    rfl
  simp only [gadget,save,Gadget.Plan.image,Gadget.Plan.flag,edits,code]
  rfl

theorem gadgets_base (size : u.size = v.size) : gadgets s u = gadgets s v := by
  have g : gadget s u = gadget s v := funext fun t => funext fun i => gadget_base s u v t i size
  funext B
  unfold gadgets
  rw [g]

end SigabaNeo.Lattices.GPU.Trapdoor.Driver.Sample

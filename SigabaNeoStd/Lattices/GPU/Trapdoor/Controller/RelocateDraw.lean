import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Decision
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.White

/-! # Changing the base pointers of a proposal -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver.Sample

open PtxSym
open PtxSym.Block hiding Span
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled Area

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

variable {s : Shape} {u : Buffers} {B : Bank} {i j n z : ℕ} {t : Modulus}

open Compiled.White Compiled.Sum.Decide

variable (s : Shape) (u v : Buffers)

private def shiftRound (a : White.Round (whitePlan s u)) : White.Round (whitePlan s v) :=
  ⟨a.tape,a.row,a.index,a.used,a.made⟩

private theorem white_round (n : ℕ) (a : White.Round (whitePlan s u)) :
    White.Round.run n a = White.Round.run n (shiftRound s u v a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [White.Round.run,White.Round.run,ih]
    rfl

theorem white_base (size : u.size = v.size) : white s u = white s v := by
  have eq : (whitePlan s u).row = (whitePlan s v).row := by
    funext τ j
    exact white_round s u v _ ((whitePlan s u).initial τ j)
  have save : u.save = v.save := by unfold Buffers.save; rw [size]
  have words : (whitePlan s u).word = (whitePlan s v).word := by
    funext τ j; unfold White.Plan.word; rw [eq]
  have flag : (whitePlan s u).rowReport = (whitePlan s v).rowReport := by
    funext τ j; unfold White.Plan.rowReport; rw [eq]
  funext B
  simp only [white,save,White.Plan.image,White.Plan.flag,words,flag]
  rfl

private theorem totals (m : Mode) (r : ℕ) (d : Sum.Decide.Data) :
    (decision s u m r).total d = (decision s v m r).total d := by
  have changeBase (n : ℕ) :
      (decision s u m r).context.total s d.parts ((decision s u m r).seed d) n =
      (decision s v m r).context.total s d.parts ((decision s u m r).seed d) n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Context.total,Context.total,ih]; rfl
  exact changeBase _

theorem compare_base (size : u.size = v.size) (m : Mode) (r : ℕ) :
    compare s u m r = compare s v m r := by
  have save : u.save = v.save := by unfold Buffers.save; rw [size]
  have inp : inputs (decision s u m r) = inputs (decision s v m r) := rfl
  funext B
  simp only [compare,save,Sum.Decide.Plan.image,Sum.Decide.Plan.selected,inp,totals s u v m r]
  rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Driver.Sample

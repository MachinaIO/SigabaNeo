import PE.ExpLUT.Practical.CircuitUniformInterfaces

/-! Recover the exact sequence of instructions for a projection by
running the renderer on the two constant words and the unit vectors.
This equivalence makes script generation a polynomial-time machine
computation without any generic function lookup. -/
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

def unitAt (n i : ℕ) := (List.range n).map (fun j => decide (j = i))

def seek (i : ℕ) : Script :=
  List.replicate i right ++ [send none] ++ List.replicate i left

def select (n : ℕ) (f : Render) (j : ℕ) : Script :=
  if (f (List.replicate n false)).getD j false then [send (some true)]
  else if (f (List.replicate n true)).getD j false then
    (List.range n).flatMap fun i => if (f (unitAt n i)).getD j false then seek i else []
  else [send (some false)]

def recover (n : ℕ) (f : Render) : Script :=
  (List.range (f (List.replicate n false)).length).flatMap (select n f)

theorem unique (h : i < n) :
    ((List.range n).flatMap fun j => if i = j then seek j else []) = seek i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    by_cases e : i = n
    · subst i
      have a : ((List.range n).flatMap fun j => if n = j then seek j else []) = [] := by
        apply List.flatMap_eq_nil_iff.mpr
        intro j a
        exact ite_eq_right (List.mem_range.mp a).ne'
      rw [a,ite_eq_left rfl,List.nil_append]
    · rw [ite_eq_right e,List.append_nil,ih (by omega)]

theorem at_slot {f : Render} (w : Wired n f) (h : j < w.pins.length) :
    select n f j = getCode n w.pins[j] := by
  have a (x : List Bool) (l : x.length = n) :
      (f x).getD j false = get x w.pins[j] := by
    rw [←w.valid _ l]
    simp [List.getD,List.getElem?_eq_getElem (by simpa using h : j < (w.pins.map (get x)).length)]
  unfold select
  simp only [a _ (List.length_replicate),a (unitAt n _) (by simp [unitAt])]
  cases w.pins[j] with
  | inl b => cases b <;> rfl
  | inr i =>
    by_cases e : i < n
    · simp only [get,getCode,List.getD,unitAt,List.getElem?_eq_getElem
        (by simpa using e : i < (List.replicate n false).length),List.getElem?_eq_getElem
        (by simpa using e : i < (List.replicate n true).length),List.getElem_replicate,
        Option.getD_some, Bool.false_eq_true,↓reduceIte]
      simp only [List.getElem?_map,List.getElem?_eq_getElem (by simpa using e :
        i < (List.range n).length),List.getElem_range,Option.map_some,Option.getD_some,
        decide_eq_true_eq]
      rw [ite_eq_left e]
      exact unique e
    · simp [get,getCode,List.getD,e]

theorem recovered {f : Render} (w : Wired n f) :
    recover n f = w.pins.flatMap (getCode n) := by
  rw [recover,←w.size (List.length_replicate)]
  have m : (List.range w.pins.length).map (fun i => (w.pins[i]?).getD (.inl false)) = w.pins := by
    apply List.ext_getElem
    · simp
    intro i h e
    simp [List.getElem?_eq_getElem e]
  calc
    _ = (List.range w.pins.length).flatMap (fun i => getCode n ((w.pins[i]?).getD (.inl false))) := by
      apply List.flatMap_congr
      intro i h
      have e := List.mem_range.mp h
      rw [at_slot w e,List.getElem?_eq_getElem e,Option.getD_some]
    _ = _ := by simpa only [List.flatMap_map] using congrArg (List.flatMap (getCode n)) m

end Wiring
end ExpLUTSaved.Uniform

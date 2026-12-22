import PE.ExpLUT.Practical.CircuitUniformRecover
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

def digit (x : Tick) : List Bool :=
  (match x.dir with
    | .neg => [false,false]
    | .zero => [false,true]
    | .pos => [true,false]) ++
  (match x.emit with
    | none => [false,false]
    | some none => [false,true]
    | some (some b) => [true,b])

def encTick : Tick ↪ List Bool :=
  ⟨digit,by
    rintro ⟨_|_|_,_|(_|b)⟩ ⟨_|_|_,_|(_|d)⟩ h <;> simp_all [digit]⟩

abbrev encScript := encList encTick

theorem script_length (q : Script) : (encScript q).length = 9*q.length := by
  have d (x : Tick) : (encTick x).length = 4 := by
    rcases x with ⟨_|_|_,_|(_|b)⟩ <;> rfl
  rw [encScript,length_encList]
  induction q with
  | nil => simp
  | cons x l ih => rw [List.map_cons,List.sum_cons,d,List.length_cons]; omega

open Depth (Num)
variable {a b : A → ℕ}
theorem unit_pt (v : Num E a) (w : Num E b) :
    ComputableTidilyInPolyTime (fun x => unitAt (a x) (b x)) E encBits :=
  Binary.mapBits (f := fun x j => decide (j = b x)) v
    (decide_eq' (snd _ _) (w.comp (fst _ _)))

theorem seek_pt (v : Num E a) :
    ComputableTidilyInPolyTime (fun x => seek (a x)) E encScript :=
  listAppend' (listAppend' (replicate v (const right)) (const _)) (replicate v (const left))

variable {F : A → Render}
  (h : ComputableTidilyInPolyTime (fun z : A × List Bool => F z.1 z.2) (encPair E encBits) encBits)
include h

theorem select_pt (v : Num E a) (w : Num E b) :
    ComputableTidilyInPolyTime (fun x => select (a x) (F x) (b x)) E encScript := by
  have test (l : Bool) := bitsGetDWithInput (h.comp (prod id' ((bitsReplicate l).comp v))) w false
  refine (test false).cond (const _) ((test true).cond ?_ (const _))
  apply flatMapWithInput (f := fun x i =>
    if (F x (unitAt (a x) i)).getD (b x) false then seek i else []) (range.comp v)
  have f := fst E encUnary
  have u := h.comp (prod f (unit_pt (v.comp f) (snd _ _)))
  exact (bitsGetDWithInput u (w.comp f) false).cond (seek_pt (snd _ _)) (const _)

theorem recover_pt (v : Num E a) :
    ComputableTidilyInPolyTime (fun x => recover (a x) (F x)) E encScript := by
  have l := length_bits_comp (h.comp (prod id' ((bitsReplicate false).comp v)))
  apply flatMapWithInput (f := fun x i => select (a x) (F x) i) (range.comp l)
  have z := fst E encUnary
  exact select_pt (F := fun y : A × ℕ => F y.1)
    (h.comp (prod (z.comp (fst _ _)) (snd _ _))) (v.comp z) (snd _ _)

end Wiring
end ExpLUTSaved.Uniform

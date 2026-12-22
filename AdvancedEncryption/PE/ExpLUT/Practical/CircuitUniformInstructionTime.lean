import PE.ExpLUT.Practical.CircuitUniformChain
/-! Closure rules for machines that write the actual serialized gates
of a list of binary instructions. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Depth
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
open Batch FinitePE
open SigabaNeo.Tape.Reject (msbBits length_msbBits)
variable {i j m n a b z u v t r : ℕ} {s : Mem}

open Turing.MultiTapeTM ComputableTidilyInPolyTime Batch.Macro
variable {α β : Type} {E : α ↪ List Bool} {D : β ↪ List Bool}
variable {f g : α → List Bin} {d e l : α → ℕ}

def Emits (E : α ↪ List Bool) (f : α → List Bin) :=
  ComputableTidilyInPolyTime (fun x => (f x).flatMap Bin.bits) E encBits

abbrev Num (E : α ↪ List Bool) (d : α → ℕ) := ComputableTidilyInPolyTime d E encUnary
theorem Emits.pre (h : Emits E f) {u : β → α} (w : ComputableTidilyInPolyTime u D E) :
    Emits D (fun x => f (u x)) := by
  unfold Emits at *
  exact h.comp w

theorem Emits.cat (p : Emits E f) (q : Emits E g) : Emits E (fun x => f x ++ g x) := by
  simp only [Emits,List.flatMap_append]
  exact bitsAppend p q

theorem Emits.one (a : Num E d) (b : Num E e) (t : Recipe.Table) (u : Num E l) :
    Emits E (fun x => [⟨d x,e x,t,l x⟩]) := by
  simp only [Emits,List.flatMap_cons,List.flatMap_nil,List.append_nil,Bin.bits]
  exact bitsAppend (bitsAppend (bitsAppend (const _) (unary_pt.comp a))
    (bitsAppend (const _) (unary_pt.comp b))) (bitsAppend (const _) (unary_pt.comp u))

theorem Emits.alt {b : α → Bool} (t : ComputableTidilyInPolyTime b E encBool)
    (p : Emits E f) (q : Emits E g) : Emits E (fun x => if b x then f x else g x) := by
  unfold Emits
  have r (x : α) : (if b x then f x else g x).flatMap Bin.bits =
      if b x then (f x).flatMap Bin.bits else (g x).flatMap Bin.bits := by split <;> rfl
  simp only [r]
  exact t.cond p q

theorem Emits.each {l : α → List β} {b : α → β → List Bin}
    (h : ComputableTidilyInPolyTime l E (encList D))
    (p : Emits (encPair E D) (fun x => b x.1 x.2)) :
    Emits E (fun x => (l x).flatMap (b x)) := by
  simp only [Emits,List.flatMap_assoc]
  exact flatMapToBitsWithInput h p

theorem Emits.forAll {b : α → ℕ → List Bin} (h : Num E d)
    (p : Emits (encPair E encUnary) (fun x => b x.1 x.2)) :
    Emits E (fun x => (List.range (d x)).flatMap (b x)) :=
  Emits.each (range.comp h) p

theorem Emits.block (xs : List β) (b : α → β → Bin)
    (p : ∀ i, Emits E (fun x => [b x i])) :
    Emits E (fun x => xs.map (b x)) := by
  induction xs with
  | nil => exact const _
  | cons i l ih => exact (p i).cat ih

theorem Emits.moves (h : Num E d) (xs : List Bin) :
    Emits E (fun x => xs.map (Bin.move (d x))) := by
  apply Emits.block
  intro i
  exact Emits.one (unary_add.comp (prod h (const i.a))) (unary_add.comp (prod h (const i.b)))
    i.fn (unary_add.comp (prod h (const i.dst)))

end ExpLUTSaved.Uniform.Depth

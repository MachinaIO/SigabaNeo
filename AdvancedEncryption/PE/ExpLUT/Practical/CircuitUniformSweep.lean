import PE.ExpLUT.Practical.CircuitUniformTableBits
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace RationalTape.Auto
open Turing.MultiTapeTM ComputableTidilyInPolyTime
open Tables
open PreimageSampling FixedPoint
open ExpLUTSaved.KeyNet (gpvWidth)
open ExpLUTSaved.CDT (U)
variable {A : Type} {E : A ↪ List Bool}
variable {p : Params} {n b d i j s : A → ℕ} {q : A → List ℕ}

def greatest (l : List ℕ) := l.foldl max 0

theorem fold_iff (l : List ℕ) (b c : ℕ) :
    l.foldl max b ≤ c ↔ b ≤ c ∧ ∀ x ∈ l, x ≤ c := by
  induction l generalizing b with
  | nil => simp
  | cons x l ih => simp [ih,and_assoc]

theorem greatest_iff (l : List ℕ) (m : ℕ) : greatest l ≤ m ↔ ∀ x ∈ l, x ≤ m := by
  simp [greatest,fold_iff]

theorem greatest_pt : Unary (encList encUnary) greatest := by
  refine foldl' (encA := encUnary) (encL := encList encUnary) (encB := encUnary)
    (list := id) (init := fun _ => 0) (step := max)
    (by fun_prop) (const 0) unary_max (B := fun l => (encList encUnary l).length)
    .self (fun l i _ => ?_)
  simp only [encUnary_apply,List.length_replicate,id]
  apply (greatest_iff _ _).mpr
  intro x hx
  simpa only [encUnary_apply,List.length_replicate] using
    SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
      l x (List.mem_of_mem_take hx)

def sweep (n : ℕ) (f : ℕ → ℕ) := greatest ((List.range n).map f)

theorem sweep_iff (m n : ℕ) (f : ℕ → ℕ) : sweep n f ≤ m ↔ ∀ i : Fin n, f i.val ≤ m := by
  simp only [sweep,greatest_iff,List.mem_map,List.mem_range]
  constructor
  · exact fun a i => a _ ⟨_,i.isLt,rfl⟩
  · rintro a _ ⟨i,h,rfl⟩
    exact a ⟨i,h⟩

theorem sweep_pt {f : A → ℕ → ℕ} (hn : Unary E n)
    (g : Unary (encPair E encUnary) (fun x => f x.1 x.2)) :
    Unary E (fun a => sweep (n a) (f a)) :=
  greatest_pt.comp (mapWithInput (range.comp hn) g)

theorem size_pt (a : Bin E n) : Unary E (fun i => (n i).size) :=
  ComputableInPolyTime.binary_size.tidy.comp a

theorem mag_pt {x : A → ℤ} (a : ComputableTidilyInPolyTime x E encIntBin) :
    Unary E (fun i => (x i).natAbs.size) :=
  size_pt (ComputableInPolyTime.intBin_natAbs.tidy.comp a)

def bitsG (d β : ℕ) := sweep d fun j => max (β^j).size (series β j).size
theorem bitsG_pt (hd : Unary E d) (hb : Bin E b) :
    Unary E (fun x => bitsG (d x) (b x)) := by
  unfold bitsG
  apply sweep_pt hd
  exact unary_max.comp (prod (size_pt (binary_pow' (hb.comp (fst _ _)) (snd _ _)))
    (size_pt (series_pt (hb.comp (fst _ _)) (snd _ _))))

theorem bitsG_eq (p : Params) : bitsG p.digitsPerLimb p.betaG = gpvWidth p := by
  have e (i : ℕ) : series p.betaG i = GPV.normSq p i := by
    rw [GPV.normSq,←List.toFinset_range,List.sum_toFinset _ List.nodup_range]
    rfl
  apply le_antisymm
  · rw [bitsG,sweep_iff]
    intro i
    rw [e]
    exact Finset.le_sup (f := fun a : Place p =>
      max (p.betaG^a.val).size (GPV.normSq p a.val).size) (Finset.mem_univ i)
  · apply Finset.sup_le
    intro i _
    rw [←e]
    exact (sweep_iff _ p.digitsPerLimb (fun j => max (p.betaG^j).size (series p.betaG j).size)).mp le_rfl i

end RationalTape.Auto
end ExpLUTSaved.Uniform

import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetJob
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetDigitStore
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Read

/-!
# The memory after the digit stores of one coefficient

The lane leader of a coefficient stores each accepted digit to its gadget row of `out->x`.
`Job.Saved` states that a row holds a given signed word, and `Job.Above` that the rows from
some position on keep whatever they held.

The memory after a store is the old one with the concrete image `Buffer.image` on exactly
the bytes of the stored rows. The final remainder uses the same store as other digits.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Job
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open Entry (Params Id coeff lane rows)
open Octet (region)

variable {p : Params} {k : ℕ} {M N K : Mem}

/-- Row `i` of the coefficient holds the signed word `x`. -/
def Saved (_ : Job p k) (M : Mem) (i : ℕ) (x : ℤ) :=
  ∀ t : Id p, coeff t = k → lane t = 0 → p.out.initialized M 8 (Row.word t i) (ofInt 64 x)

/-- The rows from `i` on hold in `N` whatever they hold in `M`. -/
def Above (j : Job p k) (M N : Mem) (i : ℕ) :=
  ∀ r, i ≤ r → ∀ x, j.Saved M r x → j.Saved N r x

/-- A scalar draw keeps every saved row. -/
theorem Saved.preserves {j : Job p k} {i : ℕ} {x : ℤ} (h : Preserves M N)
    (s : j.Saved M i x) : j.Saved N i x :=
  fun t ht h0 => h.field (s t ht h0)

theorem Above.refl (j : Job p k) (M : Mem) (i : ℕ) : j.Above M M i := fun _ _ _ s => s

theorem Above.trans {j : Job p k} {i : ℕ} (h : j.Above M K i) (g : j.Above K N i) :
    j.Above M N i := fun r hr x s => g r hr x (h r hr x s)

theorem Above.mono {j : Job p k} {i n : ℕ} (h : j.Above M N i) (hn : i ≤ n) :
    j.Above M N n := fun r hr x s => h r (hn.trans hr) x s

/-- A scalar draw keeps all the rows. -/
theorem Above.preserves (j : Job p k) (h : Preserves M N) (i : ℕ) : j.Above M N i :=
  fun _ _ _ s => s.preserves h

/-- The bytes of the rows in `S` on the lane leader and nothing on the other lanes. -/
def marked (S : ℕ → Prop) (t : Id p) : WriteSet :=
  fun l => lane t = 0 ∧ ∃ d, S d ∧ p.out.field 8 (Row.word t d) l

theorem marked_target (i : ℕ) :
    (fun t : Id p => DigitStore.target t i) = marked (· = i) := by
  funext t l
  by_cases h : lane t = 0
  · rw [DigitStore.target,ite_eq_left h]
    exact propext ⟨fun f => ⟨h,_,rfl,f⟩,fun ⟨_,_,e,f⟩ => e ▸ f⟩
  · rw [DigitStore.target,ite_eq_right h]
    exact propext ⟨fun f => f.elim,fun f => h f.1⟩

/-- The leader stores `v d` to every row `d` in `S`: the new memory is the concrete image
on exactly the stored bytes, and every other row keeps its word. -/
theorem put (j : Job p k) (M : Mem) (S : ℕ → Prop) (hS : ∀ d, S d → d < p.width)
    (v : ℕ → ℤ) :
    ∃ N, Octet.Change j.goal M N (marked S) ∧ (∀ d, S d → j.Saved N d (v d)) ∧
      ∀ d, ¬S d → ∀ x, j.Saved M d x → j.Saved N d x := by
  classical
  let f : ℕ → ℕ := fun w => ofInt 64 (v ((w-(rows+k))/1024))
  let N : Mem := fun l => if region k (marked (p := p) S) l then p.out.image 8 f l else M l
  have at_ : ∀ t : Id p, coeff t = k → ∀ d, f (Row.word t d) = ofInt 64 (v d) := by
    intro t ht d
    show ofInt 64 (v ((Row.word t d-(rows+k))/1024)) = _
    rw [Row.word,ht,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by decide)]
  refine ⟨N,⟨?_,fun l no => (ite_eq_right no).symm⟩,?_,?_⟩
  · rintro t - l ⟨h0,d,hd,w⟩
    exact .inr ⟨h0,d,hS d hd,.inr w⟩
  · intro d hd t ht h0
    rw [← at_ t ht d]
    refine Buffer.readImage (by rw [at_ t ht d]; exact Hint.lo_lt _) fun l w => ?_
    exact ite_eq_left ⟨t,ht,h0,d,hd,w⟩
  · intro d hd x s t ht h0
    obtain ⟨bound,old⟩ := s t ht h0
    refine ⟨bound,fun a ha => Eq.trans (ite_eq_right ?_) (old a ha)⟩
    rintro ⟨u,hu,-,e,he,w⟩
    exact hd ((Row.word_unique (j.act hu) (j.act ht) w ⟨a,ha,rfl⟩).2 ▸ he)

theorem store (j : Job p k) (M : Mem) (i : ℕ) (hi : i < p.width) (x : ℤ) :
    ∃ N, Octet.Change j.goal M N (fun t => DigitStore.target t i) ∧ j.Saved N i x ∧
      ∀ d, d ≠ i → ∀ y, j.Saved M d y → j.Saved N d y := by
  rw [marked_target]
  obtain ⟨N,c,h,r⟩ := j.put M (· = i) (fun _ e => e.symm ▸ hi) (fun _ => x)
  exact ⟨N,c,h _ rfl,r⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Job

import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetJob
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetDigitGuard
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetDeparture
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Read

/-!
# Publishing the rows of one coefficient of `gadget_kernel`

Every lane of a coefficient arrives at instruction 30 with its range flag
and its verdict. The leader then serves all rows of the coefficient.

* After a successful draw the rows of `out->x` hold the sampled digits.
* After a failed draw the leader reports its status and clears the rows, so
  that the published digits are all zero.

In both cases the residues of the digits and the sums of the digits with the
perturbation are the image of the coefficient.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.Trapdoor.MP12 (ZV)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open Entry (Params Id machine coeff lane)
open Octet (region)

/-- The rows of coefficient `k` after its leader has served the digits `z`:
the residues of the digits in the work buffer and the sums of the digits with
the perturbation in `out->x`. -/
def Published (p : Params) (a : Values) (k : ℕ) (z : ZV p.width) (N : Mem) : Prop :=
  ∀ i : Fin p.width,
    Post.Reduced p k N i.val (z i) ∧
    p.out.initialized N 8 (Entry.rows+k+1024*i.val)
      ((ofInt 64 (z i)+a.noise (Entry.rows+k+1024*i.val)) % 2^64)

variable {p : Params} {k : ℕ} {t : Id p} {M K : Mem} {f : Tape} {a : Values}

open Classical in
/-- The memory after the last paths of a coefficient: the expected image on
the published rows and the memory on arrival elsewhere. -/
noncomputable def Job.final (j : Job p k) (M : Mem) : Mem :=
  fun l => if region (p := p) k Space.published l then j.image l else M l

private theorem Job.landed (j : Job p k) {b : Buffer} {w i v : ℕ} (M : Mem)
    (m : b.initialized j.image w i v)
    (own : ∀ l, b.field w i l → region (p := p) k Space.published l) :
    b.initialized (j.final M) w i v := by
  refine ⟨m.1,fun c hc => ?_⟩
  have e : j.final M (.heap b.slot (b.offset+w*i+c)) = j.image (.heap b.slot (b.offset+w*i+c)) :=
    ite_eq_left (own _ ⟨c,hc,rfl⟩)
  exact e.trans (m.2 c hc)

/-- The rows of a leader before and after its output loop. The loop starts
from a memory `K` that holds the digits `d` and the proposal. -/
private theorem data {j : Job p k} {d : ZV p.width} (setup : Setup p f a) (inputs : Inputs p M)
    (image : Published p a k d j.image) (ht : coeff t = k) (lead : lane t = 0)
    (bound : ∀ i, -2^63 ≤ d i ∧ d i < 2^63)
    (words : ∀ i : Fin p.width, p.out.initialized K 8 (Row.word t i.val) (ofInt 64 (d i)))
    (same : ∀ l, (∃ i, p.draw.field 8 i l) → K l = M l) :
    Post.Data t K (j.final M) := by
  subst ht
  refine ⟨j.separate.out_draw,j.separate.work_out,j.separate.work_draw,j.act rfl,
    setup.input.bounded.width.2,setup.input.admit,setup.work,setup.rows,setup.draw,fun i hi => ?_⟩
  have m := setup.noise i hi (coeff t) (j.act rfl)
  refine ⟨d ⟨i,hi⟩,a.noise (Row.word t i),bound ⟨i,hi⟩,words ⟨i,hi⟩,
    ⟨m.1,fun b hb => ?_⟩,?_,?_⟩
  · exact (same _ ⟨_,b,hb,rfl⟩).trans
      ((inputs _ (.inr (.inr (.inr (.inr ⟨_,b,hb,rfl⟩))))).symm.trans (m.2 b hb))
  · intro r hr
    exact j.landed M ((image ⟨i,hi⟩).1 r hr) fun l h => ⟨t,rfl,lead,i,hi,.inl ⟨r,hr,h⟩⟩
  · exact j.landed M (image ⟨i,hi⟩).2 fun l h => ⟨t,rfl,lead,i,hi,.inr h⟩

/-- The last paths of a coefficient. Every lane arrives at instruction 30
with the range flag `c`. After a successful draw `o = some z` the rows of the
leader hold the digits `z`. After a failed draw the leader reports
`verdict c a.status`, clears its rows and publishes the digits zero. -/
theorem Job.publish {j : Job p k} {o : Option (ZV p.width)} {c : UInt64}
    (setup : Setup p f a) (inputs : Inputs p M)
    (image : Published p a k (o.getD 0) j.image)
    (valid : ∀ z, o = some z → ∀ i, |z i| ≤ (limit p.base : ℤ))
    (saved : ∀ z, o = some z → ∀ i : Fin p.width, ∀ t : Id p, coeff t = k → lane t = 0 →
      p.out.initialized M 8 (Row.word t i.val) (ofInt 64 (z i)))
    (res : ∀ t, coeff t = k →
      j.result t = if lane t = 0 ∧ o.isNone then Status.verdict c a.status else 0)
    (le : ∀ t, coeff t = k → j.result t ≤ j.cap)
    (hc : o.isSome → c = 0) :
    Octet.Complete j.goal M
      (fun t s => Abs s 30 (Context.complete t c (if o.isNone then 1 else 0))) := by
  refine Octet.Complete.finish (B := Space.published) (N := j.final M)
    ⟨fun _ _ l h => .inr h,fun l n => (ite_eq_right n).symm⟩ ?_ (fun l h => ⟨h,ite_eq_left h⟩)
  intro t s ht hs
  change Maximum.Run (machine p) (· = t) 0 (Status.status p) j.cap j.result
    (Space.read t) (Space.published t) ⟨fun _ => s,M⟩ (j.final M)
  have ro : ∀ n i, Space.read t (.byte n none i) := fun n i => .inl (.inl ⟨n,i,rfl⟩)
  have apart := j.separate.apart (j.act ht)
  by_cases lead : lane t = 0
  · have both : Space.published t = Post.both t :=
      funext fun l => propext ⟨fun h => h.2,fun h => ⟨lead,h⟩⟩
    have init : ∀ n i, M (.byte n none i) = (machine p).init (.byte n none i) :=
      fun n i => (inputs _ (.inl ⟨n,i,rfl⟩)).symm
    have sep : ∀ l, Post.both t l → ¬(Status.status p).owns l :=
      fun l h => j.separate.sep (j.act ht) l (.inr ⟨lead,h⟩)
    rw [both]
    cases o with
    | some z =>
      obtain rfl := hc rfl
      have hs : Abs s 30 (Context.complete t 0 0) := hs
      exact Departure.success (x := ⟨fun _ => s,M⟩) setup.input.bounded setup.work_addr ro
        (Space.source lead) init hs lead
        (data setup inputs image ht lead (fun i => Gadget.Guard.signed (valid z rfl i))
          (fun i => saved z rfl i t ht lead) (fun _ _ => rfl))
        ((res t ht).trans (ite_eq_right (by simp))) sep apart (le t ht)
    | none =>
      classical
      let K : Mem := fun l =>
        if Clear.cleared t l then p.out.image 8 (fun _ => 0) l else M l
      have zeros : ∀ i < p.width, p.out.initialized K 8 (Row.word t i) 0 := fun i hi =>
        Buffer.readImage (f := fun _ => 0) (i := Row.word t i) (Nat.two_pow_pos _)
          fun l h => ite_eq_left ⟨i,hi,h⟩
      have hs : Abs s 30 (Context.complete t c 1) := hs
      have zero : ofInt 64 (0 : ℤ) = 0 := by simp [ofInt]
      refine Departure.failure (x := ⟨fun _ => s,M⟩) (K := K) setup.input setup.work_addr
        setup.out (Nat.le_refl _) ro
        (fun _ l h => .inl (.inr (.inr (.inr (.inl ⟨_,h⟩))))) (Space.source lead) init
        (fun _ l h => (inputs _ (.inr (.inr (.inr (.inl ⟨_,h⟩))))).symm) hs lead
        (data setup inputs image ht lead (fun i => ?_) (fun i => ?_) ?_) zeros
        (fun l n => ite_eq_right n) ((res t ht).trans (ite_eq_left ⟨lead,rfl⟩)) sep apart (le t ht)
      · change -2^63 ≤ (0 : ℤ) ∧ (0 : ℤ) < 2^63
        omega
      · change p.out.initialized K 8 (Row.word t i.val) (ofInt 64 (0 : ℤ))
        rw [zero]
        exact zeros i.val i.isLt
      · rintro l ⟨_,h⟩
        exact ite_eq_right fun ⟨_,_,e⟩ => Buffer.apart h (Buffer.disjoint j.separate.out_draw e)
  · have none : Space.published t = blank :=
      funext fun l => propext ⟨fun h => lead h.1,False.elim⟩
    rw [none]
    exact Departure.follower (x := ⟨fun _ => s,M⟩) hs lead
      ((res t ht).trans (ite_eq_right fun h => lead h.1)) apart (le t ht)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

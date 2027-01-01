import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetStatusWord
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetShuffleSites
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetBallotSites
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientRound
import SigabaNeoStd.GPU.PTX.Block.MaximumSequence
import SigabaNeoStd.GPU.PTX.Block.LaneSet

/-!
# Composing the phases of one coefficient

A lane may already have written a digit before the next ballot. Its
ordinary steps are carried forward to the next real exchange or to its
exit. In particular, loop heads do not introduce synthetic barriers.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Octet
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open Entry (Params Id machine coeff lane)
open Broadcast (group)

variable {p : Params} {k : ℕ}

/-- Bytes used by a group of eight lanes. -/
def region (k : ℕ) (a : Id p → WriteSet) : WriteSet :=
  fun l => ∃ t, coeff t = k ∧ a t l

/-- Per-lane permissions, required stores and atomic contributions. -/
structure Goal (p : Params) (k : ℕ) where
  active : k < 8*p.blocks
  read : Id p → WriteSet
  own : Id p → WriteSet
  free : ∀ t u, coeff t = k → coeff u = k → ∀ l, own t l → read u l ∨ own u l → t = u
  sep : ∀ t, coeff t = k → ∀ l, own t l → ¬(Status.status p).owns l
  apart : ∀ t, coeff t = k → ∀ l, (Status.status p).owns l → ¬read t l
  output : WriteSet
  image : Mem
  cap : ℕ
  result : Id p → ℕ

variable {g : Goal p k} {x : State (Id p)} {M N K : Mem}
    {A B : Id p → WriteSet} {H J : Id p → Thread → Prop} {U : WriteSet}

/-- A memory update by independent lanes. -/
structure Change (g : Goal p k) (M N : Mem) (A : Id p → WriteSet) : Prop where
  owned : ∀ t, coeff t = k → ∀ l, A t l → g.own t l
  kept : ∀ l, ¬region k A l → M l = N l

theorem Change.none (g : Goal p k) (M : Mem) : Change g M M (fun _ => blank) :=
  ⟨fun _ _ _ h => h.elim,fun _ _ => rfl⟩

theorem Change.read (h : Change g M N A) {t : Id p} (ht : coeff t = k)
    (l : Loc) (r : g.read t l) (no : ¬A t l) : M l = N l := by
  apply h.kept
  rintro ⟨u,hu,e⟩
  exact no (g.free u t hu ht l (h.owned u hu l e) (.inl r) ▸ e)

theorem Change.write (h : Change g M N A) {t : Id p} (ht : coeff t = k)
    (l : Loc) (r : g.own t l) (no : ¬A t l) : M l = N l := by
  apply h.kept
  rintro ⟨u,hu,e⟩
  exact no (g.free u t hu ht l (h.owned u hu l e) (.inr r) ▸ e)

theorem region_union (k : ℕ) (A B : Id p → WriteSet) :
    region k (fun t l => A t l ∨ B t l) = fun l => region k A l ∨ region k B l := by
  funext l
  simp only [region,and_or_left,exists_or]

theorem Change.then (h : Change g M K A) (j : Change g K N B) :
    Change g M N (fun t l => A t l ∨ B t l) := by
  refine ⟨fun t ht l e => e.elim (h.owned t ht l) (j.owned t ht l),?_⟩
  rw [region_union]
  exact fun l n => (h.kept l (fun a => n (.inl a))).trans (j.kept l (fun a => n (.inr a)))

/-- An ordinary lane prefix, possibly with writes, that has not yet been
joined with the other lanes of the octet. -/
structure Pending (g : Goal p k) (x : State (Id p)) (M : Mem)
    (A : Id p → WriteSet) (H : Id p → Thread → Prop) : Prop extends Change g x.mem M A where
  paths : ∀ t, coeff t = k →
    ∃ z, Lane (machine p) t (g.read t) x.mem M (x.thread t) z (A t) ∧ H t z

theorem Pending.start (v : Id p → Thread) (h : ∀ t, coeff t = k → H t (v t)) :
    Pending g ⟨v,M⟩ M (fun _ => blank) H :=
  ⟨.none _ _,fun t ht => ⟨_,.nil _,h t ht⟩⟩

theorem Pending.then (h : Pending g x M A H) (e : Change g M N B)
    (step : ∀ t s, coeff t = k → H t s →
      ∃ z, Lane (machine p) t (g.read t) M N s z (B t) ∧ J t z) :
    Pending g x N (fun t l => A t l ∨ B t l) J := by
  refine ⟨h.toChange.then e,fun t ht => ?_⟩
  obtain ⟨s,pre,hs⟩ := h.paths t ht
  obtain ⟨z,tail,hz⟩ := step t s ht hs
  exact ⟨z,Quotient.Round.chain pre tail (fun l r no => (h.read ht l r no).symm)
    (fun l a no => (e.write ht l (h.owned _ ht l a) no).symm),hz⟩

/-- The remainder of the kernel. Earlier stores may be overwritten,
including the digits read back by the leader in the output loop. -/
def Complete (g : Goal p k) (M : Mem) (H : Id p → Thread → Prop) : Prop :=
  ∃ (U : WriteSet) (N : Mem),
    (∀ l, U l → region k g.own l) ∧
    (∀ l, g.output l → U l ∧ N l = g.image l) ∧
    (∀ l, ¬U l → M l = N l) ∧
    ∀ (x : State (Id p)) (A : Id p → WriteSet), Pending g x M A H →
      Maximum.Run (machine p) (group k) 1 (Status.status p) g.cap g.result
        (region k g.read) (fun l => region k A l ∨ U l) x N

/-- Prefix an independent memory change to the writes of a continuation. -/
theorem Change.prepend (e : Change g M N B)
    (sub : ∀ l, U l → region k g.own l)
    (out : ∀ l, g.output l → U l ∧ K l = g.image l)
    (keep : ∀ l, ¬U l → N l = K l)
    (run : ∀ x A, Pending g x M A H →
      Maximum.Run (machine p) (group k) 1 (Status.status p) g.cap g.result
        (region k g.read) (fun l => region k A l ∨ region k B l ∨ U l) x K) :
    Complete g M H := by
  refine ⟨fun l => region k B l ∨ U l,K,?_,fun l r => ⟨.inr (out l r).1,(out l r).2⟩,?_,run⟩
  · rintro l (⟨t,ht,a⟩|u)
    · exact ⟨t,ht,e.owned t ht l a⟩
    exact sub l u
  · exact fun l no => (e.kept l (fun a => no (.inl a))).trans (keep l (fun u => no (.inr u)))

theorem empty_region (k : ℕ) (U : WriteSet) :
    (fun l => region k (fun _ : Id p => blank) l ∨ U l) = U := by
  funext l
  simp [region,blank]

theorem Complete.before (h : Complete g N J) (e : Change g M N B)
    (step : ∀ t s, coeff t = k → H t s →
      ∃ z, Lane (machine p) t (g.read t) M N s z (B t) ∧ J t z) :
    Complete g M H := by
  obtain ⟨U,L,sub,out,keep,run⟩ := h
  refine e.prepend sub out keep ?_
  intro x A pre
  simpa only [region_union,or_assoc] using run x _ (pre.then e step)

theorem Complete.plain (h : Complete g M J)
    (step : ∀ t s, coeff t = k → H t s →
      ∃ z, Lane (machine p) t (g.read t) M M s z blank ∧ J t z) :
    Complete g M H := h.before (.none _ _) step

theorem Complete.map (h : Complete g M J)
    (f : ∀ t s, coeff t = k → H t s → J t s) : Complete g M H :=
  h.plain fun t s ht a => ⟨_,.nil _,f t s ht a⟩

theorem Complete.run (h : Complete g M H) (v : Id p → Thread)
    (e : ∀ t, coeff t = k → H t (v t)) :
    ∃ U N, (∀ l, U l → region k g.own l) ∧ (∀ l, g.output l → U l ∧ N l = g.image l) ∧
      (∀ l, ¬U l → M l = N l) ∧
      Maximum.Run (machine p) (group k) 1 (Status.status p) g.cap g.result
        (region k g.read) U ⟨v,M⟩ N := by
  obtain ⟨U,N,sub,out,keep,run⟩ := h
  refine ⟨U,N,sub,out,keep,?_⟩
  have finish := run _ _ (.start v e)
  rwa [empty_region] at finish

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Octet

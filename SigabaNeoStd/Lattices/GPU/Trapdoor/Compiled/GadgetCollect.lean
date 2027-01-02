import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetOctet

/-!
# Ballots and shuffles of a single octet

The accumulated work of each lane is consumed at the exchange. The next phase may
read or overwrite any bytes just produced by the same lane.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Octet
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open Plan
open Choice (FiniteLane)

variable {p : Plan} {k w : ℕ} {g : Goal p k} {M N : Mem}
    {A B : p.Id → WriteSet} {H J L : p.Id → Thread → Prop}

def Meet (g : Goal p k) (J L : p.Id → Thread → Prop) : Prop :=
  ∀ (x : State (p.Id)) (N : Mem) (B : p.Id → WriteSet), Change g x.mem N B →
    (∀ t, coeff t = k → FiniteLane (p.prog g.heap) t (g.read t) x.mem N (x.thread t) (J t) (B t)) →
    ∃ F : p.Id → Thread → Prop, (∀ t, coeff t = k → Set.Finite {s | F t s}) ∧
      (∀ t s, coeff t = k → F t s → L t s) ∧
      Choice.Run (p.prog g.heap) (members k) 1 (region k g.read) (region k B) x N F

theorem Meet.vote {v : Ballot.Site} {f : ℕ → Bool}
    (code : v.Code gadget_kernel.body)
    (ready : ∀ t s, coeff t = k → J t s → v.Ready f (octet k) (lane t) s) :
    Meet g J (Ballot.Voted v f (octet k) J) := by
  intro x N B ch go
  exact Ballot.collect (cover g.active g.heap) (fun _ _ => code) (fun t _ => lane_lt t)
    (fun _ ht => lane_at g.heap ht) g.read B (fun t ht _ a => ⟨t,ht,a⟩) (fun _ => Iff.rfl)
    (fun t u ht hu l a e => g.free t u ht hu l (ch.owned t ht l a)
      (e.imp_right (ch.owned u hu l))) go ready (fun l _ => ch.kept l)

theorem Meet.shuffle {v : Shuffle.Site} {f : ℕ → ℕ}
    (code : v.Code gadget_kernel.body) (hw : w < 8)
    (ready : ∀ t s, coeff t = k → J t s → v.Ready f w (octet k).val (lane t) s) :
    Meet g J (Shuffle.Moved v f w J) := by
  intro x N B ch go
  exact Shuffle.collect (cover g.active g.heap) (fun _ _ => code) (octet k).isLt hw
    (fun t ht => ⟨lane_lt t,lane_at g.heap ht⟩) g.read B (fun t ht _ a => ⟨t,ht,a⟩) (fun _ => Iff.rfl)
    (fun t u ht hu l a e => g.free t u ht hu l (ch.owned t ht l a)
      (e.imp_right (ch.owned u hu l))) go ready (fun l _ => ch.kept l)

theorem Complete.collect (h : Complete g N L) (meet : Meet g J L)
    (e : Change g M N B)
    (go : ∀ t s, coeff t = k → H t s → FiniteLane (p.prog g.heap) t (g.read t) M N s (J t) (B t)) :
    Complete g M H := by
  obtain ⟨U,K,sub,out,keep,run⟩ := h
  refine e.prepend sub out keep ?_
  intro x A pre
  let C (t : p.Id) (l : Loc) := A t l ∨ B t l
  have ch : Change g x.mem N C := pre.toChange.then e
  have paths (t : p.Id) (ht : coeff t = k) :
      FiniteLane (p.prog g.heap) t (g.read t) x.mem N (x.thread t) (J t) (C t) := by
    obtain ⟨s,path,hs⟩ := pre.paths t ht
    exact FiniteLane.seq path (go t s ht hs) (pre.read ht)
      (fun l a => e.write ht l (pre.owned t ht l a))
  obtain ⟨F,fin,subF,joined⟩ := meet x N C ch paths
  have tail (v : p.Id → Thread) (a : ∀ t, members k t → F t (v t)) :
      Maximum.Run (p.prog g.heap) (members k) 1 p.status g.cap g.result
        (region k g.read) U ⟨v,N⟩ K := by
    have last := run _ _ (.start v (fun t ht => subF t _ ht (a t ht)))
    rwa [empty_region] at last
  have sep : ∀ l, region k C l → ¬p.status.owns l :=
    fun l ⟨t,ht,b⟩ => g.sep t ht l (ch.owned t ht l b)
  have r := Maximum.Run.afterChoice joined fin sep tail (fun l _ => ch.kept l)
    (fun l _ => keep l)
  simpa only [C,region_union,or_assoc] using r

theorem Complete.meet (h : Complete g M J) (meet : Meet g H J) : Complete g M H := by
  exact h.collect meet (.none _ _) fun t s _ a => .plain (.nil s) a

theorem Complete.shuffle {v : Shuffle.Site} {f : ℕ → ℕ} (h : Complete g M J)
    (code : v.Code gadget_kernel.body) (hw : w < 8)
    (ready : ∀ t s, coeff t = k → H t s → v.Ready f w (octet k).val (lane t) s ∧ J t (v.cast f w s)) :
    Complete g M H := by
  apply Complete.meet (J := Shuffle.Moved v f w H) _ (.shuffle code hw (fun t s ht a => (ready t s ht a).1))
  exact h.map fun t _ ht ⟨s,a,e⟩ => e.symm ▸ (ready t s ht a).2

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Octet

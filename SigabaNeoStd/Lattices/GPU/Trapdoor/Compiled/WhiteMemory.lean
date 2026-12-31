import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteStore
import SigabaNeoStd.GPU.PTX.Block.MaximumSequence

/-!
# Memory footprints of a white warp

The public inputs are immutable. The exact comparison writes a private
frame of each tied lane. The row does not overlap those frames, and only
the atomic operation modifies the status word.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Entry (Params Id machine)

structure Setup (p : Params) (f : Tape) : Prop where
  input : Entry.Input p (fun i => (f i).val)
  output : Overflow.Ready p
  distinct : p.coins.slot ≠ p.draw.slot

variable {p : Params} {k j n i : ℕ} {t t' : Id p} {l : Loc} {a : Round}
  {x : State (Id p)} {M N : Mem} {out : ℕ → ℤ} {f : Tape}

def common (p : Params) (l : Loc) :=
  Round.source p l ∨ ∃ name b, l = .byte name none b

def privateBytes (p : Params) (k : ℕ) (l : Loc) :=
  ∃ t : Id p, Entry.warp t = k ∧ Decision.scratch t l

def inputs (p : Params) (k : ℕ) (l : Loc) := common p l ∨ privateBytes p k l

theorem privateBytes.private (h : privateBytes p k l) : Scalar.Depot.Private l := by
  obtain ⟨_,_,s⟩ := h
  exact Scalar.Depot.region.private s

theorem privateBytes.disjoint (h : privateBytes p k l) (h' : privateBytes p j l) :
    k = j := by
  obtain ⟨t,rfl,s⟩ := h
  obtain ⟨t',rfl,s'⟩ := h'
  exact congrArg Entry.warp (Scalar.Depot.whole.thread s s')

theorem private_common (h : Scalar.Depot.Private l) : ¬ common p l := by
  rintro (⟨_,m⟩|⟨u,b,e⟩)
  · exact Buffer.apart m (h.outside p.coins)
  · exact h.param u b e

theorem Setup.read_only (h : Setup p f) (r : inputs p k l) : p.draw.outside l := by
  rcases r with (⟨_,m⟩|⟨u,b,rfl⟩)|s
  · exact Buffer.disjoint h.distinct m
  · intro b e; cases e
  · exact s.private.outside _

theorem Setup.apart (h : Setup p f) (l : Loc) (own : (Overflow.status p).owns l) :
    ¬inputs p k l :=
  fun r => Buffer.apart ((Buffer.maximum_owns _).mp own) (h.read_only r)

theorem Setup.free (h : Setup p f) (l : Loc) (m : Exit.tail p k n l) :
    ¬inputs p j l := by
  obtain ⟨_,_,_,field⟩ := m
  exact fun r => Buffer.apart field (h.read_only r)

theorem private_status (h : privateBytes p k l) : ¬(Overflow.status p).owns l :=
  fun own => Buffer.apart ((Buffer.maximum_owns _).mp own) (h.private.outside _)

/-- At a phase boundary only the input bytes and the row are needed. -/
structure Image (p : Params) (k : ℕ) (out : ℕ → ℤ) (M : Mem) : Prop where
  same : ∀ l, common p l → (machine p).init l = M l
  row : Round.Row p k M out

theorem Image.keep (h : Image p k out M) (keep : ∀ l, ¬privateBytes p k l → M l = N l) :
    Image p k out N := by
  refine ⟨fun l c => (h.same _ c).trans
    (keep _ (fun hp => private_common hp.private c)),?_⟩
  intro i hi
  obtain ⟨lt,atByte⟩ := h.row i hi
  refine ⟨lt,fun j hj => ?_⟩
  rw [← keep _ (fun hp => hp.private.alloc _ _ rfl)]
  exact atByte j hj

theorem Image.zero (h : Image p k out M) (fill : ∀ i, n ≤ i → i < 128 → out i = 0) :
    ∀ i, n ≤ i → i < 128 → p.draw.initialized M 8 (k*128+i) 0 := by
  intro i lo hi
  have data := h.row i hi
  rw [fill _ lo hi] at data
  exact data

namespace Round

noncomputable def changed (a : Round) (p : Params) (l : Loc) :=
  ∃ t : Id p, Entry.warp t = a.row ∧ a.writes t l

theorem changed_sub (h : a.changed p l) : privateBytes p a.row l := by
  obtain ⟨t,ht,e⟩ := h
  exact ⟨t,ht,writes_scratch e⟩

theorem scratchOwners (a : Round) (p : Params) :
    Owners (Ballot.warpOf (p := p) a.row) (a.changed p) a.writes := by
  exact ⟨fun _ => Iff.rfl,fun _ _ _ _ _ h e =>
    Scalar.Depot.whole.thread (writes_scratch h) (writes_scratch e)⟩

theorem private_free (h : a.writes t l) (e : reads t' l ∨ a.writes t' l) : t = t' := by
  have m := writes_scratch h
  rcases e with (coin|priv)|wr
  · exact (private_common (Scalar.Depot.region.private m)
      (p := p) (.inl coin)).elim
  · exact Scalar.Depot.whole.thread m priv
  · exact Scalar.Depot.whole.thread m (writes_scratch wr)

theorem stores_tail (h : a.stores p l) : Exit.tail p a.row a.made l := by
  obtain ⟨_,lo,_,fit,hf⟩ := h
  exact ⟨_,lo,fit,hf⟩

theorem stores_apart (l : Loc) (h : a.stores p l) : ¬Exit.tail p a.row a.count l := by
  obtain ⟨i,_,hi,_,field⟩ := h
  rintro ⟨j,lo,_,other⟩
  have := Buffer.unique field other
  omega

theorem stores_all (h : 128 ≤ a.count) :
    a.stores p = Exit.tail p a.row a.made := by
  funext l
  refine propext ⟨stores_tail,?_⟩
  rintro ⟨i,lo,hi,field⟩
  exact ⟨i,lo,hi.trans_le h,hi,field⟩

theorem stores_more (a : Round) (p : Params) :
    (fun l => a.stores p l ∨ Exit.tail p a.row a.count l) = Exit.tail p a.row a.made := by
  funext l
  apply propext
  constructor
  · rintro (a'|⟨i,lo,h,e⟩)
    · exact stores_tail a'
    · exact ⟨i,(Nat.le_add_right a.made a.values.length).trans lo,h,e⟩
  · rintro ⟨i,lo,h,e⟩
    rcases lt_or_ge i a.count with l|l
    · exact .inl ⟨i,lo,l,h,e⟩
    · exact .inr ⟨i,l,h,e⟩

end Round

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White

import SigabaNeoStd.GPU.PTX.Block.MaximumParallel
import SigabaNeoStd.GPU.PTX.Block.MaximumLift
import SigabaNeoStd.GPU.PTX.Block.ChoiceFinite

/-!
# Per-lane writes between collectives

Lanes do not need to stop together at an ordinary instruction. A prefix
can extend each lane up to its next exchange or through its final atomic
operation. The memory observed at a boundary only fixes written bytes.
-/

namespace PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

variable {T : Type} {P : Machine T} {g : T → Prop} {t : T} {k cap : ℕ}
  {x : State T} {w : Maximum.Word} {result : T → ℕ}
  {R W U : Loc → Prop} {wr ur : T → Loc → Prop} {M N : Mem}
  {H : T → Thread → Prop} {F : Thread → Prop} {s : Thread}

/-- Each written location is assigned to exactly one participating lane. -/
structure Owners (g : T → Prop) (W : Loc → Prop) (wr : T → Loc → Prop) : Prop where
  cover : ∀ l, W l ↔ ∃ t, g t ∧ wr t l
  unique : ∀ t u, g t → g u → ∀ l, wr t l → wr u l → t = u

theorem Owners.none (g : T → Prop) : Owners g blank (fun _ => blank) :=
  ⟨by simp [blank],fun _ _ _ _ _ h => h.elim⟩

theorem Owners.sub (d : Owners g W wr) (ht : g t) {l : Loc} (h : wr t l) : W l :=
  (d.cover l).mpr ⟨_,ht,h⟩

theorem Owners.union (d : Owners g W wr) (e : Owners g U ur)
    (sep : ∀ l, W l → ¬U l) :
    Owners g (fun l => W l ∨ U l) (fun t l => wr t l ∨ ur t l) := by
  constructor
  · intro l
    rw [d.cover,e.cover]
    constructor
    · rintro (⟨t,h,m⟩ | ⟨t,h,m⟩)
      · exact ⟨t,h,.inl m⟩
      · exact ⟨t,h,.inr m⟩
    · rintro ⟨t,h,m|m⟩
      · exact .inl ⟨t,h,m⟩
      · exact .inr ⟨t,h,m⟩
  · rintro t u ht hu l (a|a) (b|b)
    · exact d.unique t u ht hu l a b
    · exact (sep l (d.sub ht a) (e.sub hu b)).elim
    · exact (sep l (d.sub hu b) (e.sub ht a)).elim
    · exact e.unique t u ht hu l a b

/-- Combine per-owner memory images and retain the old memory elsewhere. -/
theorem Owners.combine (d : Owners g W wr) (M : Mem) (image : T → Mem) :
    ∃ N : Mem, (∀ l, ¬W l → M l = N l) ∧
      ∀ t, g t → ∀ l, wr t l → image t l = N l := by
  classical
  refine ⟨fun l => if h : W l then image (Classical.choose ((d.cover l).mp h)) l
    else M l,by intro l no; simp only [dite_eq_right no],?_⟩
  intro t ht l hl
  have h := d.sub ht hl
  simp only [dite_eq_left h]
  obtain ⟨ha,hw⟩ := Classical.choose_spec ((d.cover l).mp h)
  exact congrArg (fun i => image i l) (d.unique _ _ ht ha l hl hw)

theorem Choice.FiniteLane.change (p : Choice.FiniteLane P t R M N s F W)
    {L : Mem} (same : ∀ l, W l → N l = L l) : Choice.FiniteLane P t R M L s F W := by
  obtain ⟨G,fin,sub,h⟩ := p
  exact ⟨G,fin,sub,h.change ⟨fun _ _ => rfl,fun _ _ => rfl⟩ same⟩

theorem Maximum.Run.change {y : State T}
    (h : Maximum.Run P g k w cap result R W x M)
    (pre : Agreement g R x y) (out : ∀ l, W l → M l = N l) :
    Maximum.Run P g k w cap result R W y N := by
  obtain ⟨j,run⟩ := h
  refine ⟨j,fun u e b => (run u (pre.trans e) b).map ?_⟩
  exact fun _ s => ⟨s.finished,s.lower,fun l hl => (s.stores l hl).trans (out l hl)⟩

/-- One ordinary prefix per lane, with no implied synchronization at the
end of the prefix. -/
def LaneSet (P : Machine T) (g : T → Prop) (R W : Loc → Prop) (x : State T)
    (N : Mem) (H : T → Thread → Prop) :=
  ∃ wr, Owners g W wr ∧ ∀ t, g t →
    ∃ z, Lane P t R x.mem N (x.thread t) z (wr t) ∧ H t z

theorem LaneSet.map {J : T → Thread → Prop} (p : LaneSet P g R W x N H)
    (f : ∀ t s, g t → H t s → J t s) : LaneSet P g R W x N J := by
  obtain ⟨wr,d,go⟩ := p
  refine ⟨wr,d,fun t ht => ?_⟩
  obtain ⟨z,path,hz⟩ := go t ht
  exact ⟨z,path,f t z ht hz⟩

theorem Maximum.Run.paths [Fintype T] (d : Owners g W wr)
    (free : ∀ l, W l → ¬R l) (sep : ∀ l, W l → ¬w.owns l)
    (apart : ∀ l, w.owns l → ¬R l)
    (limit : ∀ t, g t → result t ≤ cap)
    (paths : ∀ t, g t →
      Maximum.Path P t w R x.mem N (Maximum.halt P t) (x.thread t) (wr t) (result t)) :
    Maximum.Run P g k w cap result R W x N := by
  classical
  let I := {t // g t}
  have parts : Partition g R W (fun (j : I) t => t = j.val)
      (fun _ => R) (fun j => wr j.val) := by
    refine ⟨fun t => ⟨fun a => ⟨⟨t,a⟩,rfl⟩,by rintro ⟨j,rfl⟩; exact j.property⟩,
      fun _ _ _ a b => Subtype.ext (a.symm.trans b),fun _ _ => id,?_,?_⟩
    · intro l
      rw [d.cover]
      exact ⟨fun ⟨t,h,c⟩ => ⟨⟨t,h⟩,c⟩,fun ⟨j,c⟩ => ⟨j.val,j.property,c⟩⟩
    · rintro i j l a (b|b)
      · exact (free _ (d.sub i.property a) b).elim
      · exact Subtype.ext (d.unique _ _ i.property j.property _ a b)
  refine Maximum.Run.promote (r := 0) (Maximum.Run.parallel parts ?_ ?_) (Nat.zero_le _)
  · rintro l own (r|a)
    · exact apart l own r
    · exact sep l a own
  · intro j
    exact Maximum.Path.run (paths _ j.property)
      (fun l h => free l (d.sub j.property h)) (fun l h => sep l (d.sub j.property h))
      apart (limit _ j.property)

theorem LaneSet.finish [Fintype T] (p : LaneSet P g R W x N H)
    (d : Owners g U ur) (different : ∀ l, W l → ¬U l)
    (free : ∀ l, W l ∨ U l → ¬R l) (sep : ∀ l, W l ∨ U l → ¬w.owns l)
    (apart : ∀ l, w.owns l → ¬R l) (limit : ∀ t, g t → result t ≤ cap)
    (tail : ∀ t z, g t → H t z → Maximum.Path P t w R x.mem N
      (Maximum.halt P t) z (ur t) (result t)) :
    Maximum.Run P g k w cap result R (fun l => W l ∨ U l) x N := by
  obtain ⟨wr,e,go⟩ := p
  refine Maximum.Run.paths (e.union d different) free sep apart limit ?_
  intro t ht
  obtain ⟨z,path,hz⟩ := go t ht
  exact .segment path (tail _ _ ht hz)

end PtxSym.Block

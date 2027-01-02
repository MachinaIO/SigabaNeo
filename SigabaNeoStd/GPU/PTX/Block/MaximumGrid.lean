import SigabaNeoStd.GPU.PTX.Block.MaximumParallel
import SigabaNeoStd.GPU.PTX.Block.Independent

namespace PtxSym.Block.Maximum
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-! All lanes terminate even when the old value observed by an atomic
maximum depends on the schedule. An attained upper bound fixes its final
value. Both independent lanes and cooperating blocks use this rule. -/

set_option maxHeartbeats 450000
set_option maxRecDepth 8192

variable {T : Type} {P : Machine T} {t : T} {w : Word} {g : T → Prop} {r cap : ℕ}
  {R W S U : Loc → Prop} {M N : Mem} {x y : State T} {result : T → ℕ}

def touches (W : T → Loc → Prop) (w : Word) (l : Loc) :=
  (∃ t, W t l) ∨ w.owns l

/-- Bounded progress under all schedules. The only permitted writes are
to the lane outputs and the shared word. -/
def Executes (P : Machine T) (W : Loc → Prop) (F : State T → Prop) :=
  ∃ k, (rule P (fun _ => True) 2 (fun _ => True) W).Bounded
    (fun y => Ended P y ∧ F y ∧ ∀ l, ¬W l → y.mem l = P.init l) k (initial P)

theorem Executes.map {F G : State T → Prop} (h : Executes P W F)
    (f : ∀ x, F x → G x) : Executes P W G := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,hk.map fun x hx => ⟨hx.1,f x hx.2.1,hx.2.2⟩⟩

theorem Run.finishFrom {α : Type} [SemilatticeSup α] {w : Target α} {seed cap : α}
    {result : T → α} (run : Run P (fun _ => True) 2 w cap result R W (initial P) N)
    (start : w.Has P.init seed) (bound : seed ≤ cap)
    (exactMax : ∃ t, seed ⊔ result t = cap) :
    Executes P (fun l => W l ∨ w.owns l)
      (fun x => w.Has x.mem cap ∧ ∀ l, W l → x.mem l = N l) := by
  obtain ⟨k,hk⟩ := run
  have h := hk (initial P) (.refl _) ⟨seed,start,bound⟩
  let D := rule P (fun _ => True) 2 (fun _ => True) (fun l => W l ∨ w.owns l)
  let frame (v : State T) := (∀ l, ¬(W l ∨ w.owns l) → v.mem l = P.init l) ∧
    ∃ a, w.Has v.mem a ∧ seed ≤ a ∧ a ≤ cap
  refine ⟨k,(h.protect (E := D) (K := frame) ⟨fun _ _ => rfl,_,start,le_rfl,bound⟩ rfl
    (fun _ => id) (fun _ _ _ _ a _ => a) ?_ (fun _ _ _ a => a.1) ?_ ?_).map ?_⟩
  · exact fun _ _ a => ⟨a.restrict (fun _ => id) (fun _ _ => .inl trivial),
      Target.Grows.same (fun l _ => a.bytes l (.inl trivial))⟩
  · rintro x y a ⟨b,v,hv,lo,hi⟩
    exact ⟨fun l hl => (a.bytes l (.inl trivial)).symm.trans (b l hl),
      v,w.same hv (fun l _ => a.bytes l (.inl trivial)),lo,hi⟩
  · rintro x e y a ⟨b,v,hv,lo,hi⟩
    obtain ⟨u,hu,up,h⟩ := a.2 v hv hi
    exact ⟨fun l hl => (a.1.1.bytes l hl).symm.trans (b l hl),u,hu,lo.trans up,h⟩
  · rintro y ⟨done,kept,u,hu,up,_⟩
    obtain ⟨t,ht⟩ := exactMax
    obtain ⟨v,hv,lo,hi⟩ := done.lower t trivial
    rw [← w.only hv hu] at up
    have eq : v = cap := le_antisymm hi (ht ▸ sup_le up lo)
    exact ⟨fun i => done.finished _ trivial,⟨eq ▸ hv,done.stores⟩,kept⟩

theorem Run.finish (run : Run P (fun _ => True) 2 w cap result R W (initial P) N)
    (start : w.Has P.init 0) (exactMax : ∃ t, result t = cap) :
    Executes P (fun l => W l ∨ w.owns l)
      (fun x => w.Has x.mem cap ∧ ∀ l, W l → x.mem l = N l) :=
  run.finishFrom start (Nat.zero_le _) (by
    change ∃ t, max 0 (result t) = cap
    simpa using exactMax)

variable {writes : T → Loc → Prop} {C : List PInstr}

theorem complete [Fintype T] (hc : ∀ t, (P.env t).code = C) (hi : independent C)
    (free : ∀ t l, writes t l → ¬R l) (sep : ∀ t l, writes t l → ¬w.owns l)
    (apart : ∀ l, w.owns l → ¬R l)
    (unique : ∀ i j l, writes i l → writes j l → i = j)
    (start : w.Has P.init 0) (upper : ∀ t, result t ≤ cap) (exactMax : ∃ t, result t = cap)
    (paths : ∀ t, Path P t w R P.init N (halt P t) (P.env t).start (writes t) (result t)) :
    Executes P (touches writes w)
      (fun x => w.Has x.mem cap ∧ ∀ t l, writes t l → x.mem l = N l) := by
  let all l := ∃ t, writes t l
  have parts : Partition (fun _ => True) R all (fun i t => t = i) (fun _ => R) writes :=
    ⟨fun t => ⟨fun _ => ⟨t,rfl⟩,fun _ => trivial⟩,fun _ _ _ a b => a.symm.trans b,
     fun _ _ => id,fun _ => Iff.rfl,
     fun i j l a b => unique _ _ l a (b.resolve_left (free i l a))⟩
  have run : Run P (fun _ => True) 0 w cap result R all (initial P) N := by
    refine Run.parallel parts ?_ fun t => Path.run (paths t) (free t) (sep t) apart (upper t)
    rintro l hl (read|⟨t,write⟩)
    · exact apart _ hl read
    · exact sep t _ write hl
  have full := run.lift (r' := 2) (by decide)
    (fun t _ _ _ _ _ hs _ _ => (independent.not_reached hi (hc t) hs).elim)
  exact (full.finish start exactMax).map fun _ f => ⟨f.1,fun t l a => f.2 l ⟨t,a⟩⟩

end PtxSym.Block.Maximum

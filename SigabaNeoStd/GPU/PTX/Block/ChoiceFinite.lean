import SigabaNeoStd.GPU.PTX.Block.ChoiceContinuation
import SigabaNeoStd.GPU.PTX.Block.ChoiceWarps
import SigabaNeoStd.GPU.PTX.Block.Exchange

/-!
# Finite local states between warp exchanges

A scratch register can have several legal values after an inlined call.
Keep a finite subset of the postcondition so the next warp phase has a
common step bound, even when the lanes take different branches.
-/

namespace PtxSym.Block.Choice
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

def FiniteLane {T : Type} (P : Machine T) (t : T) (R : Loc → Prop)
    (M N : Mem) (s : Thread) (H : Thread → Prop) (W : Loc → Prop) : Prop :=
  ∃ F : Thread → Prop, Set.Finite {z | F z} ∧ (∀ z, F z → H z) ∧ Single P t R M N s F W

section Lane

variable {T : Type} {P : Machine T} {t : T} {R W U : Loc → Prop}
    {M N V : Mem} {s z : Thread} {H J : Thread → Prop}

theorem FiniteLane.plain (l : Lane P t R M N s z W) (h : H z) :
    FiniteLane P t R M N s H W :=
  ⟨(· = z),Set.finite_singleton _,fun _ e => e.symm ▸ h,Single.plain l rfl⟩

theorem Path.lane (p : Path P t R M N H s blank) :
    FiniteLane P t R M N s H blank := by
  obtain ⟨F,fin,sub,h⟩ := p.finite
  exact ⟨F,fin,sub,Path.run h (fun _ e => e.elim)⟩

theorem FiniteLane.map (p : FiniteLane P t R M N s H W) (f : ∀ z, H z → J z) :
    FiniteLane P t R M N s J W := by
  obtain ⟨F,fin,sub,h⟩ := p
  exact ⟨F,fin,fun z e => f z (sub z e),h⟩

variable [Fintype T]

theorem FiniteLane.seq (p : Lane P t R M N s z U) (q : FiniteLane P t R N V z H W)
    (start : ∀ l, R l → ¬U l → M l = N l)
    (keep : ∀ l, U l → ¬W l → N l = V l) :
    FiniteLane P t R M V s H (fun l => U l ∨ W l) := by
  obtain ⟨F,fin,sub,h⟩ := q
  exact ⟨F,fin,sub,Single.seq p h start keep⟩

theorem FiniteLane.before (p : Lane P t R M M s z blank) (q : FiniteLane P t R M N z H W) :
    FiniteLane P t R M N s H W := by
  obtain ⟨F,fin,sub,h⟩ := q
  exact ⟨F,fin,sub,Single.before p h⟩

theorem Path.continueFinite (p : Path P t R M M H s blank)
    (tail : ∀ b, H b → FiniteLane P t R M N b J W) :
    FiniteLane P t R M N s J W := by
  classical
  obtain ⟨F,fin,sub,p'⟩ := p.finite
  have small : Finite {z // F z} := fin.to_subtype
  choose G finite incl run using fun z : {z // F z} => tail z.val (sub _ z.property)
  let K (z : Thread) := ∃ i, G i z
  refine ⟨K,?_,?_,p'.resume ?_⟩
  · have eq : {z | K z} = ⋃ i, {z | G i z} := by ext z; simp [K]
    rw [eq]
    exact Set.finite_iUnion finite
  · rintro z ⟨i,hi⟩
    exact incl i z hi
  · intro b hb
    exact (run ⟨b,hb⟩).map fun _ _ _ h => ⟨⟨b,hb⟩,h⟩

end Lane

variable {T : Type} [Fintype T] {P : Machine T} {g : T → Prop} {span : Span}
    {R W : Loc → Prop} {x : State T} {N : Mem} {H : T → Thread → Prop}

/-- Assemble the finite lane computations at a group exchange. The
exchange can be a warp vote or the shuffle of a single octet. -/
theorem FiniteLane.collect (d : Cover P g span) (rd wr : T → Loc → Prop)
    (inputs : ∀ t, g t → ∀ l, rd t l → R l)
    (outputs : ∀ l, W l ↔ ∃ t, g t ∧ wr t l)
    (free : ∀ t u, g t → g u → ∀ l, wr t l → rd u l ∨ wr u l → t = u)
    (go : ∀ t, g t → FiniteLane P t (rd t) x.mem N (x.thread t) (H t) (wr t))
    (idle : ∀ t s, g t → H t s → reached (P.env t) s (.exchange span)) :
    ∃ F : T → Thread → Prop, (∀ t, g t → Set.Finite {s | F t s}) ∧
      (∀ t s, g t → F t s → H t s) ∧ Run P g 1 R W x N F := by
  classical
  choose G finite incl run using go
  let F (t : T) (s : Thread) := ∃ ht, G t ht s
  have sub : ∀ t s, g t → F t s → H t s :=
    fun t s _ ⟨ht,h⟩ => incl t ht s h
  refine ⟨F,?_,sub,(Run.lanes rd wr inputs outputs free ?_ ?_).liftLast (Nat.zero_le 1) ?_⟩
  · intro t ht
    exact (finite t ht).subset fun s ⟨_,h⟩ => h
  · intro t ht
    have p := (run t ht).group (G := fun _ => G t ht) (x := x) rfl (fun _ _ => rfl)
    exact p.map (by rintro _ _ rfl h; exact ⟨ht,h⟩)
  · exact fun t s h hs => .inr ⟨.exchange span,Nat.zero_lt_one,idle t s h (sub _ _ h hs)⟩
  · intro t sc s ht _ _ hs site u hu
    rw [site.unique (idle t s ht (sub _ _ ht hs))]
    exact (d.members t ht u).mpr hu

end PtxSym.Block.Choice

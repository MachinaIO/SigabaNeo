import SigabaNeoStd.GPU.PTX.Block.ChoiceGroup

namespace PtxSym.Block.Choice
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-! Sequential composition under all schedules. The first group leaves
finitely many possible thread states. Each continuation has its own step
bound, and their maximum gives a bound for the entire group. -/

set_option maxHeartbeats 450000
set_option maxRecDepth 8192

variable {T : Type} {P : Machine T} {g : T → Prop} {r : ℕ}
  {R W U : Loc → Prop} {M N : Mem} {x : State T} {H J : T → Thread → Prop}

theorem Run.ofSpec {y : State T} (h : Spec P g r R W x y)
    (finish : ∀ t, g t → H t (y.thread t)) (out : ∀ l, W l → y.mem l = N l) :
    Run P g r R W x N H := by
  obtain ⟨k,run⟩ := h
  refine ⟨k,fun u eq => (run u eq).bounded.map ?_⟩
  exact fun _ e => ⟨fun t ht => e.threads t ht ▸ finish t ht,
    fun l hl => (e.bytes l hl).symm.trans (out l hl)⟩

theorem Run.change {y : State T} (h : Run P g r R W x M H) (pre : Agreement g R x y)
    (out : ∀ l, W l → M l = N l) : Run P g r R W y N H := by
  obtain ⟨k,run⟩ := h
  exact ⟨k,fun u eq => (run u (pre.trans eq)).map fun _ e =>
    ⟨e.1,fun l hl => (e.2 l hl).trans (out l hl)⟩⟩

theorem Run.inputs {S : Loc → Prop} (h : Run P g r R W x N H) (sub : ∀ l, R l → S l) :
    Run P g r S W x N H := by
  obtain ⟨k,run⟩ := h
  refine ⟨k,fun u eq => ((run u (eq.restrict (fun _ => id) sub)).protect
    (E := rule P g r S W) (K := fun _ => True) trivial rfl (fun _ => id)
    (fun _ _ _ _ a _ => a)
    (fun _ _ a => a.restrict (fun _ => id) (fun _ hl => hl.imp (sub _) id))
    (fun _ _ _ a => a.mono (fun _ => id) sub (fun _ => id))
    (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)).map (fun _ e => e.1)⟩

/-- The assignments inside the group form a finite product. Extend each
assignment by arbitrary values outside the group to obtain a common bound,
valid for every initial state that agrees on the inputs of the next phase. -/
theorem uniform [Fintype T] (fallback : T → Thread)
    (finite : ∀ t, g t → Set.Finite {s | H t s})
    (Q : ℕ → State T → Prop)
    (tail : ∀ v : T → Thread, (∀ t, g t → H t (v t)) →
      ∃ k, ∀ u, Agreement g R ⟨v,M⟩ u → Q k u) :
    ∃ m, ∀ u : State T, (∀ t, g t → H t (u.thread t)) → (∀ l, R l → M l = u.mem l) →
      ∃ k ≤ m, Q k u := by
  classical
  let Ends := (t : {i // g i}) → {s // H t.val s}
  have small (t : {i // g i}) : Finite {s // H t.val s} := (finite t.val t.property).to_subtype
  have all : Finite Ends := Pi.finite
  let extend (f : Ends) (t : T) := if h : g t then (f ⟨t,h⟩).val else fallback t
  have valid (f : Ends) (t : T) (ht : g t) : H t (extend f t) := by
    rw [show extend f t = (f ⟨t,ht⟩).val from dite_eq_left ht]
    exact (f ⟨t,ht⟩).property
  choose price proof using (fun f => tail (extend f) (valid f))
  obtain ⟨m,hm⟩ := (Set.finite_range price).bddAbove
  refine ⟨m,fun u threads bytes => ?_⟩
  let f : Ends := fun t => ⟨u.thread t.val,threads t.val t.property⟩
  exact ⟨price f,hm ⟨f,rfl⟩,proof f u ⟨fun t ht => dite_eq_left ht,bytes⟩⟩

/-- Continue a bounded group with a second phase started from its
specified bytes. The phase may read and overwrite the earlier outputs. -/
theorem Run.then [Fintype T] (pre : Run P g r R W x M H)
    (finite : ∀ t, g t → Set.Finite {s | H t s})
    (tail : ∀ v : T → Thread, (∀ t, g t → H t (v t)) →
      Run P g r R U ⟨v,M⟩ N J)
    (start : ∀ l, R l → ¬W l → x.mem l = M l)
    (keep : ∀ l, W l → ¬U l → M l = N l) :
    Run P g r R (fun l => W l ∨ U l) x N J := by
  obtain ⟨k,head⟩ := pre
  obtain ⟨m,hm⟩ := uniform (R := R) (M := M) x.thread finite
    (fun j u => (rule P g r R U).Bounded
      (fun y => (∀ t, g t → J t (y.thread t)) ∧ ∀ l, U l → y.mem l = N l) j u) tail
  let E := rule P g r R (fun l => W l ∨ U l)
  refine ⟨m+k,fun u eq => ?_⟩
  let input (v : State T) := ∀ l, R l → ¬W l → v.mem l = M l
  have first := (head u eq).protect (E := E) (K := input)
    (fun l hl hw => (eq.bytes l hl).symm.trans (start l hl hw)) rfl (fun _ => id)
    (fun _ _ _ _ a _ => a)
    (fun _ _ a => a.restrict (fun _ => id) (fun _ hl => hl.imp id .inl))
    (fun _ _ _ a => a.mono (fun _ => id) (fun _ => id) (fun _ => .inl))
    (fun _ _ a kept l hl hw => (a.bytes l (.inl hl)).symm.trans (kept l hl hw))
    (fun _ _ _ a kept l hl hw => (a.1.bytes l hw).symm.trans (kept l hl hw))
  refine first.chain ?_ (fun _ => Agreement.refl _)
  rintro y ⟨⟨threads,bytes⟩,kept⟩
  obtain ⟨j,hj,proof⟩ := hm y threads (by
    intro l hl
    by_cases hw : W l
    · exact (bytes l hw).symm
    · exact (kept l hl hw).symm)
  have second := proof.grow hj
  let old (v : State T) := ∀ l, W l → ¬U l → v.mem l = N l
  refine (second.protect (E := E) (K := old) (fun l hl hu => (bytes l hl).trans (keep l hl hu))
    rfl (fun _ => id)
    (fun _ _ _ _ a _ => a)
    (fun _ _ a => a.restrict (fun _ => id) (fun _ hl => hl.imp id .inr))
    (fun _ _ _ a => a.mono (fun _ => id) (fun _ => id) (fun _ => .inr))
    (fun _ _ a kept l hl hu => (a.bytes l (.inr (.inl hl))).symm.trans (kept l hl hu))
    (fun _ _ _ a kept l hl hu => (a.1.bytes l hu).symm.trans (kept l hl hu))).map ?_
  rintro z ⟨⟨done,new⟩,rest⟩
  refine ⟨done,fun l hl => ?_⟩
  by_cases hu : U l
  · exact new l hu
  · exact rest l (hl.resolve_right hu) hu

/-- A deterministic prefix selects just one assignment of registers. -/
theorem Run.before [Fintype T] {y : State T} (pre : Spec P g r R W x y)
    (post : Run P g r R U y N J)
    (start : ∀ l, R l → ¬W l → x.mem l = y.mem l)
    (keep : ∀ l, W l → ¬U l → y.mem l = N l) :
    Run P g r R (fun l => W l ∨ U l) x N J := by
  have h := Run.ofSpec (H := fun t s => s = y.thread t) (N := y.mem) pre
    (fun _ _ => rfl) (fun _ _ => rfl)
  refine h.then (fun t _ => Set.finite_singleton _) ?_ start keep
  exact fun _ hv => post.change ⟨fun t ht => (hv t ht).symm,fun _ _ => rfl⟩ (fun _ _ => rfl)

end PtxSym.Block.Choice

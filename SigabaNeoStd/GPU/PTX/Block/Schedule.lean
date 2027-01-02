import SigabaNeoStd.GPU.PTX.Block.Semantics

namespace PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

variable {T : Type} {P : Machine T}
  {g : T → Prop} {r : ℕ} {R S W U : Loc → Prop} {x y z : State T}

theorem Agreement.symm (h : Agreement g R x y) : Agreement g R y x :=
  ⟨fun t ht => (h.threads t ht).symm, fun l hl => (h.bytes l hl).symm⟩

theorem Agreement.restrict (h : Agreement g R x y)
    {f : T → Prop} (hg : ∀ t, f t → g t) (hr : ∀ l, S l → R l) : Agreement f S x y :=
  ⟨fun t ht => h.threads t (hg _ ht), fun l hl => h.bytes l (hr _ hl)⟩

theorem fits.mono {rec : StepOut Loc} (h : fits R W rec)
    (hr : ∀ l, R l → S l) (hw : ∀ l, W l → U l) : fits S U rec := by
  intro es he e h'
  have hh := h es he e h'
  unfold within at *
  split at hh
  · exact fun l hl => hr l (hh l hl)
  · exact fun l hl => hw l (hh l hl)
  · exact fun l hl => hr l (hh l hl)
  · exact fun l hl => ⟨hr l (hh l hl).1, hw l (hh l hl).2⟩
  · exact hh
  · exact hh.elim

theorem effect.mono {a : Event T} (h : effect g R W x a y)
    {f : T → Prop} (hg : ∀ t, g t → f t) (hr : ∀ l, R l → S l)
    (hw : ∀ l, W l → U l) : effect f S U x a y := by
  refine ⟨h.1.restrict (fun t ht h' => ht (hg t h')) (fun l hl h' => hl (hw l h')), ?_⟩
  have hh := h.2
  cases e : a.2 <;> rw [e] at hh
  · exact fits.mono hh hr hw
  · trivial

/-- Grow a footprint while preserving an additional invariant on the frame. -/
theorem Rule.Runs.protect {F H : State T → Prop} {k : ℕ}
    (h : (rule P g r R W).Runs F k x) (hx : H x)
    (hr : ∀ l, R l → S l) (hw : ∀ l, W l → U l)
    (rely : ∀ u v, Agreement g (fun l => S l ∨ U l) u v → H u → H v)
    (step : ∀ u a v, Block.effect g R W u a v → H u → H v) :
    (rule P g r S U).Runs (fun y => F y ∧ H y) k x := by
  have sub : ∀ a b : State T, (rule P g r S U).rely a b → (rule P g r R W).rely a b :=
    fun _ _ ha => Agreement.restrict ha (fun _ => id) (fun l hl => hl.imp (hr l) (hw l))
  induction k generalizing x with
  | zero => exact fun y hy => ⟨h y (sub _ _ hy), rely _ _ hy hx⟩
  | succ k ih =>
    intro y hy
    obtain ⟨hprog,hgo⟩ := h y (sub _ _ hy)
    refine ⟨hprog, fun a z ha hz => ?_⟩
    obtain ⟨he,hz'⟩ := hgo a z ha hz
    exact ⟨Block.effect.mono he (fun _ => id) hr hw, ih hz' (step _ _ _ he (rely _ _ hy hx))⟩

/-- A computation of a group. It requires only the initial bytes `R` and
specifies exactly the final bytes `W`. Other groups may run between steps. -/
def Spec (P : Machine T) (g : T → Prop) (r : ℕ) (R W : Loc → Prop)
    (x y : State T) : Prop :=
  ∃ k, ∀ v, Agreement g R x v → (rule P g r R W).Runs (Agreement g W y) k v

theorem Spec.change (h : Spec P g r R W x y) {a b : State T}
    (pre : Agreement g R x a) (post : Agreement g W y b) : Spec P g r R W a b := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,fun v hv => (hk _ (pre.trans hv)).map fun _ h' => post.symm.trans h'⟩

theorem Spec.inputs (h : Spec P g r R W x y) (hR : ∀ l, R l → S l) : Spec P g r S W x y := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k, fun v hv => (hk v (hv.restrict (fun _ => id) hR)).enlarge rfl
      (fun _ => id) (fun _ _ _ _ h _ => h) ?_ ?_⟩
  · exact fun _ _ h => h.restrict (fun _ => id) (fun _ hl => hl.imp (hR _) id)
  · exact fun _ _ _ h => h.mono (fun _ => id) hR (fun _ => id)

/-- Sequential composition, keeping the bytes left alone by either part. -/
theorem Spec.seq (p : Spec P g r R W x y) (q : Spec P g r S U y z)
    (init : ∀ l, S l → ¬ W l → x.mem l = y.mem l)
    (final : ∀ l, W l → ¬ U l → y.mem l = z.mem l) :
    Spec P g r (fun l => R l ∨ S l) (fun l => W l ∨ U l) x z := by
  obtain ⟨k,hk⟩ := p
  obtain ⟨m,hm⟩ := q
  let d := rule P g r (fun l => R l ∨ S l) (fun l => W l ∨ U l)
  refine ⟨m+k, fun v hv => ?_⟩
  have one := hk v (hv.restrict (fun _ => id) (fun _ => Or.inl))
  let J := fun v' : State T => ∀ l, S l → ¬ W l → x.mem l = v'.mem l
  have one' : d.Runs (fun v' => Agreement g W y v' ∧ J v') k v := by
    refine one.protect (fun l hl _ => hv.bytes l (.inr hl)) (fun _ => Or.inl) (fun _ => Or.inl) ?_ ?_
    · exact fun _ _ h f l hl h' => (f l hl h').trans (h.bytes l (.inl (.inr hl)))
    · exact fun _ _ _ h f l hl h' => (f l hl h').trans (h.1.bytes l h')
  refine one'.chain ?_ (fun _ => Agreement.refl _)
  rintro u ⟨hu,hu'⟩
  have mid : Agreement g S y u := by
    refine ⟨hu.threads, fun l hl => ?_⟩
    by_cases h : W l
    · exact hu.bytes _ h
    · exact (init l hl h).symm.trans (hu' _ hl h)
  let J' := fun v' : State T => ∀ l, W l → ¬ U l → y.mem l = v'.mem l
  have two : d.Runs (fun v' => Agreement g U z v' ∧ J' v') m u := by
    refine (hm _ mid).protect (fun _ hl _ => hu.bytes _ hl) (fun _ => Or.inr) (fun _ => Or.inr) ?_ ?_
    · exact fun _ _ h f l hl h' => (f l hl h').trans (h.bytes _ (.inr (.inl hl)))
    · exact fun _ _ _ h f l hl h' => (f l hl h').trans (h.1.bytes _ h')
  apply two.map
  rintro w ⟨hw,hw'⟩
  refine ⟨hw.threads, fun l hl => ?_⟩
  by_cases ht : U l
  · exact hw.bytes l ht
  · have hl' := hl.resolve_right ht
    exact (final l hl' ht).symm.trans (hw' _ hl' ht)

end PtxSym.Block

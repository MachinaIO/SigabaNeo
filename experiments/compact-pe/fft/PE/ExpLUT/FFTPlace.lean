import PE.ExpLUT.FFTSlide

/-!
# Transform layout at an arbitrary recursion tier

A forward tier opens the parent grid and extracts the odd frequencies.
The reverse tier scatters the reduced coefficients back to the odd rows.
No count or batch address is passed to the circuit.
-/

noncomputable section

namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Sweep.Router
open SigabaNeo SigabaNeo.Circuit Cslib Dim Stripes FlatPack FlatPack.Wire FlatFFT FlatTree

variable {D : Dims} {κ R r v z a : ℕ} {p : Plan} {e : Env} {s t : Bank D}
  {x : Mem D} {g : Shape}

structure Range (D : Dims) (κ : ℕ) (p : Plan) (e : Env) (R : ℕ) (g : Shape) : Prop
    extends Context D p e R where
  minR : 3 ≤ R
  size : g.e+3 ≤ R
  low : At κ e lowBits (mu g)
  exp : At κ e candidateSize g.e
  rows : Params κ e candidateSize 0 before g.e 0 (R-3)
  cols : Params κ e 0 lowBits beta 0 (mu g) g.p.l
  odd : Params κ e (lowBits+1) 0 after (mu g+1) 0 (R-2)

theorem coordinates (hc : Choice e v z a) (hg : g.e = degree z a) :
    g.p.l = z+2 ∧ mu g = z+2+a := by
  change g.e/2 = _ ∧ g.e - g.e/2 = _
  have := hc.lta
  unfold degree at hg
  omega

theorem ranges (h : Bounds D p e r R v) (hc : Choice e v z a)
    (hr : R = 2*v+6) (alloc : 2^R ≤ span p) (hg : g.e = degree z a) :
    Range D κ p e R g := by
  obtain ⟨hp,hm⟩ := coordinates hc hg
  have idx := hc.index
  have par := hc.parity
  have lim := h.choices
  have := hc.lta
  have := hc.ltz
  have ge : g.e + 3 ≤ R := by unfold degree at hg; omega
  have l : At κ e lowBits (mu g) := by
    constructor <;> simp [lowBits,beta,Size.eval,bindVar,idx,par,hm]
  have d : At κ e candidateSize g.e := by
    constructor <;> simp [candidateSize,Size.eval,bindVar,idx,par,degree,hg]
  refine ⟨⟨h.toRoom,alloc,h.space⟩,by omega,ge,l,d,?_,?_,?_⟩
  · refine ⟨d.val,?_,?_,fun _ => ⟨rfl,fun _ => rfl⟩,fun _ _ => ⟨rfl,fun _ => rfl⟩⟩
    all_goals simp [before,Size.eval,bindVar,lim,hr]
  · refine ⟨rfl,?_,?_,?_,?_⟩
    · simp [beta,Size.eval,idx,hp]
    · intro; simp [beta,Size.eval,bindVar,idx,hp]
    · intro; constructor <;> simp [lowBits,beta,Size.eval,bindVar,idx,par,hm]
    · intro j i; constructor <;> simp [lowBits,beta,Size.eval,bindVar,idx,par,hm]
  · refine ⟨(l.inc 1).val,?_,?_,fun _ => ⟨rfl,fun _ => rfl⟩,fun _ _ => ⟨rfl,fun _ => rfl⟩⟩
    all_goals simp [after,Size.eval,bindVar,lim,hr]

theorem wire_kept {xs : List String} (f : Preserves s t xs)
    (hu : "U" ∉ xs := by decide) (hl : "spread" ∉ xs := by decide)
    (hf : "input" ∉ xs := by decide) (ht : "part" ∉ xs := by decide) :
    Kept s t := ⟨congrFun (f _ hu) 0,f _ hl,fun b => by cases b; exact f _ hf; exact f _ ht⟩

theorem flip_run (h : Range D κ p e R g) (hu : s "U" 0 = 1)
    (hx : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e flip s t ∧ Kept s t ∧
      Has (t "X") 0 (2^R) (moves R [toggle (mu g+2)] x) := by
  have := h.size
  have := FlatPack.split g
  obtain ⟨t,rt,ft,xt⟩ := wire_run (γ := none) .route h.toContext hu (h.low.inc 2)
    (by omega) (by simp [Stable]) hx
  exact ⟨t,rt,wire_kept ft,xt⟩

theorem open_run (h : Range D κ p e R g) (hu : s "U" 0 = 1)
    (hx : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e toFrequency s t ∧ Kept s t ∧
      Has (t "X") 0 (2^R) (encode R g x) := by
  have := h.size
  have := FlatPack.split g
  obtain ⟨a,ra,fa,xa⟩ := plan_run false h.toContext h.minR hu h.rows
    (by omega) (show 0+(R-3)+3 ≤ R by omega) hx
  have ua := (wire_kept fa).unit.trans hu
  obtain ⟨b,rb,fb,xb⟩ := plan_run false h.toContext h.minR ua h.cols
    (by omega) (show mu g+g.p.l+2 ≤ R by omega) xa
  have ub := (wire_kept fb).unit.trans ua
  obtain ⟨c,rc,fc,xc⟩ := pad_run false h.toContext ub h.low xb
  have uc := (wire_kept fc).unit.trans ub
  obtain ⟨d,rd,fd,xd⟩ := pad_run false h.toContext uc (h.low.inc 1) xc
  obtain ⟨t,rt,ft,xt⟩ := pad_run false h.toContext ((wire_kept fd).unit.trans uc)
    (h.exp.inc 2) xd
  refine ⟨t,.cons ra (.cons rb (.cons rc (.cons rd (.cons rt .nil)))),
    ((((wire_kept fa).trans (wire_kept fb)).trans (wire_kept fc)).trans
      (wire_kept fd)).trans (wire_kept ft),?_⟩
  rw [FlatPack.encode,toGrid,moves_append]
  simpa only [done,Bool.false_eq_true,ite_false,zero_add,Nat.sub_zero,add_zero,
    show R-3-g.e=R-(g.e+3) by omega] using xt

theorem odd_run (rev : Bool) (h : Range D κ p e R g) (hu : s "U" 0 = 1)
    (hx : Has (s "X") 0 (2^R) x) :
    let gs := slide (mu g+1) 2 (R-(mu g+3))
    ∃ t, Runs D κ p e (oddRows rev) s t ∧ Kept s t ∧
      Has (t "X") 0 (2^R) (moves R (if rev then gs.reverse else gs) x) := by
  have := h.size
  have := FlatPack.split g
  obtain ⟨t,rt,ft,xt⟩ := plan_run rev h.toContext h.minR hu h.odd
    (by omega) (show 0+(R-2)+2 ≤ R by omega) hx
  refine ⟨t,rt,wire_kept ft,?_⟩
  simpa only [done,zero_add,show R-2-(mu g+1)=R-(mu g+3) by omega] using xt

theorem reduce_run (h : Range D κ p e R g) (hu : s "U" 0 = 1)
    (hx : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e toChild s t ∧ Kept s t ∧
      Has (t "X") 0 (2^R) (compress R g x) := by
  have := h.size
  have := FlatPack.split g
  obtain ⟨a,ra,fa,xa⟩ := wire_run (γ := none) .minus h.toContext hu (h.low.inc 1)
    (by omega) (by simp [Stable]) hx
  have ua := (wire_kept fa).unit.trans hu
  obtain ⟨b,rb,fb,xb⟩ := flip_run h ua xa
  obtain ⟨t,rt,ft,xt⟩ := odd_run true h (fb.unit.trans ua) xb
  refine ⟨t,.cons ra (.cons rb (.cons rt .nil)),((wire_kept fa).trans fb).trans ft,?_⟩
  rw [compress,toOdd,List.reverse_append,moves_append]
  exact xt

theorem inject_run (h : Range D κ p e R g) (hu : s "U" 0 = 1)
    (hx : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e fromChild s t ∧ Kept s t ∧
      Has (t "X") 0 (2^R) (inject R g x) := by
  obtain ⟨a,ra,fa,xa⟩ := odd_run false h hu hx
  have ua := fa.unit.trans hu
  obtain ⟨b,rb,fb,xb⟩ := flip_run h ua xa
  have ub := fb.unit.trans ua
  obtain ⟨c,rc,fc,xc⟩ := pad_run false h.toContext ub (h.low.inc 1) xb
  obtain ⟨t,rt,ft,xt⟩ := pad_run true h.toContext ((wire_kept fc).unit.trans ub) (h.low.inc 2) xc
  refine ⟨t,.cons ra (.cons rb (.cons rc (.cons rt .nil))),
    ((fa.trans fb).trans (wire_kept fc)).trans (wire_kept ft),?_⟩
  rw [inject,toOdd,moves_append]
  exact xt

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Sweep.Router

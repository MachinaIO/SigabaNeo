import PE.ExpLUT.FFTAssemble

/-!
# The short forward clock

One round reduces e-2 to the ceiling of half its value. A public
ceiling logarithm of e therefore suffices, including e = 3. Only the
shorter history needs space and the inverse visits each candidate once.
-/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Floating
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Stripes Stripes.Grid FlatTree Sweep

variable {D : Dims} {κ r R v z a j i : ℕ} {p : Plan} {e : Env} {s t u : Bank D}
  {side : Bool} {σ : Shape} {x : Mem D} {op : Node} {f : Shape → Mem D → Mem D}
variable {m : ℕ} {y final : Mem D}

def rounds (r : ℕ) := Nat.clog 2 r

theorem limits (h : 3 ≤ r) : 0 < rounds r ∧ depth r ≤ rounds r ∧ rounds r ≤ r := by
  have le : r ≤ 2 ^ rounds r := Nat.le_pow_clog (by decide : 1 < 2) _
  refine ⟨?_,Nat.clog_le_of_le_pow ((Nat.sub_le _ _).trans le),
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := r)).le⟩
  by_contra! bad
  rw [show rounds r = 0 by omega,pow_zero] at le
  omega

theorem ticks_eval (h : Bounds D p e r R v) : ticks.eval κ e = rounds r :=
  congrArg (Nat.clog 2) h.level

theorem rise_one (pays : Adapts D κ p r R v op (center R))
    (hr : R = 2*v+6) (alloc : 2^R ≤ span p) (h : Bounds D p e r R v)
    (hu : s "U" 0 = 1) (hs : History r 5 i s)
    (hx : Saved side s (level r i).cells (fed D r i x)) :
    ∃ t, Runs D κ p e (step side op) s t ∧ Still side s t ∧
      Saved side t (level r (i+1)).cells (fed D r (i+1) x) := by
  obtain ⟨t,rt,ft,out⟩ := step_run (σ := level r i) pays hr alloc h (fixed h.first 5 (height r i)).1
    (level_fits h.first i) hu (hs.head h.first) hx
  refine ⟨t,rt,ft,?_⟩
  by_cases hi : i < depth r
  · have good : 4 ≤ (level r i).e := by
      have := mt (stopped r 5 i).mp (Nat.not_le.mpr hi)
      rw [level,height,min_eq_left hi.le]; omega
    rw [ite_eq_left good] at out
    simp only [level,height,fed,min_eq_left hi.le,min_eq_left (show i+1 ≤ depth r by omega),tier_step,front_step] at out ⊢
    exact out
  · have bad : ¬4 ≤ (level r i).e := by
      rw [level,height,min_eq_right (by omega),end_exp h.first 5 le_rfl]; omega
    rw [ite_eq_right bad] at out
    simpa only [level,height,fed,min_eq_right (show depth r ≤ i by omega),
      min_eq_right (show depth r ≤ i+1 by omega)] using out

theorem climb_run (pays : Adapts D κ p r R v op (center R))
    (hr : R = 2*v+6) (alloc : 2^R ≤ span p) (h : Bounds D p e r R v)
    (hi : i < r) (prev : UpState r x y i s) :
    ∃ t, Runs D κ p e (climb op) s t ∧ UpState r x y (i+1) t := by
  obtain ⟨a,ra,fa,xa⟩ := rise_one pays hr alloc h prev.unit prev.stack prev.left
  have ua := fa.unit.trans prev.unit
  have sa := prev.stack.same fa.stack
  obtain ⟨b,rb,fb,yb⟩ := rise_one pays hr alloc h ua sa (prev.right.same fa.other)
  obtain ⟨t,rt,st,ft⟩ := push_run (κ := κ) h (fb.unit.trans ua) hi (sa.same fb.stack)
  refine ⟨t,.cons ra (.cons rb (.cons rt .nil)),?_,st,?_,?_⟩
  · rw [ft _ (by decide),fb.unit,ua]
  · exact xa.same ((ft _ (by decide)).trans fb.other)
  · exact yb.same (ft _ (by decide))

theorem rise_run (pays : Adapts D κ p r R v op (center R))
    (hr : R = 2*v+6) (alloc : 2^R ≤ span p) (h : Bounds D p e r R v)
    (hu : s "U" 0 = 1) (hx : Saved false s (2^r) x) (hy : Saved true s (2^r) y) :
    ∃ t, Runs D κ p e (rise op) s t ∧ UpState r x y (rounds r) t := by
  have init : UpState r x y 0 (put s "spread" 0 (↑r)) := by
    refine ⟨hu,history_init _ _ _,?_,?_⟩
    · simp only [level,fed,height,Nat.zero_min,active,add_zero]
      exact hx
    · simp only [level,fed,height,Nat.zero_min,active,add_zero]
      exact hy
  obtain ⟨t,rt,ht⟩ := Runs.loop_inv (I := UpState r x y) (sz := ticks) (ticks_eval h) init
    (fun j hj _ h0 => climb_run pays hr alloc (h.bind "rise" j) (hj.trans_le (limits h.first).2.2) h0)
  exact ⟨t,.cons (constant_run (value := "e") h.k hu (by decide) (by decide) h.level)
    (.cons rt .nil),ht⟩

theorem rows_run (h : Bounds D p e r R v)
    (ready : FlatLeaf.Ready D p e m (4*R+6))
    (hx : ∀ i < 2^r, zabs (x i) < 2^5) (prev : UpState r x y (rounds r) s) :
    ∃ t, Runs D κ p e middle s t ∧ DownState r (Sweep.result D r x y) (rounds r) t := by
  let g := tier r 5 (depth r)
  let X := front D r 5 (depth r) x
  let Y := front D r 5 (depth r) y
  have hc : g.cells = FlatTree.width r := active r 5 _
  have hw : FlatTree.width r ≤ 2^R := by have := h.active; omega
  have ha : g.cells ≤ m*8 := by rw [hc,← ready.length,h.f]; exact hw
  have hb : g.bits ≤ 4*R+6 := by
    have := h.depth
    exact (bits_le r 5 _ le_rfl).trans (by omega)
  have hf : (level r (rounds r)).cells = g.cells := by
    rw [level,height,min_eq_right (limits h.first).2.1]
  have xs := prev.left
  have ys := prev.right
  rw [hf,fed,height,min_eq_right (limits h.first).2.1] at xs ys
  obtain ⟨a,ra,fa,xa⟩ := transfer_run (κ := κ) (toBuf := "X") (fromBuf := "input")
    h s (by decide) (by decide)
  obtain ⟨b,rb,fb,yb⟩ := transfer_run (κ := κ) (toBuf := "Y") (fromBuf := "part")
    h a (by decide) (by decide)
  have xb : ∀ j < g.cells, b "X" j = X j := by
    intro j hj
    rw [fb _ (by decide)]
    have a' := xa j (hj.trans_le (hc.le.trans hw))
    rw [Nat.zero_add] at a'
    exact a'.trans (by simpa [Saved,channel,X] using xs j hj)
  have yb' : ∀ j < g.cells, b "Y" j = Y j := by
    intro j hj
    have b' := yb j (hj.trans_le (hc.le.trans hw))
    rw [Nat.zero_add,fa _ (by decide)] at b'
    exact b'.trans (by simpa [Saved,channel,Y] using ys j hj)
  have ub : b "U" 0 = 1 := by rw [fb _ (by decide),fa _ (by decide),prev.unit]
  obtain ⟨c,rc,fc,zc,_⟩ := FlatLeaf.bottom_run (κ := κ) ready ub h.small
    (FlatLeaf.final_width h.first) hb ha (front_short D r 5 _ le_rfl x hx) xb yb'
  obtain ⟨t,rt,ft,zt⟩ := transfer_run (κ := κ) (toBuf := "input") (fromBuf := "Z")
    h c (by decide) (by decide)
  refine ⟨t,.cons ra (.cons rb (.cons rc (.cons rt .nil))),?_,prev.stack.same ?_,?_⟩
  · rw [ft _ (by decide),fc _ (by decide),ub]
  · rw [ft _ (by decide),fc _ (by decide),fb _ (by decide),fa _ (by decide)]
  · refine ⟨bottom D (FlatTree.width r) g X Y,?_,?_⟩
    · rw [hf]
      intro j hj
      have zz := zc j hj
      rw [hc] at zz
      exact (zt j (hj.trans_le (hc.le.trans hw))).trans zz
    · rw [height,min_eq_right (limits h.first).2.1]
      rfl

open OrderedBack (Pending parent parent_le parent_three Frontier consume takeIf takeIf_run)

theorem prepare_run (h : Bounds D p e r R v) (hu : s "U" 0 = 1)
    (hs : History r 5 (rounds r) s) :
    ∃ t, Runs D κ p e prepare s t ∧ Preserves s t ["tmp","spread"] ∧
      Pending r (depth r) t := by
  have hr := h.first
  obtain ⟨pos,hd,le⟩ := limits hr
  have hist : History r 5 (rounds r-1+1) s := by rw [Nat.sub_add_cancel (by omega)]; exact hs
  obtain ⟨b,rb,sb,fb⟩ := pop_run (κ := κ) h (by omega) hist
  have fit : FitsRef D κ p e (ptr "spread" ticks) := by
    change ticks.eval κ e + 0 + 1 ≤ cap D p "spread" ∧ _
    rw [ticks_eval h,add_zero]
    exact ⟨(show rounds r + 1 ≤ r+1 by omega).trans (h.length.trans (h.toRoom.fits (by decide))),by decide⟩
  let c := put b "spread" (rounds r) 1
  have uc : b "U" 0 = 1 := by rw [fb _ (by decide),hu]
  have rc : Runs D κ p e (.copy (ptr "spread" ticks) (ptr "U") 1) b c := by
    simpa [Stripes.set,Stripes.get,ptr,Index.eval,ticks_eval h,uc,c] using
      Runs.copy_one (s := b) fit (x := ptr "U") (local_fits (by decide))
  let I (j : ℕ) (w : Bank D) :=
    Preserves s w ["tmp","spread"] ∧ Pending r (max (rounds r-j) (depth r)) w
  have init : I 0 c := by
    refine ⟨(fb.again (put_frame _ _ _ _)).more (by simp),?_⟩
    rw [Nat.sub_zero,max_eq_left hd]
    refine ⟨le,?_⟩
    intro j hj
    by_cases eq : j = rounds r
    · simp [c,put,eq,parent]
    · rw [show rounds r-j = rounds r-1-j+1 by omega,parent]
      simpa [c,put,eq] using sb j (by omega)
  have step : ∀ j < rounds r, ∀ w, I j w →
      ∃ u, Runs D κ p (bindVar e "trim" j) (takeIf 3) w u ∧ I (j+1) u := by
    rintro j _ w ⟨fw,hw⟩
    have uw : w "U" 0 = 1 := by rw [fw _ (by decide),hu]
    obtain ⟨u,ru,fu,su,_⟩ := takeIf_run (κ := κ) (value := 3) (h.bind "trim" j)
      uw hw (n := 3) rfl le_rfl (hr.trans_lt h.level_small)
    have eq : consume r (max (rounds r-j) (depth r)) 3 = max (rounds r-(j+1)) (depth r) := by
      simp only [consume,parent_three hr]
      split <;> omega
    rw [eq] at su
    exact ⟨u,ru,fw.again fu,su⟩
  obtain ⟨t,rt,ft,st⟩ := Runs.loop_inv (I := I) (sz := ticks) (ticks_eval h) init step
  exact ⟨t,.cons rb (.cons rc (.cons rt .nil)),ft,by simpa using st⟩

theorem start_run (h : Bounds D p e r R v) (start : DownState r final (rounds r) s) :
    ∃ t, Runs D κ p e prepare s t ∧ Frontier r final 0 t := by
  obtain ⟨t,rt,ft,st⟩ := prepare_run (κ := κ) h start.unit start.stack
  obtain ⟨x,hx,hf⟩ := start.value
  rw [level,height,min_eq_right (limits h.first).2.1] at hx
  rw [height,min_eq_right (limits h.first).2.1] at hf
  refine ⟨t,rt,by rw [ft _ (by decide),start.unit],depth r,le_rfl,st,?_,
    x,hx.same (ft _ (by decide)),hf⟩
  cases hd : depth r with
  | zero => exact Or.inl rfl
  | succ k =>
    right
    rw [parent]
    have := (stopped r 5 k).mp
    omega

/-- Drop-in replacement for Sweep.fall_run, including the full padded stack. -/
theorem fall_run (pays : LevelSpec D κ p r R v true op) (h : Bounds D p e r R v)
    (start : DownState r final (rounds r) s) :
    ∃ t, Runs D κ p e (fall op) s t ∧ s "U" 0 = t "U" 0 ∧ Saved false t (2^r) final := by
  obtain ⟨b,rb,hb⟩ := start_run (κ := κ) h start
  obtain ⟨t,rt,ut,i,_,_,lo,x,hx,hf⟩ := OrderedBack.walk_run pays h hb
  have done : i = 0 := by
    have := parent_le h.first i
    have := h.cover
    omega
  subst i
  change x = final at hf
  rw [hf,active,add_zero] at hx
  exact ⟨t,.cons rb (.cons rt .nil),start.unit.trans ut.symm,hx⟩

theorem both_run {fwd rev : Node} (forward : Adapts D κ p r R v fwd (center R))
    (hr : R = 2*v+6) (alloc : 2^R ≤ span p) (reverse : LevelSpec D κ p r R v true rev) (h : Bounds D p e r R v)
    (ready : FlatLeaf.Ready D p e m (4*R+6))
    (hu : s "U" 0 = 1) (hx : Saved false s (2^r) x) (hy : Saved true s (2^r) y)
    (small : ∀ i < 2^r, zabs (x i) < 2^5) :
    ∃ t, Runs D κ p e (both fwd rev) s t ∧ t "U" 0 = 1 ∧
      Saved false t (2^r) (FlatTree.run D r 5 x y) := by
  obtain ⟨a,ra,ha⟩ := rise_run forward hr alloc h hu hx hy
  obtain ⟨b,rb,hb⟩ := rows_run (κ := κ) h ready small ha
  obtain ⟨t,rt,ut,out⟩ := fall_run reverse h hb
  refine ⟨t,.cons ra (.cons rb (.cons rt .nil)),ut.symm.trans hb.unit,?_⟩
  intro j hj
  rw [out j hj]
  change Sweep.result D r x y j = FlatTree.row D (2^r) (Sweep.result D r x y) 0 j
  simp [FlatTree.row,hj]

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Floating

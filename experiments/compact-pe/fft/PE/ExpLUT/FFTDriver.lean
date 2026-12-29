import PE.ExpLUT.FFTWalk

/-!
# Running a breadth-first transform with public control

After reaching exponent three, later iterations do no work on live
coefficients. The counter and its history still advance on every tick.
The reverse loop pops precisely one descriptor before each inverse.
-/

noncomputable section

namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Sweep
open SigabaNeo SigabaNeo.Circuit Cslib Dim Stripes FlatTree

variable {D : Dims} {κ r R v i j : ℕ} {p : Plan} {e : Env} {s t : Bank D}
  {x y z : Mem D} {op : Node} {side : Bool}

def height (r i : ℕ) := min i (depth r)
def level (r i : ℕ) := tier r 5 (height r i)
def fed (D : Dims) (r i : ℕ) (x : Mem D) := front D r 5 (height r i) x

theorem level_fits (h : 3 ≤ r) (i : ℕ) : Fits r (level r i) := by
  refine ⟨(fixed h 5 _).2, fits _ _ _ (min_le_right _ _), ?_⟩
  intro he
  have hl : ¬ depth r ≤ height r i := fun a => by
    have q := (stopped r 5 _).mpr a
    unfold level at he
    omega
  rw [level,← tier_step]
  exact fits _ _ _ (by omega)

theorem History.head (hs : History r 5 i s) (hr : 3 ≤ r) :
    s "spread" 0 = ((level r i).e : ℕ) := by
  rw [hs 0 (by omega), Nat.sub_zero]
  rcases le_total i (depth r) with h|h
  · simp only [level,height,min_eq_left h]
  · simp only [level,height,min_eq_right h,end_exp hr 5 h,end_exp hr 5 (le_refl _)]

theorem Saved.same {m : ℕ} (ha : Saved side s m x)
    (eq : t (channel side) = s (channel side)) : Saved side t m x := by
  unfold Saved
  rw [eq]; exact ha

theorem rise_one (pays : LevelSpec D κ p r R v false op) (h : Bounds D p e r R v)
    (hu : s "U" 0 = 1) (hs : History r 5 i s)
    (hx : Saved side s (level r i).cells (fed D r i x)) :
    ∃ t, Runs D κ p e (walk side op) s t ∧ Still side s t ∧
      Saved side t (level r (i+1)).cells (fed D r (i+1) x) := by
  have start : Saved side s (fromCount false (level r i)) (fed D r i x) := by
    unfold fromCount; split <;> exact hx
  obtain ⟨t,rt,ft,out⟩ := walk_run pays (level_fits h.first i) h hu (hs.head h.first) start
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

structure UpState (r : ℕ) (x y : Mem D) (i : ℕ) (s : Bank D) : Prop where
  unit : s "U" 0 = 1
  stack : History r 5 i s
  left : Saved false s (level r i).cells (fed D r i x)
  right : Saved true s (level r i).cells (fed D r i y)

theorem climb_run (pays : LevelSpec D κ p r R v false op) (h : Bounds D p e r R v)
    (hi : i < r) (prev : UpState r x y i s) :
    ∃ t, Runs D κ p e (climb op) s t ∧ UpState r x y (i+1) t := by
  obtain ⟨a,ra,fa,xa⟩ := rise_one pays h prev.unit prev.stack prev.left
  have ua := fa.unit.trans prev.unit
  have sa := prev.stack.same fa.stack
  obtain ⟨b,rb,fb,yb⟩ := rise_one pays h ua sa (prev.right.same fa.other)
  obtain ⟨t,rt,st,ft⟩ := push_run (κ := κ) h (fb.unit.trans ua) hi (sa.same fb.stack)
  refine ⟨t,.cons ra (.cons rb (.cons rt .nil)),?_,st,?_,?_⟩
  · rw [ft _ (by decide),fb.unit,ua]
  · exact xa.same ((ft _ (by decide)).trans fb.other)
  · exact yb.same (ft _ (by decide))

theorem rise_run (pays : LevelSpec D κ p r R v false op) (h : Bounds D p e r R v)
    (hu : s "U" 0 = 1) (hx : Saved false s (2^r) x) (hy : Saved true s (2^r) y) :
    ∃ t, Runs D κ p e (rise op) s t ∧ UpState r x y r t := by
  have init : UpState r x y 0 (put s "spread" 0 (↑r)) := by
    refine ⟨hu,history_init _ _ _,?_,?_⟩
    · simp only [level,fed,height,Nat.zero_min,active,add_zero]
      exact hx
    · simp only [level,fed,height,Nat.zero_min,active,add_zero]
      exact hy
  obtain ⟨t,rt,ht⟩ := Runs.loop_inv (I := UpState r x y) (sz := "e") h.level init
    (fun j hj _ h0 => climb_run pays (h.bind "rise" j) hj h0)
  exact ⟨t,.cons (constant_run (value := "e") h.k hu (by decide) (by decide) h.level)
    (.cons rt .nil),ht⟩

structure DownState (r : ℕ) (final : Mem D) (i : ℕ) (s : Bank D) : Prop where
  unit : s "U" 0 = 1
  stack : History r 5 i s
  value : ∃ z, Saved false s (level r i).cells z ∧ back D r 5 (height r i) z = final

theorem retreat_run (pays : LevelSpec D κ p r R v true op) (h : Bounds D p e r R v)
    (hi : i < r) (prev : DownState r z (i+1) s) :
    ∃ t, Runs D κ p e (retreat op) s t ∧ DownState r z i t := by
  obtain ⟨u,ru,su,fu⟩ := pop_run (κ := κ) h hi prev.stack
  obtain ⟨a,ha,hz⟩ := prev.value
  have hu : u "U" 0 = 1 := by rw [fu _ (by decide),prev.unit]
  have here : Saved false u (level r (i+1)).cells a := ha.same (fu _ (by decide))
  have beginAt : Saved false u (fromCount true (level r i)) a := by
    by_cases hj : i < depth r
    · have good : 4 ≤ (level r i).e := by
        have := mt (stopped r 5 i).mp (Nat.not_le.mpr hj)
        rw [level,height,min_eq_left hj.le]; omega
      rw [fromCount,ite_eq_left good]
      simp only [level,height,min_eq_left hj.le,min_eq_left (show i+1 ≤ depth r by omega),tier_step] at here ⊢
      exact here
    · have bad : ¬4 ≤ (level r i).e := by
        rw [level,height,min_eq_right (by omega),end_exp h.first 5 le_rfl]; omega
      rw [fromCount,ite_eq_right bad]
      simpa only [level,height,min_eq_right (show depth r ≤ i by omega),
        min_eq_right (show depth r ≤ i+1 by omega)] using here
  obtain ⟨t,rt,ft,ht⟩ := walk_run pays (level_fits h.first i) h hu (su.head h.first) beginAt
  refine ⟨t,.cons ru (.cons rt .nil),ft.unit.trans hu,su.same ft.stack,?_⟩
  split at ht
  · rename_i hj
    have small : i < depth r := by
      by_contra! hk
      rw [level,height,min_eq_right hk,end_exp h.first 5 le_rfl] at hj
      omega
    refine ⟨changeLevel D r true (level r i) a,ht,?_⟩
    simpa only [level,height,min_eq_left small.le,min_eq_left (show i+1 ≤ depth r by omega),back_step,
      changeLevel,ite_true] using hz
  · rename_i hj
    have large : depth r ≤ i := by
      by_contra! hk
      rw [level,height,min_eq_left hk.le] at hj
      have := (stopped r 5 i).mp (by omega)
      omega
    refine ⟨a,ht,?_⟩
    simpa only [height,min_eq_right large,min_eq_right (show depth r ≤ i+1 by omega)] using hz

theorem fall_run (pays : LevelSpec D κ p r R v true op) (h : Bounds D p e r R v)
    (start : DownState r z r s) :
    ∃ t, Runs D κ p e (fall op) s t ∧ s "U" 0 = t "U" 0 ∧ Saved false t (2^r) z := by
  have init : DownState r z (r-0) s := start
  have step : ∀ i < r, ∀ t, DownState r z (r-i) t →
      ∃ u, Runs D κ p (bindVar e "fall" i) (retreat op) t u ∧ DownState r z (r-(i+1)) u := by
    intro i hi u hu
    rw [show r-i = r-(i+1)+1 by omega] at hu
    exact retreat_run pays (h.bind "fall" i) (by omega) hu
  obtain ⟨t,rt,ht⟩ := Runs.loop_inv (I := fun j => DownState r z (r-j)) (sz := "e")
    h.level init step
  refine ⟨t,rt,start.unit.trans ht.unit.symm,?_⟩
  obtain ⟨a,ha,hz⟩ := ht.value
  rw [Nat.sub_self] at ha hz
  change a = z at hz
  rw [hz] at ha
  simpa only [level,height,Nat.zero_min,active,add_zero] using ha

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Sweep

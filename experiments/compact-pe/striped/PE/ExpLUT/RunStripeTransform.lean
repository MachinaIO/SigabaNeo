import PE.ExpLUT.RunStripePassSpec

/-!
# Execution of a streamed transform

The outer loop materializes rows of the forward transform in coefficient-major
order. In the other direction, it accumulates the staggered differences without
ever allocating a second table. The inner loop uses the same padded rotation
for both directions.
-/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Grid Finset

variable {D : Dims} {κ : ℕ} {p : Plan} {e : Env} {s t u : Bank D} {inv : Bool}
  {rows : Rows D} {xs ys : List String} {b : String}

theorem Preserves.chain (a : Preserves s t xs) (c : Preserves t u ys) :
    Preserves s u (xs ++ ys) := by
  intro b hb
  rw [List.mem_append,not_or] at hb
  exact (c b hb.2).trans (a b hb.1)

theorem Preserves.more (a : Preserves s t xs) (h : ∀ b ∈ xs, b ∈ ys) :
    Preserves s t ys :=
  fun b hb => a b fun hx => hb (h b hx)

theorem Preserves.again (a : Preserves s t xs) (c : Preserves t u xs) :
    Preserves s u xs := fun b hb => (c b hb).trans (a b hb)

theorem Preserves.fixed (a : Preserves s t xs) (h : Fixed p s)
    (hx : ∀ b ∈ constants, b ∉ xs) : Fixed p t :=
  h.keep fun b hb => a b (hx b hb)

theorem cap_local (hb : b ∈ localNames) : cap D p b = 3 * span p := by
  have hx : b ≠ "PX" := by rintro rfl; revert hb; decide
  have hy : b ≠ "PY" := by rintro rfl; revert hb; decide
  have hz : b ≠ "PZ" := by rintro rfl; revert hb; decide
  have ht : b ≠ "table" := by rintro rfl; revert hb; decide
  simp [cap,hx,hy,hz,ht,hb]

theorem local_fits (hb : b ∈ localNames) : FitsRef D κ p e (ptr b) := by
  change 0 + 1 ≤ cap D p b ∧ 0 < 1
  rw [cap_local hb]
  have := span_pos p
  omega

theorem put_frame (s : Bank D) (b : String) (i : ℕ) (x : ZMod D.q) :
    Preserves s (put s b i x) [b] :=
  fun _ hn => Function.update_of_ne (by simpa using hn) _ _

theorem zero_run (hp : Params D p e) (ho : s "O" 0 = 0) (hb : b ∈ localNames)
    (hne : b ≠ "O") :
    ∃ t, Runs D κ p e (Slots.zero b) s t ∧ Preserves s t [b] ∧
      ∀ j < span p, t b j = 0 := by
  let I := fun (k : ℕ) (t : Bank D) => Preserves s t [b] ∧ ∀ j < k, t b j = 0
  refine Runs.loop_inv (I := I) (n := span p) hp.f ⟨fun _ _ => rfl, by simp⟩ ?_
  intro j hj v hv
  have hi : (cell b).idx.eval κ (bindVar e "c" j) = j := by
    change 0 + (1 * bindVar e "c" j "c" + 0) = j
    simp [bindVar]
  have hf : FitsRef D κ p (bindVar e "c" j) (cell b) := by
    change (cell b).idx.eval κ (bindVar e "c" j) + 1 ≤ cap D p b ∧ 0 < 1
    rw [hi, cap_local hb]
    omega
  have run := Runs.copy_one (s := v) hf (local_fits (b := "O") (by decide))
  change Runs _ _ _ _ _ _ (put v b ((cell b).idx.eval κ (bindVar e "c" j)) (v "O" 0)) at run
  rw [hi, hv.1 "O" (by simp [Ne.symm hne]), ho] at run
  refine ⟨_, run, hv.1.again (put_frame _ _ _ _), ?_⟩
  intro i h
  by_cases he : i = j
  · subst i; simp [put]
  · simpa [put, he] using hv.2 i (by omega)

theorem clear_run (hp : Params D p e) (ho : s "O" 0 = 0) (hb : b ∈ localNames) :
    ∃ t, Runs D κ p e (Slots.scalar b "O") s t ∧ Preserves s t [b] ∧ t b 0 = 0 := by
  have h : Runs D κ p e (Slots.scalar b "O") s (put s b 0 (s "O" 0)) :=
    Runs.copy_one (local_fits hb) (local_fits (by decide))
  exact ⟨_,h,put_frame _ _ _ _,by simp [put,ho]⟩

def passNames := "other" :: rowWork

def computeNodes (inv : Bool) : List Node := [
  Slots.zero "sum", Slots.scalar "pos" "O",
  sub (ptr "other") (ptr "period") (ptr "twiddle"),
  .loop "j" "T" (Slots.rotateRow inv)]

theorem run_compute (rotate : RotateSpec) (hp : Params D p e) (hf : Fixed p s)
    (hr : Origin p s inv rows) (hk : e "k" < p.T)
    (ht : s "twiddle" 0 = ↑(e "k" * p.step)) :
    ∃ u, Runs D κ p e (.seq (computeNodes inv)) s u ∧ Preserves s u passNames ∧
      ∀ i < p.P, u "sum" i = trans p inv rows (e "k") i := by
  obtain ⟨a,ra,fa,ha⟩ := zero_run (b := "sum") (κ := κ) hp hf.zero (by decide) (by decide)
  obtain ⟨b,rb,fb,hb⟩ := clear_run (s := a) (b := "pos") (κ := κ) hp
    (by rw [fa _ (by decide)]; exact hf.zero) (by decide)
  let c := put b "other" 0 (b "period" 0 - b "twiddle" 0)
  have rc : Runs D κ p e (sub (ptr "other") (ptr "period") (ptr "twiddle")) b c :=
    Runs.sub hp.k (local_fits (by decide)) (local_fits (by decide)) (local_fits (by decide))
  have fc : Preserves b c ["other"] := put_frame _ _ _ _
  have f : Preserves s c passNames := ((fa.chain fb).chain fc).more (by decide)
  have hc : c "other" 0 = ↑(p.P - e "k"*p.step) := by
    rw [Nat.cast_sub (p.shift_lt hk).le]
    simp only [c, put, Function.update_self, fb "period" (by decide), fa "period" (by decide),
      fb "twiddle" (by decide), fa "twiddle" (by decide), hf.period, ht]
  let I := fun j (v : Bank D) => Preserves c v rowWork ∧
    v "pos" 0 = ↑(j*p.m) ∧ ∀ i < span p, v "sum" i =
      if i < p.P then horner p inv rows (e "k") j i else 0
  have init : I 0 c := by
    refine ⟨fun _ _ => rfl, ?_, ?_⟩
    · rw [fc _ (by decide), hb]; simp
    · intro i hi
      rw [fc _ (by decide), fb _ (by decide), ha i hi]
      simp [horner]
  have out : ∃ u, Runs D κ p e (.loop "j" "T" (Slots.rotateRow inv)) c u ∧ I p.T u := by
    refine Runs.loop_inv hp.t init ?_
    intro j hj v hv
    have fv : Preserves s v passNames := f.again (hv.1.more (by decide))
    have hr' : Origin p v inv rows := hr.keep (by split <;> exact fv _ (by decide))
    have ej : bindVar e "j" j "j" = j := by simp [bindVar]
    have ek : bindVar e "j" j "k" = e "k" := by simp [bindVar]
    obtain ⟨w,rw',fw,hw,hw'⟩ := rotate (κ := κ) (hp.bind "j" j (by decide))
      (fv.fixed hf (by decide)) hr' (by rw [ej]; exact hj) (by rw [ek]; exact hk)
      (by rw [ej]; exact hv.2.1) (by rw [ek,fv _ (by decide),ht])
      (by rw [ek,hv.1 _ (by decide),hc]) (by rw [ek,ej]; exact hv.2.2)
    rw [ej] at hw
    rw [ej,ek] at hw'
    exact ⟨w,rw',hv.1.again fw,hw,hw'⟩
  obtain ⟨u,ru,fu,_,hu⟩ := out
  refine ⟨u,.cons ra (.cons rb (.cons rc (.cons ru .nil))),f.again (fu.more (by decide)),?_⟩
  intro i hi
  exact (hu i (hi.trans (period_lt_span p))).trans (ite_eq_left hi)

def sumRows (p : Plan) (rows : Rows D) (k i : ℕ) : ZMod D.q :=
  ∑ f ∈ range k, if f*p.m ≤ i ∧ i-f*p.m < p.M then
    diff p (trans p true rows f) (i-f*p.m) else 0

theorem sumRows_end (p : Plan) (rows : Rows D) :
    sumRows p rows p.T = spread p (trans p true rows) := by
  funext i
  unfold sumRows spread
  refine sum_congr rfl fun f _ => ?_
  split_ifs with h
  · rw [sum_eq_single_of_mem (i-f*p.m) (mem_range.mpr h.2)
      (fun j _ hj => ite_eq_right (by omega)), ite_eq_left (by omega)]
  · symm
    refine sum_eq_zero fun j hj => ?_
    rw [mem_range] at hj
    exact ite_eq_right (by omega)

def Filled (p : Plan) (inv : Bool) (rows : Rows D) (k : ℕ) (s : Bank D) : Prop :=
  if inv then s "target" 0 = ↑(k*p.m) ∧ ∀ i < span p, s "spread" i = sumRows p rows k i
  else ∀ f < k, ∀ i < p.P, s "table" (i*p.T+f) = trans p false rows f i

def transformNames (inv : Bool) := ["twiddle","other"] ++ rowWork ++
  if inv then ["spread","target"] else ["table"]

theorem Filled.keep {k : ℕ} (h : Filled p inv rows k s)
    (f : Preserves s t ("twiddle" :: passNames)) : Filled p inv rows k t := by
  unfold Filled at *
  simp only [f "target" (by decide),f "spread" (by decide),f "table" (by decide)]
  exact h

theorem run_store (save : SaveSpec) (stage : StageSpec)
    (hp : Params D p e) (hf : Fixed p s) (hk : e "k" < p.T)
    (hu : Filled p inv rows (e "k") s)
    (h : ∀ i < p.P, s "sum" i = trans p inv rows (e "k") i) :
    ∃ t, Runs D κ p e (Slots.saveRow inv) s t ∧ Preserves s t (transformNames inv) ∧ t "twiddle" = s "twiddle" ∧
      Filled p inv rows (e "k"+1) t := by
  cases inv
  · obtain ⟨t,rt,ft,ht⟩ := stage (κ := κ) (s := s) hp hk
    refine ⟨t,rt,ft.more (by decide),ft _ (by decide),?_⟩
    simp only [Filled, Bool.false_eq_true, ite_false] at hu ⊢
    intro f hfk i hi
    rw [ht f (by omega) i hi]
    split_ifs with he
    · subst f; exact h i hi
    · exact hu f (by omega) i hi
  · simp only [Filled, ite_true] at hu
    obtain ⟨t,rt,ft,ht,hs⟩ := save (κ := κ) hp hf hk hu.1 h
    refine ⟨t,rt,ft.more (by decide),ft _ (by decide),ht,?_⟩
    intro i hi
    rw [hs i hi,hu.2 i hi,sumRows,sumRows,sum_range_succ]

def rowBody (inv : Bool) := Node.seq (computeNodes inv ++
  [Slots.saveRow inv, Slots.plus "twiddle" "stride"])

theorem run_row (rotate : RotateSpec) (save : SaveSpec) (stage : StageSpec)
    (hp : Params D p e) (hf : Fixed p s) (hr : Origin p s inv rows) (hk : e "k" < p.T)
    (ht : s "twiddle" 0 = ↑(e "k"*p.step)) (hu : Filled p inv rows (e "k") s) :
    ∃ t, Runs D κ p e (rowBody inv) s t ∧ Preserves s t (transformNames inv) ∧
      t "twiddle" 0 = ↑((e "k"+1)*p.step) ∧ Filled p inv rows (e "k"+1) t := by
  obtain ⟨v,rv,fv,hv⟩ := run_compute (κ := κ) rotate hp hf hr hk ht
  obtain ⟨w,rw',fw,tw,hw⟩ := run_store (κ := κ) save stage hp (fv.fixed hf (by decide))
    hk (hu.keep (fv.more (by decide))) hv
  let u := put w "twiddle" 0 (w "twiddle" 0 + w "stride" 0)
  have ru : Runs D κ p e (Slots.plus "twiddle" "stride") w u :=
    Runs.add hp.k (local_fits (by decide)) (local_fits (by decide)) (local_fits (by decide))
  have fu : Preserves w u ["twiddle"] := put_frame _ _ _ _
  have fs : Preserves s w (transformNames inv) := (fv.more (by cases inv <;> decide)).again fw
  refine ⟨u,rv.append (.cons rw' (.cons ru .nil)),fs.again (fu.more (by cases inv <;> decide)),
    ?_,hw.keep (fu.more (by decide))⟩
  simp only [u, put, Function.update_self, tw, fv "twiddle" (by decide),ht,
    fs "stride" (by cases inv <;> decide),hf.stride,Nat.add_mul,one_mul,Nat.cast_add]

theorem transform_runs (rotate : RotateSpec) (save : SaveSpec) (stage : StageSpec)
    (hp : Params D p e) (hf : Fixed p s) (hr : Origin p s inv rows)
    (hi : Filled p inv rows 0 s) :
    ∃ t, Runs D κ p e (Slots.transform inv) s t ∧ Preserves s t (transformNames inv) ∧
      Filled p inv rows p.T t := by
  obtain ⟨a,ra,fa,ha⟩ := clear_run (κ := κ) (b := "twiddle") hp hf.zero (by decide)
  let I := fun (k : ℕ) (v : Bank D) => Preserves s v (transformNames inv) ∧
    v "twiddle" 0 = ↑(k*p.step) ∧ Filled p inv rows k v
  have init : I 0 a :=
    ⟨fa.more (by cases inv <;> decide),by simp [ha],hi.keep (fa.more (by decide))⟩
  have out : ∃ t, Runs D κ p e (.loop "k" "T" (rowBody inv)) a t ∧ I p.T t := by
    refine Runs.loop_inv hp.t init ?_
    intro k hk v hv
    have hfv := hv.1.fixed hf (by cases inv <;> decide)
    have hrv : Origin p v inv rows := hr.keep (by
      cases inv <;> exact hv.1 _ (by decide))
    have he : bindVar e "k" k "k" = k := by simp [bindVar]
    obtain ⟨w,rw',fw,tw,hw⟩ := run_row (κ := κ) rotate save stage
      (hp.bind "k" k (by decide)) hfv hrv (by rw [he]; exact hk)
      (by rw [he]; exact hv.2.1) (by rw [he]; exact hv.2.2)
    rw [he] at tw hw
    exact ⟨w,rw',hv.1.again fw,tw,hw⟩
  obtain ⟨u,ru,fu,_,hu⟩ := out
  exact ⟨u,.cons ra (.cons ru .nil),fu,hu⟩

def TransformSpec : Prop :=
  ∀ {D : Dims} {κ : ℕ} {p : Plan} {e : Env} {s : Bank D} {inv : Bool} {rows : Rows D},
    Params D p e → Fixed p s → Origin p s inv rows → Filled p inv rows 0 s →
    ∃ t, Runs D κ p e (Slots.transform inv) s t ∧ Preserves s t (transformNames inv) ∧
      Filled p inv rows p.T t

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes

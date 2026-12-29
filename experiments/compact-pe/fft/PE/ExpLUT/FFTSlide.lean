import PE.ExpLUT.FFTClock

/-!
# Relocating a block across a fixed gap

A placement starts at address bit b+lo. Its M-lo active moves each
cross a gap of k bits. Forward runs visit descending positions, and
the inverse executes the reversed list in a single ascending loop.
-/

noncomputable section

namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Sweep.Router
open SigabaNeo SigabaNeo.Circuit Cslib Dim Stripes Stripes.Grid FlatPack FlatPack.Wire FlatFFT

variable {D : Dims} {κ R b k m lo i j : ℕ} {p : Plan} {e : Env} {s t : Bank D}
  {A M B : Size} {rev : Bool} {x : Mem D}

def edits := ["Y","tmp"] ++ scratch

theorem pair_run (rev : Bool) (h : Context D p e R) (hr : 3 ≤ R)
    (cl : Clock R lo m s) (hi : i < m) (bi : At κ e B b) (hm : b+m+k ≤ R)
    (ix : e "wireIndex" = i) (ht : rev = false → e "tick" = j ∧ j < m)
    (hx : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e (pair rev B k) s t ∧ Preserves s t edits ∧
      Has (t "X") 0 (2^R) (if fire rev lo m i j then moves R (trades rev (b+i) k) x else x) := by
  obtain ⟨a,ra,fa,ha⟩ := signal_run (κ := κ) rev h hr cl hi (by omega) ix ht
  let y := writes a "Y" (2^R) (a "X")
  have ry : Runs D κ p e (scanTo "Y" (.copy "X")) a y :=
    scan_run _ h.toRoom (by decide) (by decide) (by decide)
  have fy : Preserves a y ["Y"] := writes_frame _ _
  have u := (cl.same fa).same fy
  have aty : At κ e (B+"wireIndex") (b+i) :=
    ⟨by simp [Size.eval,bi.val,ix],by intro i; simp [Size.eval,bi.stable,bindVar,ix]⟩
  have xy : Has (y "X") 0 (2^R) x := by rw [fy _ (by decide),fa _ (by decide)]; exact hx
  obtain ⟨c,rc,fc,xc⟩ := swapPair_run rev h u.unit aty (show b+i+k < R by omega) xy
  obtain ⟨t,rt,ft,xt⟩ := mux_run (κ := κ) h c
  refine ⟨t,.cons ra (.cons ry (.cons rc (.cons rt .nil))),
    (((fa.chain fy).chain fc).chain ft).more (by simp [edits,scratch]),?_⟩
  intro l hl
  rw [Nat.zero_add,xt l hl,fc "tmp" (by decide),fy _ (by decide),ha]
  by_cases f : fire rev lo m i j
  · rw [ite_eq_left f,ite_eq_right (active_one D),ite_eq_left f]
    simpa using xc l hl
  · rw [ite_eq_right f,ite_eq_left rfl,ite_eq_right f,fc "Y" (by decide)]
    rw [show y "Y" l = a "X" l from writes_before _ hl,fa _ (by decide)]
    simpa using hx l hl

theorem seek_run (h : Context D p e R) (hr : 3 ≤ R)
    (cl : Clock R lo m s) (hj : j < m)
    (bi : ∀ i, At κ (bindVar e "wireIndex" i) B b) (hm : b+m+k ≤ R)
    (ht : e "tick" = j) (lim : M.eval κ e = m) (hx : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e (seek B M k) s t ∧ Preserves s t edits ∧
      Has (t "X") 0 (2^R)
        (if lo ≤ m-1-j then moves R (trades false (b+(m-1-j)) k) x else x) := by
  let a := m-1-j
  let y := if lo ≤ a then moves R (trades false (b+a) k) x else x
  let val (i : ℕ) := if a < i then y else x
  let I (i : ℕ) (v : Bank D) := Preserves s v edits ∧ Has (v "X") 0 (2^R) (val i)
  have first : I 0 s := ⟨fun _ _ => rfl,by simpa [val] using hx⟩
  have step : ∀ i < m, ∀ v, I i v →
      ∃ t, Runs D κ p (bindVar e "wireIndex" i) (pair false B k) v t ∧ I (i+1) t := by
    rintro i hi v ⟨fv,hv⟩
    have c := cl.same fv
    obtain ⟨t,rt,ft,xt⟩ := pair_run (j := j) false (h.bind "wireIndex" i) hr c hi (bi i) hm
      (by simp [bindVar]) (by intro _;exact ⟨by simp [bindVar,ht],hj⟩) hv
    refine ⟨t,rt,fv.again ft,?_⟩
    by_cases ha : i = a
    · subst i
      have f : fire false lo m a j ↔ lo ≤ a := by unfold fire a; simp; omega
      simpa only [val,lt_self_iff_false,ite_false,f,y,Nat.lt_succ_self,ite_true] using xt
    · have miss : ¬ fire false lo m i j := by unfold fire; simp; unfold a at ha; omega
      have eq : a < i+1 ↔ a < i := by omega
      simpa only [ite_eq_right miss,val,eq] using xt
  obtain ⟨t,rt,ft,xt⟩ := Runs.loop_inv (I := I) lim first step
  exact ⟨t,rt,ft,by simpa only [val,ite_eq_left (show a < m by unfold a;omega)] using xt⟩

theorem slide_high (d k n : ℕ) :
    slide d k (n+1) = trade (d+n) (d+n+k) ++ slide d k n := by
  induction n generalizing d with
  | zero => simp [slide]
  | succ n ih =>
    rw [slide,ih,show d+1+n=d+(n+1) by omega,List.append_assoc]
    rfl

theorem moves_append (a b : List Gate) (x : Mem D) :
    moves R (a++b) x = moves R b (moves R a x) := List.foldl_append

def portion (rev : Bool) (b k lo m j : ℕ) :=
  if rev then (slide (b+lo) k (j-lo)).reverse
  else slide (b + max lo (m-j)) k (min j (m-lo))

def done (rev : Bool) (b k lo m : ℕ) :=
  let gs := slide (b+lo) k (m-lo)
  if rev then gs.reverse else gs

theorem prefix_rev (b k lo m j : ℕ) :
    portion true b k lo m (j+1) =
      if lo ≤ j then portion true b k lo m j ++ trades true (b+j) k
      else portion true b k lo m j := by
  simp only [portion,ite_true]
  split
  · rw [show j+1-lo=j-lo+1 by omega,slide_high,List.reverse_append,
      show b+lo+(j-lo) = b+j by omega]
    rfl
  · rw [show j+1-lo=0 by omega,show j-lo=0 by omega]

theorem prefix_fwd (b k lo m j : ℕ) (hj : j < m) :
    portion false b k lo m (j+1) =
      if lo ≤ m-1-j then portion false b k lo m j ++ trades false (b+(m-1-j)) k
      else portion false b k lo m j := by
  simp only [portion,Bool.false_eq_true,ite_false]
  split
  · rw [max_eq_right (show lo ≤ m-(j+1) by omega),max_eq_right (show lo ≤ m-j by omega),
      min_eq_left (show j+1 ≤ m-lo by omega),min_eq_left (show j ≤ m-lo by omega),
      slide,show b+(m-(j+1))+1 = b+(m-j) by omega,show m-(j+1)=m-1-j by omega]
    rfl
  · rw [min_eq_right (show m-lo ≤ j+1 by omega),min_eq_right (show m-lo ≤ j by omega),
      max_eq_left (show lo ≥ m-(j+1) by omega),max_eq_left (show lo ≥ m-j by omega)]

structure Params (κ : ℕ) (e : Env) (A B M : Size) (lo b m : ℕ) : Prop where
  start : A.eval κ e = lo
  len : M.eval κ e = m
  again : ∀ j, M.eval κ (bindVar e "tick" j) = m
  base : ∀ i, At κ (bindVar e "wireIndex" i) B b
  inner : ∀ j i, At κ (bindVar (bindVar e "tick" j) "wireIndex" i) B b

theorem plan_run (rev : Bool) (h : Context D p e R) (hr : 3 ≤ R)
    (hu : s "U" 0 = 1) (pa : Params κ e A B M lo b m) (hl : lo ≤ m) (hm : b+m+k ≤ R)
    (hx : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e (plan rev A B M k) s t ∧ Preserves s t (["R","L"] ++ edits) ∧
      Has (t "X") 0 (2^R) (moves R (done rev b k lo m) x) := by
  obtain ⟨u,ru,fu,cl⟩ := init_run h hu pa.start pa.len hl (by omega)
  let I (j : ℕ) (v : Bank D) := Preserves u v edits ∧
    Has (v "X") 0 (2^R) (moves R (portion rev b k lo m j) x)
  have start : I 0 u := by
    refine ⟨fun _ _ => rfl,?_⟩
    rw [fu _ (by decide)]
    cases rev <;> simpa [portion,slide,moves] using hx
  have fin : portion rev b k lo m m = done rev b k lo m := by
    cases rev <;> simp [portion,done]
  cases rev
  · have step : ∀ j < m, ∀ v, I j v →
        ∃ t, Runs D κ p (bindVar e "tick" j) (seek B M k) v t ∧ I (j+1) t := by
      rintro j hj v ⟨fv,hv⟩
      obtain ⟨t,rt,ft,xt⟩ := seek_run (h.bind "tick" j) hr (cl.same fv) hj (pa.inner j) hm
        (by simp [bindVar]) (pa.again j) hv
      refine ⟨t,rt,fv.again ft,?_⟩
      rw [prefix_fwd _ _ _ _ _ hj]
      split <;> rename_i hc
      · rw [moves_append]; rwa [ite_eq_left hc] at xt
      · rwa [ite_eq_right hc] at xt
    obtain ⟨t,rt,ft,xt⟩ := Runs.loop_inv (I := I) pa.len start step
    rw [fin] at xt
    exact ⟨t,.cons ru (.cons rt .nil),fu.chain ft,xt⟩
  · have step : ∀ j < m, ∀ v, I j v →
        ∃ t, Runs D κ p (bindVar e "wireIndex" j) (pair true B k) v t ∧ I (j+1) t := by
      rintro j hj v ⟨fv,hv⟩
      obtain ⟨t,rt,ft,xt⟩ := pair_run (j := 0) true (h.bind "wireIndex" j) hr (cl.same fv)
        hj (pa.base j) hm (by simp [bindVar]) (by simp) hv
      refine ⟨t,rt,fv.again ft,?_⟩
      rw [prefix_rev]
      simp only [fire,true_or,and_true] at xt
      split <;> rename_i hc
      · rw [moves_append]; rwa [ite_eq_left hc] at xt
      · rwa [ite_eq_right hc] at xt
    obtain ⟨t,rt,ft,xt⟩ := Runs.loop_inv (I := I) pa.len start step
    rw [fin] at xt
    exact ⟨t,.cons ru (.cons rt .nil),fu.chain ft,xt⟩

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Sweep.Router

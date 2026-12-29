import PE.ExpLUT.RunStripePass

/-!
# From two outer slots to a full interleaved product

The loop invariant only constrains the prefix already produced in PZ.
In particular, every scratch array may contain residue from the previous
column at entry. Only the supplied coefficient of U must be one.
-/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Grid

variable {D : Dims} {κ : ℕ} {p a : Plan} {e : Env} {s t : Bank D}
  {x y : Mem D} {src dst : String} {rows : Rows D}

theorem holds_copy (hp : Params D a e) (hh : Holds a s src rows)
    (hs : span a ≤ cap D a src) (hd : span a ≤ cap D a dst) :
    ∃ t, Runs D κ a e (.copy (ptr dst) (ptr src) "F") s t ∧
      Preserves s t [dst] ∧ Holds a t dst rows := by
  have f (b : String) (h : span a ≤ cap D a b) : FitsRef D κ a e (ptr b) (span a) :=
    ⟨(zero_add _).trans_le h,span_pos a⟩
  refine ⟨_,Runs.copy (s := s) (sz := "F") hp.f (f _ hd) (f _ hs),?_,?_⟩
  · intro b hb
    exact Function.update_of_ne (show b ≠ dst by simpa using hb) _ _
  · intro k hk i hi
    change writeRange s dst 0 (span a) (fun j => s src (0+j)) dst (i*a.T+k) = rows k i
    simp [writeRange,stripe_lt hi hk,hh k hk i hi,span]

theorem table_capacity (D : Dims) (a : Plan) : span a ≤ cap D a "table" := by
  change span a ≤ span a * a.T
  exact Nat.le_mul_of_pos_right _ a.T_pos

def prepNames (dst : String) := dst :: "input" :: transformNames false
def endNames := ["table","spread","target","sum","PZ"] ++ transformNames true

theorem prepare_run (hp : Params D a e) (hf : Fixed a s) (hn : e "n" = p.M)
    (hb : src = "PX" ∨ src = "PY") (hd : dst ∈ localNames)
    (hr : (e "slot"+1)*(2*e "n") ≤ 8*D.N)
    (hx : Has (s src) (e "slot" * p.P) p.P x) :
    ∃ t, Runs D κ a e (Slots.prepare src dst) s t ∧
      Preserves s t (prepNames dst) ∧ Holds a t dst (forward a (diff p x)) := by
  obtain ⟨v,rv,fv,hv⟩ := inputs_grid (κ := κ) src hp hf.zero hb hr
  have hor : Origin a v false (chunk a (diff p x)) := by
    refine ⟨diff p x,rfl,?_⟩
    intro i hi
    rw [hv i hi,← hp.n,hn]
    split_ifs with h
    · rw [show 2*p.M = p.P from rfl,hx i (by unfold Plan.P; omega),hx (p.M+i) (by unfold Plan.P; omega)]
      rfl
    · rfl
  obtain ⟨w,rw',fw,hw⟩ := run_transform (κ := κ) hp (fv.fixed hf (by decide)) hor
    (by simp [Filled])
  have tab : Holds a w "table" (forward a (diff p x)) := hw
  obtain ⟨t,rt,ft,ht⟩ := holds_copy (κ := κ) (dst := dst) hp tab (table_capacity _ _)
    (by rw [cap_local hd]; omega)
  refine ⟨t,.cons rv (.cons rw' (.cons rt .nil)),?_,ht⟩
  intro b h
  simp only [prepNames,List.mem_cons,not_or] at h
  rw [ft _ (by simp [h.1]),fw _ h.2.2,fv _ (by simp [h.2.1])]

theorem finish_run (hp : Params D a e) (hf : Fixed a s) (hn : e "n" = p.M)
    (hr : (e "slot"+1)*(2*e "n") ≤ 8*D.N)
    (hz : Holds a s "Z" (stripes D a (diff p x) (diff p y))) :
    ∃ t, Runs D κ a e Slots.finish s t ∧ Preserves s t endNames ∧
      Has (t "PZ") (e "slot"*p.P) p.P (slot D p a x y) ∧
      ∀ i < e "slot"*p.P, t "PZ" i = s "PZ" i := by
  obtain ⟨u,ru,fu,hu⟩ := holds_copy (κ := κ) (dst := "table") hp hz
    (by rw [cap_local (by decide)]; omega) (table_capacity _ _)
  obtain ⟨v,rv,fv,hv⟩ := zero_run (κ := κ) (b := "spread") hp
    (fu.fixed hf (by decide)).zero (by decide) (by decide)
  obtain ⟨w,rw',fw,hw⟩ := clear_run (κ := κ) (b := "target") hp
    ((fu.chain fv).fixed hf (by decide)).zero (by decide)
  have f := (fu.chain fv).chain fw
  have hor : Origin a w true (stripes D a (diff p x) (diff p y)) :=
    Origin.keep (s := u) (inv := true) hu (by
      change w "table" = u "table"
      exact (fv.chain fw) _ (by decide))
  obtain ⟨z,rz,fz,hz'⟩ := run_transform (κ := κ) hp (f.fixed hf (by decide)) hor (by
    refine ⟨by simp [hw],?_⟩
    intro i hi
    rw [fw _ (by decide),hv i hi]
    simp [sumRows])
  have pre := f.chain fz
  obtain ⟨t,rt,ft,ht,ht'⟩ := emit_grid (κ := κ) hp (pre.fixed hf (by decide)).zero hr
  refine ⟨t,.cons ru (.cons rv (.cons rw' (.cons rz rt))),(pre.chain ft).more (by decide),?_,?_⟩
  · intro i hi
    rw [hn,show 2*p.M = p.P from rfl] at ht
    rw [ht i hi,slot]
    simp only [Filled,ite_true] at hz'
    have hsp := hz'.2
    rw [sumRows_end] at hsp
    have ha : span a = 8*p.M := by rw [span_degree,← hp.n,hn]
    split_ifs with h
    · unfold route fold3
      rw [hsp i (by omega),hsp (p.M + i) (by omega),hsp (2*p.M + i) (by omega)]
    · rfl
  · rw [hn] at ht'
    intro i hi
    exact (ht' i hi).trans (congrFun (pre "PZ" (by decide)) i)

def pointSlot := Node.seq [Slots.prepare "PX" "X",Slots.prepare "PY" "Y",Grid.body,Slots.finish]

theorem run_one (hp : Params D a e) (hf : Fixed a s) (hn : e "n" = p.M)
    (hr : (e "slot"+1)*(2*e "n") ≤ 8*D.N) (hu : s "U" 0 = 1)
    (hx : Has (s "PX") (e "slot" * p.P) p.P x)
    (hy : Has (s "PY") (e "slot" * p.P) p.P y) :
    ∃ t, Runs D κ a e pointSlot s t ∧ Fixed a t ∧ t "U" 0 = 1 ∧
      t "PX" = s "PX" ∧ t "PY" = s "PY" ∧
      Has (t "PZ") (e "slot"*p.P) p.P (slot D p a x y) ∧
      ∀ i < e "slot"*p.P, t "PZ" i = s "PZ" i := by
  obtain ⟨u,ru,fu,hu'⟩ := prepare_run (κ := κ) (dst := "X") hp hf hn (.inl rfl)
    (by decide) hr hx
  obtain ⟨v,rv,fv,hv⟩ := prepare_run (κ := κ) (src := "PY") (dst := "Y") (x := y)
    hp (fu.fixed hf (by decide)) hn (.inr rfl) (by decide) hr
    (by rw [fu _ (by decide)]; exact hy)
  have hxu : Holds a v "X" (forward a (diff p x)) :=
    fun f h i hi => (congrFun (fv "X" (by decide)) _).trans (hu' f h i hi)
  have f := fu.chain fv
  obtain ⟨w,rw',fw,hw,hw'⟩ := run_grid (κ := κ) hp
    (by rw [f _ (by decide),hu]) hxu hv
  have hf' : Fixed a w := by
    have keep (b : String) (h : b ∈ ["period","mid","block","stride","outside","high","tail"]) :
        w b = s b := (f.chain fw) b ((show ∀ j ∈ ["period","mid","block","stride","outside","high","tail"],
          j ∉ (prepNames "X" ++ prepNames "Y") ++ ("Z" :: gridNames) by decide) b h)
    refine ⟨hw,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [keep _ (by decide),hf.period]
    · rw [keep _ (by decide),hf.mid]
    · rw [keep _ (by decide),hf.block]
    · rw [keep _ (by decide),hf.stride]
    · rw [keep _ (by decide)]; exact hf.outside
    · rw [keep _ (by decide)]; exact hf.high
    · rw [keep _ (by decide)]; exact hf.tail
  obtain ⟨t,rt,ft,ht,ht'⟩ := finish_run (κ := κ) (x := x) (y := y) hp hf' hn hr hw'
  have fall := (f.chain fw).chain ft
  refine ⟨t,.cons ru (.cons rv (.cons rw' (.cons rt .nil))),ft.fixed hf' (by decide),
    ?_,fall _ (by decide),fall _ (by decide),ht,?_⟩
  · rw [fall _ (by decide),hu]
  · intro i hi
    rw [ht' i hi,(f.chain fw) _ (by decide)]

theorem run_point (hp : Params D a e) (hn : e "n" = p.M)
    (hc : Slots.count.eval κ e = p.T) (harea : p.T*p.P = 8*D.N)
    (hu : s "U" 0 = 1) (hx : GridHas p (s "PX") 0 (forward p x))
    (hy : GridHas p (s "PY") 0 (forward p y)) :
    ∃ t, Runs D κ a e Slots.point s t ∧ GridHas p (t "PZ") 0 (nested D p a x y) := by
  obtain ⟨u,ru,hc'⟩ := run_config (κ := κ) hp hu
  let I := fun (k : ℕ) (v : Bank D) =>
    Fixed a v ∧ v "U" 0 = 1 ∧ v "PX" = s "PX" ∧ v "PY" = s "PY" ∧
      ∀ j < k, Has (v "PZ") (j*p.P) p.P (nested D p a x y j)
  have init : I 0 u := ⟨hc'.fixed,by rw [hc'.frame _ (by decide),hu],
    hc'.frame _ (by decide),hc'.frame _ (by decide),by simp⟩
  have all : ∃ t, Runs D κ a e (.loop "slot" Slots.count pointSlot) u t ∧ I p.T t := by
    refine Runs.loop_inv hc init ?_
    intro j hj v hv
    obtain ⟨hf,hu',hvx,hvy,hold⟩ := hv
    let e' := bindVar e "slot" j
    have hj' : e' "slot" = j := by simp [e',bindVar]
    have hn' : e' "n" = p.M := by simp [e',bindVar,hn]
    have hab : (e' "slot"+1)*(2*e' "n") ≤ 8*D.N := by
      rw [hj',hn',← harea]; exact Nat.mul_le_mul_right p.P hj
    dsimp only [e'] at hj'
    obtain ⟨w,rw',hw,hw',hwx,hwy,hnew,hkeep⟩ :=
      run_one (κ := κ) (x := forward p x j) (y := forward p y j)
        (hp.bind "slot" j (by decide)) hf hn' hab hu'
        (by rw [hj',hvx]; simpa using hx j hj)
        (by rw [hj',hvy]; simpa using hy j hj)
    rw [hj'] at hnew hkeep
    refine ⟨w,rw',hw,hw',hwx.trans hvx,hwy.trans hvy,?_⟩
    intro f h
    rcases Nat.lt_succ_iff.mp h |>.eq_or_lt with hfj|hfj
    · subst f; exact hnew
    intro i hi
    have hlt := Nat.mul_le_mul_right p.P (show f+1 ≤ j from hfj)
    rw [Nat.succ_mul] at hlt
    rw [hkeep _ (by omega)]
    exact hold f hfj i hi
  obtain ⟨t,rt,_,_,_,_,ht⟩ := all
  exact ⟨t,.cons ru (.cons rt .nil),fun j hj => by rw [zero_add]; exact ht j hj⟩

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes

import SigabaNeoStd.Circuit.Polynomial.Bounds
import PE.ExpLUT.ReductionCostCheck
import SigabaNeoStd.Circuit.OracleXf.Cost

/-!
# Instantiating the checked size expressions

A site includes the host, its index and its environment. Only the shapes of buffers outside
the adversary's namespace need bounds. The environment is arbitrary before the own loops run.
-/

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Cost

open SigabaNeo.Circuit.Polynomial

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Circuit.OracleXf.Cost
open SigabaNeo.Program

def Shapes (H : Implementation) (Y : ℕ) : Prop :=
  ∀ b, Fresh ap b → ∀ k env, ((raw H).lengthOf b).eval k env ≤ Y ∧
    ((raw H).widthOf b).eval k env ≤ Y

structure Site where
  C : Consts
  H : Implementation
  k : ℕ
  q : String
  env : String → ℕ
  i : String
  X : ℕ
  Y : ℕ
  xpos : 1 ≤ X
  xy : X ≤ Y
  hq : q.length ≤ Y
  globals : SigabaNeo.Circuit.Polynomial.Good global X Y C.oenv
  shapes : Shapes H Y

namespace Site

def axes : Axes Site := ⟨X, Y, fun _ ↦ True⟩

variable (w : Site)

def E : String → ℕ := substEnv w.k (osub w.C) (penv w.q w.env)

def valid (cls : Classes) : Axes Site := ⟨X, Y, fun v ↦ SigabaNeo.Circuit.Polynomial.Good cls v.X v.Y v.E⟩

def sz (e : Size) : Size := (e.subst (osub w.C)).pfx w.q

def rf (r : Ref) : Ref := ((r.subst (osub w.C)).rename (rp ++ ·)).pfx w.q

def code (n : Node) : Node := (n.map (osub w.C) (rp ++ ·)).pfx w.q

def move (r : Ref) : ℕ := termE w.H w.i w.k w.env r

def wk (n : Node) : ℕ := exactWork w.H w.k n w.env

theorem value (e : Size) : (w.sz e).eval w.k w.env = e.eval w.k w.E := by
  rw [sz, Size.eval_pfx, eval_subst]; rfl

theorem global_valid : (valid global).ok w := by
  intro x
  by_cases hx : x ∈ Body.ownSizeNames
  · have hv : w.E x = w.C.oenv x := by
      simp only [E, substEnv, osub, show x ∈ ownRaw.sizes.map Prod.fst from hx, ite_true, Size.eval]
    rw [hv]
    exact w.globals x
  · simp [global, hx]

theorem global_le {x : String} (h : x ∈ Body.ownSizeNames) : w.C.oenv x ≤ w.Y := by
  have hm := w.globals x
  have ht : w.C.oenv x < 2 ^ w.C.oenv x := Nat.lt_two_pow_self
  have := w.xy
  simp only [global, h, ite_true] at hm
  split_ifs at hm <;> simp at hm <;> omega

theorem size_len : ∀ e : Size, Est axes 1 fun v ↦ sizeLen (v.sz e)
  | .const n => Est.const (1 + Nat.size n)
  | .kappa => Est.const 1
  | .var x => by
    refine ((Est.y (a := axes)).add (.const (1 + x.length))).le fun v _ ↦ ?_
    by_cases hx : x ∈ Body.ownSizeNames
    · have h := v.global_le hx
      have : Nat.size (v.C.oenv x) ≤ v.C.oenv x := Nat.size_le.mpr Nat.lt_two_pow_self
      simp only [sz, Size.subst, osub, show x ∈ ownRaw.sizes.map Prod.fst from hx, ite_true,
        Option.getD_some, Size.pfx, sizeLen, axes]
      omega
    · simp only [sz, Size.subst, osub, show x ∉ ownRaw.sizes.map Prod.fst from hx, ite_false,
        Option.getD_none, Size.pfx, sizeLen, String.length_append, axes]
      have := v.hq
      omega
  | .add s t | .mul s t => by
    exact ((Est.const 1).add (size_len s)).add (size_len t)
  | .clog2 s | .pow2 s => by exact (Est.const 1).add (size_len s)
  | .nthRoot q s => by exact (Est.const (1 + Nat.size q)).add (size_len s)

theorem var_len (x : String) : Est axes 1 fun v ↦ (v.q ++ x).length := by
  refine ((Est.y (a := axes)).add (.const x.length)).le fun v _ ↦ ?_
  rw [String.length_append]
  exact Nat.add_le_add_right v.hq _

theorem atMost_eval {cls : Classes} {j : ℕ} {e : Size} (h : atMost cls j e = true) :
    Est (valid cls) j fun v ↦ e.eval v.k v.E := by
  unfold atMost at h
  split at h
  · contradiction
  · rename_i k hk
    have hu : Est (valid cls) k (fun v ↦ e.eval 0 v.E) :=
      Est.of_Bd (dg_sound cls 0 e k hk) E (fun v _ ↦ v.xpos) (fun _ h ↦ h)
    refine (hu.mono (of_decide_eq_true h)).le fun v _ ↦ ?_
    exact (dg_congr cls v.k 0 v.E v.E (fun _ _ ↦ rfl) e k hk).le

theorem width_le (r : Ref) :
    ((raw w.H).widthOf (w.rf r).buf).eval w.k w.env ≤ w.Y :=
  (w.shapes _ (Body.fresh_r' r.buf) w.k w.env).2

theorem length_le (r : Ref) :
    ((raw w.H).lengthOf (w.rf r).buf).eval w.k w.env ≤ w.Y :=
  (w.shapes _ (Body.fresh_r' r.buf) w.k w.env).1

theorem index_eq (r : Ref) (hr : refOK r = true) :
    (w.rf r).idx =
      ⟨w.sz r.idx.base, r.idx.terms.map (fun t ↦ (w.q ++ t.1, w.sz t.2))⟩ := by
  have hm : ∀ t ∈ r.idx.terms, (osub w.C t.1).isSome = false := by
    intro t ht
    have hn := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hr t ht)).1
    have hnm : t.1 ∉ Body.ownSizeNames := by simpa using hn
    simp [osub, show t.1 ∉ ownRaw.sizes.map Prod.fst from hnm]
  have hp : r.idx.terms.partition (fun t ↦ (osub w.C t.1).isSome) = ([], r.idx.terms) := by
    rw [List.partition_eq_filter_filter]
    congr 1
    · exact List.filter_eq_nil_iff.mpr fun t ht ↦ by simp [hm t ht]
    · exact List.filter_eq_self.mpr (fun t ht ↦ by simp [hm t ht])
  simp only [rf, Ref.pfx, Ref.rename, Ref.subst, Index.pfx, Index.subst, hp, List.foldl_nil,
    List.map_map, Function.comp_def]
  rfl

theorem ref_len (r : Ref) (hr : refOK r = true) :
    Est axes 1 fun v ↦ refLen (v.rf r) := by
  have ht := Est.sum (a := axes) (k := 1) r.idx.terms
    (fun t (v : Site) ↦ 1 + (v.q ++ t.1).length + sizeLen (v.sz t.2))
    (fun t _ ↦ ((Est.const 1).add (var_len t.1)).add (size_len t.2))
  refine ((Est.const (1 + (rp ++ r.buf).length)).add ((size_len r.idx.base).add ht)).le
    (fun v _ ↦ ?_)
  rw [refLen, indexLen, v.index_eq r hr, List.map_map]
  exact le_rfl

theorem coef_le (r : Ref) (hr : refOK r = true) :
    ((w.rf r).idx.coef w.i).eval w.k w.env ≤
      (r.idx.terms.map fun t ↦ t.2.eval w.k w.E).sum := by
  rw [w.index_eq r hr, Index.coef, eval_sum]
  simp only
  induction r.idx.terms with
  | nil => exact le_rfl
  | cons t l ih =>
    by_cases he : w.q ++ t.1 = w.i
    · simp only [List.map_cons, List.filterMap_cons, List.sum_cons, he, ite_true, value]
      exact Nat.add_le_add le_rfl ih
    · simp only [List.map_cons, List.filterMap_cons, List.sum_cons, he, ite_false]
      exact ih.trans (Nat.le_add_left _ _)

theorem move_est (r : Ref) (hr : refOK r = true) :
    Est axes 2 fun v ↦ v.move (v.rf r) := by
  have ht : Est axes 0 fun v ↦ (r.idx.terms.map fun t ↦ t.2.eval v.k v.E).sum := by
    refine Est.sum r.idx.terms (fun t (v : Site) ↦ t.2.eval v.k v.E) fun t h ↦ ?_
    have hh := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hr t h)).2
    exact (atMost_eval hh).weaken rfl rfl (fun v _ ↦ v.global_valid)
  have h1 := ((Est.const (a := axes) (k := 0) 2).mul (ht.mul Est.y)).mono (l := 2) (by decide)
  have h2 := (Est.y (a := axes)).mul Est.y
  refine (h1.add h2).le fun v _ ↦ ?_
  unfold move termE
  split
  · rw [eval_times, eval_times]
    exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (v.coef_le r hr) (v.width_le r))).trans
      (Nat.le_add_right _ _)
  · rw [eval_times]
    exact (Nat.mul_le_mul (v.length_le r) (v.width_le r)).trans (Nat.le_add_left _ _)

/-! ### The machine and the ports of a call -/

def params (ps : List Size) : List ℕ := ps.map (fun s ↦ s.eval w.k w.E)

theorem params_eq (ps : List Size) :
    (ps.map w.sz).map (·.eval w.k w.env) = w.params ps := by
  simp only [params, List.map_map, Function.comp_def, value]

theorem expr_est {cls : Classes} {op : Op} {ps : List Size} {e : Size}
    (hl : ps.length = op.component.params.length) (he : exprOK cls op ps e = true) :
    Est (valid cls) 8 (fun v ↦ e.eval 0 (op.component.env (v.params ps))) := by
  obtain ⟨hc, h⟩ := Bool.and_eq_true_iff.mp he
  refine (atMost_eval h).le fun v _ ↦ ?_
  rw [eval_substOf v.k 0 op.component ps v.E hl e hc]
  exact le_rfl

theorem glue_eq {op : Op} {ps : List Size} (hl : ps.length = op.component.params.length)
    (h : ∀ p ∈ op.component.inputs ++ op.component.outputs, closedIn op.component.params (portBits p) = true) :
    ((raw w.H).callGlue op (ps.map w.sz)).eval w.k w.env =
    ((op.component.inputs ++ op.component.outputs).map fun p ↦
      (portBits p).eval 0 (op.component.env (w.params ps))).sum := by
  simp only [Implementation.callGlue, eval_sum, List.map_map, Function.comp_def,
    Program.raw_resolve, eval_times]
  congr 1
  refine List.map_congr_left fun p hp ↦ ?_
  have hm : (ps.map w.sz).length = op.component.params.length := by simp [hl]
  have he := eval_substOf w.k 0 op.component _ w.env hm (portBits p) (h p hp)
  rw [w.params_eq ps] at he
  exact he

theorem call_est {cls : Classes} {op : Op} {ps : List Size} (h : callOK cls op ps = true)
    (ins outs : Site → List Ref) :
    Est (valid cls) 8 (fun v ↦ v.wk (.call op (ps.map v.sz) (ins v) (outs v))) := by
  simp only [callOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨hl, hc⟩, hg⟩ := h
  have hports := Est.sum (a := valid cls) (k := 8) (op.component.inputs ++ op.component.outputs)
    (fun p (v : Site) ↦ (portBits p).eval 0 (op.component.env (v.params ps)))
    (fun p hp ↦ expr_est hl (hg p hp))
  obtain ⟨c, _, hs⟩ := op.impl.tight
  have ht := (Est.const (a := valid cls) (k := 0) c).mul ((expr_est hl hc).add (.const 1))
  refine ((ht.add hports).add (.const 1)).le fun v _ ↦ ?_
  simp only [wk, exactWork, leafGlue, params_eq, v.glue_eq hl (fun p hp ↦
    (Bool.and_eq_true_iff.mp (hg p hp)).1)]
  exact Nat.add_le_add (Nat.add_le_add
    (hs (v.params ps) (by simp [params, hl])).1 le_rfl) le_rfl

end Site
end AdvancedCryptography.ExpLUT.Red.Cost

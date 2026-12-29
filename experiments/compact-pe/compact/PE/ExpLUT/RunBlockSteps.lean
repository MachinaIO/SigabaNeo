import PE.ExpLUT.RunBlockPlan

/-!
# Execution rules for the scalar scratch array

The observable circuit operations in a transform use individual coefficients of
the existing x1 scratch buffer. The local rules record the concrete indices
and their bounds. The semantics in this file is lowered to the ordinary circuit
execution relation, with arbitrary contents of every other buffer.
-/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Finset Schoolbook

abbrev Mem (D : Dims) := Vec (ZMod D.q)
abbrev Env := String → ℕ

inductive Action where
  | add | sub | mul | half
  deriving DecidableEq

structure Units where
  mul : Op
  half : Op

def op (u : Units) : Action → Op
  | .add => ⟨WordAdd, WordAdd.tm⟩
  | .sub => ⟨WordSub, WordSub.tm⟩
  | .mul => u.mul
  | .half => u.half

def instr (u : Units) (a : Action) (i j r : Index) : Node :=
  .call (op u a) ["K"] [⟨"x1",i⟩,⟨"x1",j⟩] [⟨"x1",r⟩]

def calcAt (D : Dims) : Action → ZMod D.q → ZMod D.q → ZMod D.q
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .half, x, _ => (2 : ZMod D.q) ^ (D.K - 1) * x

def bodyNode : List Node → Node
  | [n] => n
  | ns => .seq ns

def repeatNode (i : String) (sz : Size) (ns : List Node) : Node := .loop i sz (bodyNode ns)

def limit (D : Dims) := 2 * D.K * D.N

inductive Steps (D : Dims) (κ : ℕ) (u : Units) :
    Env → List Node → Mem D → Mem D → Prop
  | nil {e f} : Steps D κ u e [] f f
  | cell {e : Env} {a : Action} {i j r : Index} {x y z : ℕ} {f : Mem D}
      (hk : e "K" = D.K)
      (hi : i.eval κ e = x) (hx : x < limit D)
      (hj : j.eval κ e = y) (hy : y < limit D)
      (hr : r.eval κ e = z) (hz : z < limit D)
      (hshort : a = .mul → zabs (f x) ≤ D.K) :
      Steps D κ u e [instr u a i j r] f (Function.update f z (calcAt D a (f x) (f y)))
  | append {e ns ts f g h} (ha : Steps D κ u e ns f g) (hb : Steps D κ u e ts g h) :
      Steps D κ u e (ns ++ ts) f h
  | loop {e i sz ns n} {v : ℕ → Mem D}
      (hn : Size.eval κ e sz = n)
      (step : ∀ j < n, Steps D κ u (bindVar e i j) ns (v j) (v (j+1))) :
      Steps D κ u e [repeatNode i sz ns] (v 0) (v n)

variable {D : Dims} {κ : ℕ} {u : Units} {e : Env} {i : String} {sz : Size}
  {ns ts : List Node} {f g h : Mem D} {n : ℕ}

theorem Steps.cons {a : Node} (ha : Steps D κ u e [a] f g) (hb : Steps D κ u e ts g h) :
    Steps D κ u e (a :: ts) f h := ha.append hb

theorem Steps.loop_inv {I : ℕ → Mem D → Prop}
    (hn : sz.eval κ e = n) (init : I 0 f)
    (step : ∀ j < n, ∀ v, I j v → ∃ w, Steps D κ u (bindVar e i j) ns v w ∧ I (j+1) w) :
    ∃ g, Steps D κ u e [repeatNode i sz ns] f g ∧ I n g := by
  suffices aux : ∀ k ≤ n, ∃ v : ℕ → Mem D, v 0 = f ∧ I k (v k) ∧
      ∀ j < k, Steps D κ u (bindVar e i j) ns (v j) (v (j + 1)) by
    obtain ⟨v, h0, hi, hv⟩ := aux n le_rfl
    exact ⟨v n, h0 ▸ Steps.loop hn hv, hi⟩
  intro k hk
  induction k with
  | zero => exact ⟨fun _ => f, rfl, init, by simp⟩
  | succ k ih =>
    obtain ⟨v, h0, hi, hv⟩ := ih (by omega)
    obtain ⟨w, hw, hw'⟩ := step k hk _ hi
    refine ⟨Function.update v (k+1) w, by simp [h0], by simpa using hw', ?_⟩
    intro j hj
    rw [Function.update_of_ne (by omega : j ≠ k + 1)]
    by_cases heq : j = k
    · subst j; simpa using hw
    · rw [Function.update_of_ne (by omega : j+1 ≠ k+1)]
      exact hv j (by omega)

/-- A segment of a coefficient array. -/
def Has {R : Type*} (v : Vec R) (base len : ℕ) (x : Vec R) : Prop :=
  ∀ i < len, v (base + i) = x i

/-- All writes stay in a half-open interval. -/
def Inside {R : Type*} (v w : Vec R) (base len : ℕ) : Prop :=
  ∀ i, i < base ∨ base + len ≤ i → w i = v i

theorem Inside.refl {R : Type*} (v : Vec R) (a n : ℕ) : Inside v v a n := fun _ _ => rfl

theorem Inside.trans {R : Type*} {v w z : Vec R} {a n : ℕ} (h : Inside v w a n)
    (k : Inside w z a n) : Inside v z a n := fun i hi => (k i hi).trans (h i hi)

theorem Inside.weaken {R : Type*} {v w : Vec R} {a n b m : ℕ} (h : Inside v w a n)
    (hl : b ≤ a) (hr : a+n ≤ b+m) : Inside v w b m := fun i hi => h i (by omega)

theorem Has.keep {R : Type*} {v w : Vec R} {a n b m : ℕ} {x : Vec R} (h : Has v a n x)
    (hw : Inside v w b m) (hd : a+n ≤ b ∨ b+m ≤ a) : Has w a n x :=
  fun i hi => (hw _ (by omega)).trans (h i hi)

structure Ready (p : Plan) (D : Dims) (e : Env) : Prop where
  size : D.N = p.B * p.m
  reserve : 64 * D.N ≤ limit D
  short : 16 * p.T ≤ D.K
  k : e "K" = D.K
  n : e "N" = D.N
  b : e "fb" = p.B
  m : e "fm" = p.m
  aux : e "fa" = p.M
  period : e "fp" = p.P
  count : e "ft" = p.T
  shift : e "fs" = p.step
  power : e "flg" = p.l + 1

variable {p : Plan}
theorem Ready.area (r : Ready p D e) : p.T * p.P = 8 * D.N := by
  rw [r.size, Plan.P, Plan.M, Plan.T]
  ring
theorem Ready.width (r : Ready p D e) : p.P ≤ 4 * D.N := by
  have h := Nat.mul_le_mul_right p.m (show 1 ≤ p.B from p.B_pos)
  rw [one_mul] at h
  rw [r.size, Plan.P, Plan.M]
  omega
theorem Ready.of_bind (r : Ready p D e) (v : String) (i : ℕ)
    (hv : v ∉ ["K","N","fb","fm","fa","fp","ft","fs","flg"]) :
    Ready p D (bindVar e v i) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
  obtain ⟨a,b,c,d,f,g,h,j,k⟩ := hv
  refine ⟨r.size, r.reserve, r.short, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [bindVar, Ne.symm a, Ne.symm b, Ne.symm c, Ne.symm d,
    Ne.symm f, Ne.symm g, Ne.symm h, Ne.symm j, Ne.symm k, ite_false,
    r.k, r.n, r.b, r.m, r.aux, r.period, r.count, r.shift, r.power]

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks

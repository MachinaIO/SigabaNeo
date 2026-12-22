import PE.ExpLUT.Practical.CircuitUniformKeyComplex

/-! Rounded complex LDL with a shared column and trailing matrix per pivot.
The width tracks the actual trailing numerators independently of circuit size. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.KeyNet
open ExpLUTSaved.Uniform.EncNet ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m q k r u v : ℕ} {α β : Type}
open FixedPoint
open scoped ComplexConjugate
variable {a b : S → ℝ} {x y : S → ℂ}

open ExpLUTSaved.KeyNet (raw raw_decode height peak)

@[macro_inline] def RealW.narrow (a1 : RealW k G a) (h : ∀ t, (raw (a t)).natAbs.size ≤ n) : RealW n G a := by
  obtain ⟨z,w,e⟩ := a1
  refine ⟨z,⟨w.pos,w.neg,fun t => Nat.size_le.mp ?_⟩,e⟩
  simpa only [←e,raw_decode] using h t

@[macro_inline] def C.narrow (a : C k G x) (h : ∀ t, height (x t) ≤ n) : C n G x :=
  ⟨a.1.narrow (fun t => (max_le_iff.mp (h t)).1),
   a.2.narrow (fun t => (max_le_iff.mp (h t)).2)⟩

def Matrix (m k : ℕ) (G : Ctx S) (A : S → LDL.Mat m) :=
  Vec m (Vec m (C k)) G A

def Factors (m k : ℕ) (G : Ctx S) (F : S → LDL.Factors m) :=
  Vec m (RealW k) G (fun t => (F t).D) ×'
  Vec m (Vec m (C (divWidth k))) G (fun t => (F t).L)

@[macro_inline] def factorStable : Stable (S := S) (Factors m k) :=
  fun _ _ e _ a => ⟨sv _ sr e a.1,sv _ (sv _ sc) e a.2⟩

def cOne (hk : 65 ≤ k) : C k G (fun _ => 1) := by
  refine ⟨⟨_,iconst (2^64) ?_,?_⟩,rwZero⟩
  · exact lt_of_lt_of_le (by decide : ((2:ℤ)^64).natAbs < 2^65)
      (Nat.pow_le_pow_right (by decide) hk)
  · intro t; norm_num [decode]

section
variable {A : S → LDL.Mat (n+1)}
@[macro_inline] def columnNet (hk : 1 ≤ k) (w : Matrix (n+1) k G A) (i : Fin (n+1)) :
    CP G (divideC k) (divWidth k) (fun t => LDL.column 64 (A t) i) := by
  cases i using Fin.cases
  · simp only [LDL.column,Fin.cons_zero]
    exact (cv (cOne (by unfold divWidth; omega))).pad (Nat.zero_le _)
  · simp only [LDL.column,Fin.cons_succ]
    exact cDivide (w _ _) (w 0 0).1

def scaledWidth (k : ℕ) := divWidth k+k
def updateWidth (k : ℕ) := scaledWidth k + divWidth k + 1
def updateCost (k : ℕ) := (0+0+scaleC (divWidth k) k)+0+timesC (scaledWidth k) (divWidth k)
def entryCost (k : ℕ) := 0+updateCost k+addC k (updateWidth k)
def entryWidth (k : ℕ) := max k (updateWidth k)+1

@[macro_inline] def trailNet (w : Matrix (n+1) k G A)
    (l : Vec (n+1) (C (divWidth k)) G (fun t => LDL.column 64 (A t))) (i j : Fin n) :
    CP G (entryCost k) (entryWidth k) (fun t => LDL.trailing 64 (A t) i j) := by
  have plan (r s : Fin n) : CP G (entryCost k) (entryWidth k) (fun t => A t r.succ s.succ -
    LDL.update 64 (LDL.pivot (A t)) (LDL.column 64 (A t) r.succ)
      (LDL.column 64 (A t) s.succ)) :=
    cSub (cv (w r.succ s.succ))
      (cTimes (cScale (cv (l r.succ)) (rv (w 0 0).1)) (adjC (cv (l s.succ))))
  by_cases h : i = j
  · simp only [LDL.trailing,LDL.mirror,ite_eq_left h]
    exact diagC (plan i j)
  by_cases g : j < i
  · simp only [LDL.trailing,LDL.mirror,ite_eq_right h,ite_eq_left g]
    exact plan i j
  simp only [LDL.trailing,LDL.mirror,ite_eq_right h,ite_eq_right g]
  exact adjC (plan j i)

end

def pivotCost (k n : ℕ) := n*divideC k+n*(n*entryCost k)
def factorCost (k n : ℕ) := n*pivotCost k n

def factorCore {E : Erased (S → LDL.Mat n)} (hk : 1 ≤ k)
    (w : Matrix n m G E.out) (h : ∀ t, peak (E.out t) ≤ k) :
    Σ H, Plan G H (factorCost k n) ×' Factors n k H (fun t => LDL.factor 64 (E.out t)) := by
  induction n generalizing G m with
  | zero =>
    exact ⟨_,Plan.nil.weaken (Nat.zero_le _),fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n ih =>
    have mx (t : S) := max_le_iff.mp (show
        max (Finset.univ.sup fun i => Finset.univ.sup fun j => height (E.out t i j))
          (peak (LDL.trailing 64 (E.out t))) ≤ k by rw [← peak]; exact h _)
    have a : Matrix (n+1) k G E.out := fun i j => (w i j).narrow fun t => by
      have := Finset.sup_le_iff.mp (mx t).1 i (Finset.mem_univ i)
      exact Finset.sup_le_iff.mp this j (Finset.mem_univ j)
    obtain ⟨D,p,l⟩ := Calc.vec sc (f := fun t => LDL.column 64 (E.out t)) (columnNet hk a) _ (Sub.refl _)
    have b : Matrix (n+1) k D E.out := sv _ (sv _ sc) p.sub a
    obtain ⟨D2,r,z⟩ := Calc.vec (sv _ sc) (f := fun t => LDL.trailing 64 (E.out t))
      (fun i => Calc.vec sc (fun j => trailNet b l i j)) _ (Sub.refl _)
    have recStep := @ih D2 (entryWidth k) (Erased.mk (fun t => LDL.trailing 64 (E.out t)))
    rw [Erased.out_mk] at recStep
    obtain ⟨_,s,f⟩ := recStep z (fun t => (mx t).2)
    have cost : ((n+1)*divideC k + n*(n*entryCost k)) + factorCost k n ≤ factorCost k (n+1) := by
      unfold factorCost
      rw [Nat.succ_mul (n := n) (m := pivotCost k (n+1)),Nat.add_comm _ (pivotCost k (n+1))]
      unfold pivotCost
      gcongr <;> omega
    refine ⟨_,((p.seq r).seq s).weaken cost,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        simp only [LDL.factor,LDL.prepend,Fin.cons_zero]
        exact sr (r.seq s).sub (b 0 0).1
      | succ i =>
        simp only [LDL.factor,LDL.prepend,Fin.cons_succ]; exact f.1 i
    · intro i j
      cases i using Fin.cases with
      | zero =>
        simp only [LDL.factor,LDL.prepend,Fin.cons_zero]
        exact sc (r.seq s).sub (l j)
      | succ i =>
        cases j using Fin.cases with
        | zero =>
          simp only [LDL.factor,LDL.prepend,Fin.cons_succ,Fin.cons_zero]; exact cZero
        | succ j =>
          simp only [LDL.factor,LDL.prepend,Fin.cons_succ]; exact f.2 i j

@[macro_inline] def factorNet {A : S → LDL.Mat n} (hk : 1 ≤ k)
    (w : Matrix n m G A) (h : ∀ t, peak (A t) ≤ k) :
    Σ H, Plan G H (factorCost k n) ×' Factors n k H (fun t => LDL.factor 64 (A t)) := by
  have step := factorCore (E := Erased.mk A) (G := G) (m := m) hk
  rw [Erased.out_mk] at step
  exact step w h

def rootCost (k : ℕ) := 0+sqrtI k 64+scaleC (divWidth k) (64+k)
@[macro_inline] def scaledNet {F : S → LDL.Factors m} (w : Factors m k G F) (i j : Fin m) :
    CP G (rootCost k) (divWidth k+(64+k))
      (fun t => LDL.scaled 64 ((F t).D i) ((F t).L i j)) :=
  cScale (cv (w.2 i j)) (rRoot (w.1 i))

end
end ExpLUTSaved.Uniform.KeyNet

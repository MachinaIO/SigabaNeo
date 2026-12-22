import PE.ExpLUT.Practical.CircuitFast.Rational

open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.KeyNet.Fast
open EncNet Net RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
open FinitePE PreimageSampling SpectralSampler FixedPoint
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
variable {d : ℕ}
namespace Guard
open Source Source.ExactCap
variable {p : Params}

def PairNet (x : Trap p → Pair) := RatNet (fun t => (x t).1) ∧ RatNet (fun t => (x t).2)

variable {x y : Trap p → Pair}
theorem PairNet.const (z : Pair) : PairNet (p:=p) (fun _ => z) :=
  ⟨RatNet.const _,RatNet.const _⟩

theorem PairNet.add (a : PairNet x) (b : PairNet y) : PairNet (fun t => x t + y t) :=
  ⟨a.1.add b.1,a.2.add b.2⟩

theorem PairNet.sub (a : PairNet x) (b : PairNet y) : PairNet (fun t => x t - y t) :=
  ⟨a.1.sub b.1,a.2.sub b.2⟩

theorem PairNet.sum {ι : Type} (s : Finset ι) {f : Trap p → ι → Pair}
    (h : ∀ i, PairNet (fun t => f t i)) : PairNet (fun t => ∑ i ∈ s, f t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (PairNet.const (p:=p) 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem PairNet.conj (a : PairNet x) : PairNet (fun t => qc (x t)) :=
  ⟨a.1,a.2.neg⟩

theorem PairNet.mul (a : PairNet x) (b : PairNet y) : PairNet (fun t => qm (x t) (y t)) :=
  ⟨(a.1.mul b.1).sub (a.2.mul b.2),(a.1.mul b.2).add (a.2.mul b.1)⟩

theorem PairNet.div {d : Trap p → ℚ} (a : PairNet x) (b : RatNet d) :
    PairNet (fun t => ExactCap.div (x t) (d t)) := ⟨a.1.div b,a.2.div b⟩

theorem PairNet.zero (a : PairNet x) : BitNet (fun t => decide (x t = 0)) := by
  convert a.1.zero.combine a.2.zero (· && ·) using 1

theorem BitNet.branch {a b c : Trap p → Bool} (h : BitNet a) (u : BitNet b) (v : BitNet c) :
    BitNet (fun t => if a t then b t else c t) := by
  convert (h.combine u (· && ·)).combine (h.combine v (fun x y => !x && y)) (· || ·) using 1
  funext t
  cases a t <;> simp

theorem schurNet {n : ℕ} {A : Trap p → Square n}
    (h : ∀ i j, PairNet (fun t => A t i j)) : BitNet (fun t => check n (A t)) := by
  induction n with
  | zero => exact BitNet.const true
  | succ n ih =>
    have d := (h 0 0).1
    have off := BitNet.all (c:=fun t (i : Fin n) => decide (A t 0 i.succ = 0))
      fun i => (h 0 i.succ).zero
    simp only [decide_eq_true_eq] at off
    have l := ih (A:=fun t => rest (A t)) (fun i j => h i.succ j.succ)
    have r := ih (A:=fun t => step (A t) (A t 0 0).1) fun i j =>
      (h i.succ j.succ).sub (((h i.succ 0).mul (h 0 j.succ)).div d)
    have z := d.lt.branch (BitNet.const false) (d.zero.branch (off.combine l (· && ·)) r)
    simpa only [check,fetch_store,decide_eq_true_eq] using z

end Guard

end
end ExpLUTSaved.KeyNet.Fast

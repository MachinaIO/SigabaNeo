import ExpLUT.InitRingDecompress

namespace ExpLUT.InitPTX.Ring
open Lachesis Lachesis.Front Verify
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000


open Replay LachesisReplayLink
namespace Fixtures
namespace Exact
open Direct

/-- Evaluation of the KeyGen grammar. Each projected anchor uses the
canonical product in ZMod (p*q), reduced once through the finite down
operation. No butterfly or tower elimination order is used here. -/
def eval (b : Bool) (w : Words) : Expr → Poly Nat
  | .zero => layer 0 fun _ _ => 0
  | .load k u => layer 0 fun t j => w k (u+Layout.index t j)%B
  | .repack x => eval b w x
  | .add x y => layer 0 fun t j => (eval b w x t j + eval b w y t j)%fixture.q t
  | .sub x y => layer 0 fun t j => (eval b w x t j + fixture.q t - eval b w y t j)%fixture.q t
  | .mul x y => layer 0 fun t => multiplyAt (fixture.q t) (eval b w x t) (eval b w y t)
  | .aut k x => layer 0 fun t => automorphismAt (fixture.q t) k (eval b w x t)
  | .project d x => layer 0 fun t j => (dc b (eval b w x) j d).val % fixture.q t
  | .digit .. | .move .. | .pad .. => layer 0 fun _ _ => 0

variable {b : Bool} {w : Words}

def Computes (b : Bool) (w : Words) (x : Expr) :=
  let l := (setupMode b).L
  ∀ t < l, ∀ j < 16, Direct.coeff (basis b) w l l x t j = eval b w x t j

variable {x y : Expr}

theorem Computes.load (k : Bank) (v : Nat) : Computes b w (.load k v) := by
  unfold Computes
  simp only [coeff,eval];intros;trivial

theorem Computes.sum (h : Computes b w x) (k : Computes b w y) :
    Computes b w (.add x y) := by
  intro t ht j hj
  simp only [coeff,eval,layer,memo_eq,h t ht j hj,k t ht j hj];rfl

theorem Computes.diff (h : Computes b w x) (k : Computes b w y) :
    Computes b w (.sub x y) := by
  intro t ht j hj
  simp only [coeff,eval,layer,memo_eq,h t ht j hj,k t ht j hj];rfl

theorem Computes.mul (h : Computes b w x) (k : Computes b w y) :
    Computes b w (.mul x y) := by
  intro t ht j hj
  simp only [coeff,eval,layer,memo_eq]
  exact mul_congr (h t ht) (k t ht) j

theorem Computes.auto (h : Computes b w x) (i : Nat) : Computes b w (.aut i x) := by
  intro t ht j hj
  simp only [coeff,eval,layer,memo_eq]
  exact aut_congr (h t ht) j

private theorem layerAt (n t j : Nat) (f : Nat → Nat → Nat) :
    layer n f t j = f t j := by simp only [layer,memo_eq]

theorem Computes.proj (enc : Encoded (setupMode b).L w fixture) {d : Nat}
    (hd : d < 3*(setupMode b).L) :
    Computes b w (.project d (Formula.pk (setupMode b).L 0)) := by
  intro t ht j hj
  rw [coeff,eval,Formula.pk,coeff,eval,layerAt]
  exact dc_mod enc (layer 0 fun v i => w .pk (0*Layout.poly (setupMode b).L+Layout.index v i)%B)
    j hd ht

theorem fold {v : Expr} {f : Expr → Nat → Expr} {n : Nat} (start : Computes b w v)
    (step : ∀ i < n, ∀ z, Computes b w z → Computes b w (f z i)) :
    Computes b w ((List.range n).foldl f v) := by
  induction n with
  | zero => exact start
  | succ n ih =>
    rw [List.range_succ,List.foldl_append]
    exact step n (by omega) _ (ih fun i hi => step i (by omega))

theorem key (enc : Encoded (setupMode b).L w fixture) (n i s : Nat) :
    Computes b w (Formula.keygen (setupMode b).L n i s) := by
  unfold Formula.keygen
  dsimp only
  refine Computes.auto (Computes.diff (fold (fold ?_ ?_) ?_) (Computes.load _ _)) _
  · split
    · apply fold
      · unfold Computes Formula.pk
        simp only [coeff,eval];intros;trivial
      intro j _ z prev
      exact prev.diff ((Computes.load _ _).mul (Computes.load _ _))
    unfold Computes
    simp only [coeff,eval];intros;trivial
  · intro _ _ z prev
    apply fold prev
    intro j _ u hu
    split
    · exact Computes.sum ((Computes.load _ _).mul (Computes.load _ _))
        (hu.diff (((Computes.load _ _).auto _).mul (Computes.load _ _)))
    exact hu.diff (((Computes.load _ _).auto _).mul (Computes.load _ _))
  intro d hd z prev
  exact prev.diff (((Computes.proj enc hd).auto _).mul (Computes.load _ _))

end Exact
variable {b : Bool} {p : Dense.Plan} {steps : Nat} {m : Bytes}

/-- Exactly the four KeyGen target polynomials inside Sampling, with
integer coefficientwise projection in place of every sequence of drops. -/
def FiniteKeyTarget (g : Launch) (u : Bytes) :=
  let l := g.a.L
  let n := g.a.rows+3*l
  ∀ i < 4, ∀ t < l, ∀ j < 16,
    let x := Exact.eval g.a.wide g.input (Formula.keygen l n i g.steps) t j
    x < fixture.q t ∧
      g.At u i (g.p.sample+(8*l+128*l*n+i*g.a.stride+Layout.index t j)) x

theorem finite_key {st : Stage}
    (code : codeReady (keyMode b) (p.kernel .keyGen))
    (check : Formula.verify (keyMode b) (p.kernel .keyGen).body.toArray)
    (budget : ceiling (keyMode b) ≤ p.fuel)
    (init : Input (keyMode b) p.toLayout steps m)
    (hw : Cells (actual (keyMode b) p steps st m)) :
    let g := actual (keyMode b) p steps st m
    ∃ u, SegmentRun p ((keyMode b).shape steps) [(st,.grid (keyMode b).task.op 4)] m u ∧
      g.Published m u ∧ FiniteKeyTarget g u ∧ stored p.heap u = g.paint (stored p.heap m) ∧
      snapshot p.heap u = g.paint (snapshot p.heap m) := by
  obtain ⟨u,run,pub,out,rest⟩ := key_entry code check budget init hw
  refine ⟨u,run,pub,?_,rest⟩
  unfold FiniteKeyTarget
  intro l n i hi t ht j hj
  have he := Exact.key (b := b) hw.toEncoded n i steps t ht j hj
  have h := out i hi t ht j hj
  dsimp only at h ⊢
  exact (congrArg (fun z => z < fixture.q t ∧
    (actual (keyMode b) p steps st m).At u i
      (p.sample+(8*l+128*l*n+i*(keyMode b).stride+Layout.index t j)) z) he).mp h

end Fixtures
end ExpLUT.InitPTX.Ring

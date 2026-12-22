import ExpLUT.InitRingWhole

namespace ExpLUT.InitPTX.Ring
open Lachesis Lachesis.Front Verify
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

/-- This input predicate only mentions the coefficients read at polynomial
leaves and the projection multipliers. The expression contains no memory,
computed coefficient, or output value. -/
def Fed (a : Basis) (w : Words) (l : Nat) : Nat → Expr → Prop
  | _,.zero => True
  | n,.load b u => ∀ t < n, ∀ j < 16, w b (u+Layout.index t j)%B < a.table.q t
  | n,.repack x | n,.aut _ x | n,.move _ _ x => Fed a w l n x
  | n,.add x y | n,.sub x y | n,.mul x y => Fed a w l n x ∧ Fed a w l n y
  | _,.digit _ x | _,.pad x => Fed a w l l x
  | _,.project d x => Fed a w l (2*l) x ∧
      ∀ t < 2*l, PairAt w (Layout.weight l d t) (a.weight d t) (a.table.q t)

def Geometry (e : Env) (l : Nat) : Nat → Expr → Prop
  | _,.zero | _,.load .. => True
  | n,.repack x | n,.aut _ x => Geometry e l n x
  | n,.add x y | n,.sub x y | n,.mul x y => Geometry e l n x ∧ Geometry e l n y
  | _,.digit d x => d < 3*l ∧ Geometry e l l x
  | _,.pad x => Geometry e l l x
  | n,.project _ x => n ≤ l ∧ Geometry e l (2*l) x
  | n,.move side shift x => side < 2 ∧ shift = 2*(sideBit e.p side).toNat ∧
      e.z.reg 4 = e.p.x.toNat ∧ e.z.reg 5 = e.p.y.toNat ∧ Geometry e l n x

theorem prepare {e : Env} {a : Basis} {w : Words} {l n : Nat} {x : Expr}
    (h : Geometry e l n x) (r : Fed a w l n x) : x.Ready a w e l n := by
  induction x generalizing n <;> rw [Geometry] at h <;> rw [Fed] at r <;> rw [Expr.Ready]
  case zero | load => exact r
  case repack _ ih | aut _ _ ih | pad _ ih => exact ih h r
  case add _ _ ix iy | sub _ _ ix iy | mul _ _ ix iy => exact ⟨ix h.1 r.1,iy h.2 r.2⟩
  case digit _ _ ih => exact ⟨h.1,ih h.2 r⟩
  case project _ _ ih => exact ⟨h.1,ih h.2 r.1,r.2⟩
  case move _ _ _ ih => exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,ih h.2.2.2.2 r⟩

namespace Formula
variable {l n i s : Nat} {e : Env}

theorem fold_geo {v : Expr} {f : Expr → Nat → Expr} {k : Nat} (start : Geometry e l n v)
    (step : ∀ i < k, ∀ z, Geometry e l n z → Geometry e l n (f z i)) :
    Geometry e l n ((List.range k).foldl f v) := by
  induction k with
  | zero => exact start
  | succ k ih =>
    rw [List.range_succ,List.foldl_append]
    exact step k (by omega) _ (ih fun i hi => step i (by omega))

theorem key_geo (e : Env) (l n i s : Nat) : Geometry e l l (keygen l n i s) := by
  unfold keygen;dsimp only
  refine ⟨?_,trivial⟩
  refine fold_geo (fold_geo ?_ ?_) ?_
  · split
    · apply fold_geo (by trivial)
      intro _ _ _ prev;exact ⟨prev,trivial,trivial⟩
    · trivial
  · intro _ _ z prev
    apply fold_geo prev
    intro _ _ y hy
    split
    · exact ⟨⟨trivial,trivial⟩,hy,trivial,trivial⟩
    · exact ⟨hy,trivial,trivial⟩
  · intro _ _ z prev
    exact ⟨prev,⟨le_rfl,trivial⟩,trivial⟩

theorem companion_geo (e : Env) (l n i : Nat) (hl : 0 < l) :
    Geometry e l (2*l) (companion l n i) := by
  unfold companion bottom;dsimp only
  split_ifs <;> simp only [Geometry,pk,ct,mac,secret,true_and,and_true]
    <;> exact Nat.mod_lt _ (by omega)

theorem first_geo (c : Context) (e : Env) : Geometry e c.a.L (first c).count (first c).expr := by
  simp only [first,principal]
  cases h : c.a.task
  · trivial
  · exact companion_geo _ _ _ _ (by unfold Mode.L;split <;> decide)
  · trivial
  · exact key_geo _ _ _ _ _

theorem fields_geo (g : Launch) (i : Nat) (step : g.steps = 1 ∨ g.steps = 2)
    {f : Target} (hf : f ∈ fields (g.cfg i)) :
    Geometry (environment g i) g.a.L f.count f.expr := by
  unfold fields at hf
  split at hf
  · rw [List.mem_singleton] at hf;subst f;exact first_geo (g.cfg i) (environment g i)
  next enc =>
    have task : g.a.task = .enc := by
      change ¬ (g.a.task != Task.enc) = true at enc; simpa using enc
    rcases List.mem_cons.mp hf with rfl|rest
    · exact first_geo (g.cfg i) (environment g i)
    rcases List.mem_append.mp rest with msg'|row'
    · split at msg'
      · rw [List.mem_singleton] at msg';subst f
        simp only [msg,message];split <;> trivial
      simp at msg'
    split at row'
    next =>
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp row'
      have h := List.mem_range.mp hj
      have flags := (ranks (a := g.a) (p := g.args) i step).2.1 task
      change ((g.cfg i).x,(g.cfg i).y,(g.cfg i).msg) = _ at flags
      have x : (g.cfg i).x = g.args.x := congrArg Prod.fst flags
      have y : (g.cfg i).y = g.args.y := congrArg (fun w => w.2.1) flags
      have bits : (environment g i).z.reg 4 = (environment g i).p.x.toNat ∧
          (environment g i).z.reg 5 = (environment g i).p.y.toNat := by
        rcases g with ⟨⟨op,b⟩,p,n,st,body,fuel,w⟩
        change op = .enc at task
        subst op;cases b <;> exact ⟨rfl,rfl⟩
      simp only [row]
      split
      · unfold helper;dsimp only;split <;> trivial
      next high =>
        unfold lower;dsimp only
        refine ⟨trivial,⟨by omega,?_,bits.1,bits.2,?_⟩,trivial,trivial⟩
        · simp only [sideBit,x,y,environment]
          split_ifs <;> first | rfl | omega
        split <;> trivial
    simp at row'

end Formula

structure Sources (g : Launch) (a : Basis) : Prop extends Encoded g.a.L g.input a.table where
  low : ∀ t < g.a.L, 512 < a.table.q t
  leaves : ∀ i < g.a.n, ∀ f ∈ Formula.fields (g.cfg i), Fed a g.input g.a.L f.count f.expr

theorem Sources.supplied {g : Launch} {a : Basis} (s : Sources g a)
    (step : g.steps = 1 ∨ g.steps = 2) : Supplied g a :=
  ⟨s.toEncoded,s.low,fun i hi f hf => prepare (Formula.fields_geo g i step hf) (s.leaves i hi f hf)⟩
end ExpLUT.InitPTX.Ring

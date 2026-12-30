import SigabaNeoStd.Circuit.Direct.Compiler.Schedule

/-! A public width check. It is performed on the expanded syntax,
without running any loops or evaluating private inputs. -/
namespace SigabaNeo.Circuit.Direct.Compiler
open ExactWork.Formula (size_congr)
set_option autoImplicit false

/-- Component ports evaluate with κ = 0 and their own parameter binding. -/
def instantiate (d : Component) (ps : List Size) : {idx : Size.Kind} → Size idx → Size idx
  | _, .const n => .const n
  | _, .kappa => 0
  | _, .var x => ((d.params.zip ps).lookup x).getD 0
  | _, .add a b => .add (instantiate d ps a) (instantiate d ps b)
  | _, .mul a b => .mul (instantiate d ps a) (instantiate d ps b)
  | _, .clog2 a => .clog2 (instantiate d ps a)
  | _, .pow2 a => .pow2 (instantiate d ps a)
  | _, .nthRoot q a => .nthRoot q (instantiate d ps a)
  | _, e@(.exponential ..) => e

private theorem lookup_values (x : String) (κ : Nat) (e : WiringEnv)
    (names : List String) (ps : List Size) :
    (((names.zip ps).lookup x).getD 0).eval κ e =
      ((names.zip (ps.map (·.eval κ e))).lookup x).getD 0 := by
  induction names generalizing ps with
  | nil => rfl
  | cons a names ih =>
    cases ps with
    | nil => rfl
    | cons p ps =>
      simp only [List.zip_cons_cons,List.map_cons,List.lookup_cons]
      cases x == a
      · exact ih ps
      · rfl

theorem instantiate_eq (d : Component) (ps : List Size) (κ : Nat) (e : WiringEnv) (w : Size) :
    (instantiate d ps w).eval κ e = w.eval 0 (d.env (ps.map (·.eval κ e))) := by
  induction w with
  | const | kappa => rfl
  | var i => exact lookup_values i κ e d.params ps
  | add a b ha hb | mul a b ha hb => simp only [instantiate,Size.eval,ha,hb]
  | clog2 a ha | pow2 a ha | nthRoot _ a ha => simp only [instantiate,Size.eval,ha]

def aligned (g : Implementation) (d : Component) (ps : List Size) (pr : Port × Ref) :=
  decide (width g pr.2 = instantiate d ps pr.1.width)

def stable (g : Implementation) (i : String) :=
  g.buffers.all fun b => !(b.width.mentions i)

mutual
def wired (g : Implementation) : Node → Bool
  | .call op ps ins outs =>
    let d := op.component
    (d.inputs.zip ins).all (aligned g d ps) && (d.outputs.zip outs).all (aligned g d ps)
  | .seq ns => wiredAll g ns
  | .loop i _ b | .parallel i _ b => stable g i && wired g b
  | .copy d s _ => decide (width g d = width g s)
  | .select d _ a b => decide (width g d = width g a ∧ width g d = width g b)
  | .oracle .. | .gather .. => true
  | .until i _ _ b =>
    decide (g.buffers.map Buffer.name).Nodup && (stable g i && wired g b)
  | .invoke .. => false

def wiredAll (g : Implementation) : List Node → Bool
  | [] => true
  | b :: bs => wired g b && wiredAll g bs
end

def wiredProgram (g : Implementation) := g.algorithms.all (fun a => wired g (g.body a))

theorem aligned_eq {g : Implementation} {d : Component} {ps : List Size}
    {p : Port} {r : Ref} (h : aligned g d ps (p,r) = true) (κ : Nat) (e : WiringEnv) :
    widthAt g κ e r = p.width.eval 0 (d.env (ps.map (·.eval κ e))) := by
  rw [← width_eq,show width g r = _ from of_decide_eq_true h,instantiate_eq]

theorem stable_width {g : Implementation} {i : String} (h : stable g i = true)
    {b : Buffer} (hb : b ∈ g.buffers) (κ : Nat) (e : WiringEnv) (j : Nat) :
    b.width.eval κ (bindVar e i j) = b.width.eval κ e := by
  have hx : b.width.mentions i = false := by
    simpa using (List.all_eq_true.mp h b hb)
  exact size_congr κ (fun y hy => by simp [bindVar,hy]) b.width hx
end SigabaNeo.Circuit.Direct.Compiler

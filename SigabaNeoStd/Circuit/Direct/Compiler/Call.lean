import SigabaNeoStd.Circuit.Direct.Compiler.Store
import SigabaNeoStd.Circuit.Direct.Compiler.Nodes

/-! Each successful call reads the actual buffer slices, checks the
predicate before sampling, then writes the wires computed by the kernel.
No assumption about the response to a later query enters this proof. -/
namespace SigabaNeo.Circuit.Direct.Compiler
open Block
set_option autoImplicit false

variable {g : Implementation} {κ ops : Nat} {e : WiringEnv} {s : Store} {R : Locks}
variable {d : Component} {args : List Nat} {k : Kernel}

def PortOK (env : WiringEnv) (p : Port) (xs : List Nat) : Prop :=
  xs.length = p.count.eval 0 env ∧ Fits (p.width.eval 0 env) xs

theorem ports_in (hs : Bounded g κ e R s) (d : Component) (ps : List Size) (rs : List Ref)
    (hl : rs.length = d.inputs.length)
    (hw : (d.inputs.zip rs).all (aligned g d ps) = true) :
    let pv := ps.map (·.eval κ e)
    let f := fun pr : Port × Ref => readRef (m := Exec ops) κ s e pr.2 (pr.1.count.eval 0 (d.env pv))
    Related (d.Shaped pv d.inputs) ((d.inputs.zip rs).mapM f) ((d.inputs.zip rs).mapM f) := by
  intro pv f
  have h : Related (List.Forall₂ (fun pr : Port × Ref => PortOK (d.env pv) pr.1)
      (d.inputs.zip rs)) ((d.inputs.zip rs).mapM f) ((d.inputs.zip rs).mapM f) := by
    apply Related.mapM
    rintro ⟨p,r⟩ hp
    refine (read_ok hs r _).imp (fun xs hx => ⟨hx.1,?_⟩)
    have he := aligned_eq (List.all_eq_true.mp hw (p,r) hp) κ e
    exact he ▸ hx.2
  apply h.imp
  intro xs hx
  have ho : List.Forall₂ (PortOK (d.env pv)) ((d.inputs.zip rs).map Prod.fst) xs :=
    List.forall₂_map_left_iff.mpr hx
  rw [List.map_fst_zip hl.ge] at ho
  exact ⟨ho.length_eq.symm,fun (p,x) hi => List.forall₂_zip ho hi⟩

theorem ports_out (env : WiringEnv) (y : Bus) (off : Nat) (ps : List Port) :
    List.Forall₂ (PortOK env) ps (outputs env y off ps) := by
  induction ps generalizing off with
  | nil => exact .nil
  | cons p ps ih =>
    apply List.Forall₂.cons _ (ih _)
    refine ⟨by simp,?_⟩
    intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    exact bits_lt _ _

theorem mapped_widths {ps : List Size} {ports : List Port} {rs : List Ref}
    {ys : List (List Nat)} (hl : rs.length = ports.length)
    (hw : (ports.zip rs).all (aligned g d ps) = true)
    (hy : List.Forall₂ (PortOK (d.env (ps.map (·.eval κ e)))) ports ys) :
    List.Forall₂ (fun r => Fits (widthAt g κ e r)) rs ys := by
  induction hy generalizing rs with
  | nil => simp [show rs = [] from List.eq_nil_of_length_eq_zero hl]
  | @cons p y ps' ys' hy _ ih =>
    cases rs with
    | nil => simp at hl
    | cons r rs =>
      rw [List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at hw
      refine .cons ?_ (ih (by simpa using hl) hw.2)
      rw [aligned_eq hw.1]
      exact hy.2

theorem valid_eq (h : k.Correct d args) {xs : List (List Nat)} (hx : d.Shaped args d.inputs xs) :
    k.valid.all (fun b => b.run (inputs (d.env args) d.inputs xs []) 0) =
      d.require args xs := by
  have t := congrArg Option.isSome (h xs (List.replicate (d.randAt args) false) hx (by simp))
  simp only [Kernel.eval] at t
  split at t <;> split at t <;> simp_all only [Option.isSome_none,Option.isSome_some,
    Bool.not_eq_true,Bool.false_eq_true,Bool.true_eq_false]

theorem data_eq (h : k.Correct d args) {xs : List (List Nat)} (hx : d.Shaped args d.inputs xs)
    (ok : d.require args xs = true) {cs : List Bool} (hc : cs.length = d.randAt args) :
    outputs (d.env args) (k.data.run (inputs (d.env args) d.inputs xs cs)) 0 d.outputs =
      d.meaning args xs cs := by
  simpa only [Kernel.eval,valid_eq h hx,ok,↓reduceIte,Option.some.injEq] using h xs cs hx hc

private theorem freshBits_eq (n : Nat) :
    freshBits (Program.handler (ops := ops)) n = Program.handler.coins n := by
  by_cases h : n = 0
  · subst n
    simp [freshBits,Program.handler,Program.coins,Cslib.ProbOracleComp.sample_pure,OptionT.lift]
    rfl
  · simp [freshBits,h]

theorem call_ok (hs : Bounded g κ e R s) (op : Op) (ps : List Size) (src dst : List Ref)
    (free : Free R (dst.map Ref.buf))
    (hw : wired g (.call op ps src dst) = true)
    (h : k.Correct op.component (ps.map (·.eval κ e))) :
    let d := op.component
    let pv := ps.map (·.eval κ e)
    Related (ops := ops) (Bounded g κ e R)
      (Phase.run g κ Program.handler s
        (.logic e (d.env pv) d.inputs d.outputs src dst (d.randAt pv) k))
      ((Node.call op ps src dst).run g κ Program.handler e s) := by
  dsimp only
  rw [wired,Bool.and_eq_true] at hw
  rw [Phase.run,Node.run,freshBits_eq]
  dsimp only
  set d := op.component
  set pv := ps.map (·.eval κ e)
  by_cases ha : src.length = d.inputs.length ∧ dst.length = d.outputs.length
  · simp only [guardM,decide_eq_true ha,↓reduceIte,pure_bind]
    refine (ports_in hs d ps src ha.1 hw.1).bind (fun xs hx => ?_)
    have hfits : (d.inputs.zip xs).all (fun (p,x) => x.all (· < 2^p.width.eval 0 (d.env pv))) =
        true := by
      apply List.all_eq_true.mpr
      rintro ⟨p,x⟩ hp
      exact List.all_eq_true.mpr fun a hh => decide_eq_true ((hx.2 (p,x) hp).2 a hh)
    have hc' := valid_eq h hx
    rw [hc']
    by_cases ok : d.require pv xs = true
    · simp only [hfits,ok,↓reduceIte,pure_bind]
      refine (Related.coins (d.randAt pv)).bind fun cs hc => ?_
      rw [← data_eq h hx ok hc]
      have hy := ports_out (d.env pv) (k.data.run (inputs (d.env pv) d.inputs xs cs)) 0 d.outputs
      have hl := hy.length_eq.symm.trans ha.2.symm
      have hm := mapped_widths (κ := κ) (e := e) ha.2 hw.2 hy
      simp only [decide_eq_true hl,↓reduceIte,pure_bind]
      apply Related.foldlM s hs
      rintro ⟨r,y⟩ hr t ht
      exact write_ok ht r (free r.buf (List.mem_map_of_mem (List.of_mem_zip hr).1))
        (List.forall₂_zip hm hr)
    · simp only [hfits,ok,↓reduceIte,pure_bind]
      exact .fail
  · simp only [guardM,decide_eq_false ha,Bool.false_eq_true,↓reduceIte,failure_bind]
    exact .fail

end SigabaNeo.Circuit.Direct.Compiler

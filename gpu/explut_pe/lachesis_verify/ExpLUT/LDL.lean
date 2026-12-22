import PE.ExpLUT.Practical.IR.Panel
import ExpLUT.Division
import ExpLUT.ScaledRoot

/-!
Modular implementation of the two loops in ldl.cuh. Each arithmetic
operation is a complete probe launch. The scheduler moves the four
output words to the next call. Indices, sign changes, control and matrix
assignments are host operations in this contract.
-/
namespace ExpLUT
namespace LDL
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def Op.body : Op → Code
  | .plus => signedAddBody
  | .minus => signedSubBody
  | .times => signedMulBody
  | .divide => signedDivBody
  | .root => scaledRootBody

def request (p : Nat) (o : Op) (x y : Q) : List Access :=
  match o with
  | .root => params [p,x.h.val,x.l.val]
  | _ => qArgs p x.h.val x.l.val y.h.val y.l.val x.neg y.neg x.bad y.bad

def response (p : Nat) (o : Op) (r : Q) : List Access :=
  match o with
  | .root => [output p r.h.val, second p r.l.val]
  | _ => qStores p r.h.val r.l.val r.neg.toNat r.bad.toNat

/-- Root has a two-word output. Its sign and sticky error are determined
by the caller as in fixed_point.cuh. -/
def callOK (p : Nat) (o : Op) (x y r : Q) : Prop :=
  Refines o.body (request p o x y ++ response p o r) ∧
    (o = .root → r.neg = false ∧ r.bad = (x.bad || x.neg))

private theorem scalar (p : Nat) (o : Op) (x y : Q) :
    callOK p o x y (computeQ o x y) := by
  have pack (z : Int) (b : Bool) :
      qStores p (checked z b).h.val (checked z b).l.val
        (checked z b).neg.toNat (checked z b).bad.toNat = qOutput p z b := by
    simp only [checked,Q.raw,qStores,output,second,qOutput,Nat.mod_mod]
  cases o
  · refine ⟨?_,by simp⟩
    simp only [Op.body,request,response,computeQ,pack]
    exact signed_add _ _ _ _ _ _ _ _ _ x.h.isLt x.l.isLt y.h.isLt y.l.isLt
  · refine ⟨?_,by simp⟩
    simp only [Op.body,request,response,computeQ,pack]
    exact signed_sub _ _ _ _ _ _ _ _ _ x.h.isLt x.l.isLt y.h.isLt y.l.isLt
  · refine ⟨?_,by simp⟩
    simp only [Op.body,request,response,computeQ,pack]
    exact signed_mul _ _ _ _ _ _ _ _ _ x.h.isLt x.l.isLt y.h.isLt y.l.isLt
  · refine ⟨?_,by simp⟩
    have div := signed_div p _ _ _ _ x.neg y.neg x.bad y.bad
      x.h.isLt x.l.isLt y.h.isLt y.l.isLt
    simp only [Op.body,request,response,computeQ]
    have abs_eq (z : Q) : z.abs = mag z.h.val z.l.val := rfl
    have num_eq (z : Q) : z.num = qNumerator (mag z.h.val z.l.val) z.neg := rfl
    simp only [num_eq,abs_eq]
    by_cases hz : mag y.h.val y.l.val = 0
    · simp only [hz,ite_true] at div ⊢
      exact div
    · simp only [hz,ite_false,pack] at div ⊢
      exact div
  · refine ⟨?_,fun _ => ⟨rfl,rfl⟩⟩
    have root := scaled_root p _ _ x.h.isLt x.l.isLt
    simp only [Op.body,request,response,computeQ,Q.raw,Q.abs,output,second,Nat.mod_mod]
    exact root

variable {α : Type}

abbrev Trace := List (Code × List Access)

inductive Runs (p : Nat) : Program α → Trace → α → Prop
  | ret (x : α) : Runs p (.ret x) [] x
  | call {o x y r k tr z} : callOK p o x y r → Runs p (k r) tr z →
      Runs p (.call o x y k) ((o.body,request p o x y ++ response p o r)::tr) z

private theorem complete (p : Nat) (q : Program α) : ∃ tr, Runs p q tr (value q) := by
  induction q with
  | ret x => exact ⟨[],.ret x⟩
  | call o x y k ih =>
    obtain ⟨tr,h⟩ := ih (computeQ o x y)
    exact ⟨_,.call (scalar p o x y) h⟩

end LDL
open LDL

/-- Complete modular LDL elimination for every size, including a failing
pivot, division or Schur update. -/
theorem ldl_probes (p n : Nat) (a : Matrix) :
    ∃ tr, Runs p (elimination n a) tr (ldlSpec n a) := by
  rw [← elimination_eq]
  exact complete _ _

/-- The additional factor pass includes each scaled root and rescaling
and skips the entire pass if elimination failed. -/
theorem ldl_factor_probes (p n : Nat) (a : Matrix) :
    ∃ tr, Runs p (factor n a) tr (factorSpec n a) := by
  rw [← factor_eq_spec]
  exact complete _ _

/-- Emit the eliminations from the same typed shape used in PEIR. -/
theorem ldl_compiled (p : Nat) {n : Nat} (code : ExpLUTIR.Micro.Elimination n) (a : Matrix) :
    ∃ tr, Runs p (compile code a) tr (factorSpec n a) := by
  rw [compile_factor]
  exact ldl_factor_probes _ _ _

/-- Both Fourier accumulation and the lower Gram triangle precede
the pivot and scaling passes in the same emitted program. -/
theorem ldl_offline_probes (p : Nat) (s : Slot) (init : Matrix) :
    ∃ tr, Runs p (s.program init) tr
      (value s.forward,factorSpec s.rows (value (s.matrix (value s.forward) init))) := by
  have h := complete p (s.program init)
  rw [s.result] at h
  exact h

/-- All probe responses together compute the row-major pivot recurrence,
including the exact failure criterion and every scaled coefficient. -/
theorem ldl_coordinates (p : Nat) (s : Slot) (init : Matrix) :
    ∃ tr t r, Runs p (s.program init) tr (t,r) ∧ t = value s.forward ∧
      Reaches (Success s.rows (gramMatrix s)) (fun m => ∀ i < s.rows, ∀ j < s.rows,
        m (i*s.rows+j) = resultMatrix s.rows (gramMatrix s) i j) r := by
  obtain ⟨tr,h⟩ := ldl_offline_probes p s init
  have e := slot_result s init
  rw [s.result] at e
  exact ⟨tr,_,_,h,rfl,e⟩

/-- Every published transformed row is valid and every factor cell
is determined by the same modular execution. Padding and scratch outside the declared
rectangle are deliberately left unobserved. -/
theorem ldl_published (p : Nat) (s : Slot) (init : Matrix) :
    ∃ tr t r, Runs p (s.program init) tr (t,r) ∧
      (r.ok = true ↔ Success s.rows (gramMatrix s)) ∧
      (r.ok = true → (∀ i < s.rows, ∀ j < s.cols, (t (i*s.cols+j)).valid) ∧
        (∀ i < s.rows, ∀ j < s.rows, r.matrix (i*s.rows+j) = resultMatrix s.rows (gramMatrix s) i j)) := by
  obtain ⟨tr,t,r,exec,et,out⟩ := ldl_coordinates p s init
  subst t
  exact ⟨tr,_,_,exec,out.status,fun ok =>
    ⟨forward_clear _ (out.status.mp ok).1,out.result ok⟩⟩

/-- Launching one slot from fresh parameter words runs the root table
and scale arithmetic first. The exact result can also be obtained
with a single shared setup and the same per-slot publication. -/
theorem ldl_setup_probes (p : Nat) (s : Parameters) :
    (∃ tr, Runs p s.setup tr (value s.setup)) ∧
    ∀ j init, ∃ tr, Runs p (s.launch j init) tr
      ((value s.setup).bind fun c =>
        ((s.slot c j).publish init).map fun v => (c,v.1,v.2)) := by
  refine ⟨complete p _,?_⟩
  intro j init
  have t := complete p (s.launch j init)
  rw [Parameters.launch_eq] at t
  exact t

/-- A single trace for the shared setup and all frequency slots.
When setup returns constants, success is determined by the independent
pivot and scaling tests on every slot, for arbitrary initial memory. -/
theorem ldl_batch_probes (p : Nat) (s : Parameters) (init : Nat → Matrix) :
    ∃ tr r, Runs p (s.batch init) tr r ∧
      (∀ c, value s.setup = some c →
        (r.isSome ↔ ∀ i < s.length, Success s.rows (gramMatrix (s.slot c i)))) ∧
      (∀ out, r = some out → value s.setup = some out.data ∧
        ∀ i < s.length, (s.slot out.data i).publish (init i) =
          some ((out.bank i).1,(out.bank i).2.matrix)) := by
  obtain ⟨tr,h⟩ := complete p (s.batch init)
  exact ⟨tr,_,h,fun _ setup => batch_success init setup,fun _ eq => batch_slots eq⟩

/-- Descending in-place writes for the top rows, ascending writes for
the bottom rows, and the exact out-of-footprint frame. -/
theorem ldl_apply_probes (p : Nat) (s : Application) (addr : Nat → Nat) (x : Matrix)
    (sep : s.Separate addr) :
    ∃ tr r, Runs p (s.inPlace addr x) tr r ∧
      Reaches (s.Ready (x ∘ addr)) (s.Complete addr x) r := by
  obtain ⟨tr,h⟩ := complete p (s.inPlace addr x)
  exact ⟨tr,_,h,s.run addr x sep⟩

/-- The real inverse coefficient is divided by N after summing over
frequencies. A complete trace includes the exact failure decision. -/
theorem ldl_online_probes (p : Nat) (s : Online) :
    ∃ tr r, Runs p s.centers tr r ∧ (r.isSome ↔ s.Ready) ∧
      (∀ cs, r = some cs → ∀ a < s.width*s.length,
        cs a = value (s.inverseAt s.colored a)) := by
  obtain ⟨tr,h⟩ := complete p s.centers
  exact ⟨tr,_,h,s.status,fun _ ok => (s.published ok).2⟩

theorem ldl_panel_probes (p : Nat) (s : Parameters) (init : Nat → Matrix) (zs : List (Nat → Int)) :
    ∃ tr, Runs p (s.panel init zs) tr ((value (s.batch init)).map fun u =>
      zs.map fun z => value (s.online u z).centers) := by
  rw [← s.reuse]
  exact complete _ _

#print axioms ldl_panel_probes
#print axioms ldl_online_probes
#print axioms ldl_apply_probes
#print axioms ldl_batch_probes
#print axioms ldl_setup_probes
#print axioms ldl_published
#print axioms ldl_coordinates
#print axioms ldl_offline_probes
#print axioms ldl_compiled
#print axioms ldl_probes
#print axioms ldl_factor_probes
end ExpLUT

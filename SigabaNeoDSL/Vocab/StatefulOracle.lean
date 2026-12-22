import SigabaNeoDSL.Vocab.Call
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

/-!
# Stateful oracle implementations

The core asks for a distribution of the next reply given a transcript. A DSL oracle
specifies an initial state distribution and a joint distribution of reply and next state.
Recover the conditional state after each recorded reply, in chronological order. This
retains hidden randomness even when the transcript does not determine the state.

`observe_bind` proves that drawing a reply and reconstructing the state this way
gives exactly the original joint law.
-/

namespace SigabaNeo.DSL

/-- A private state shared by all the algorithms at one security parameter. -/
structure StatefulOracle (ops : ℕ) (σ : Type) where
  init : PMF σ
  step : Fin ops → Bits → σ → PMF (Bits × σ)

namespace StatefulOracle

open Classical

variable {ops : ℕ} {σ : Type}

private theorem reply_mass (d : PMF (Bits × σ)) (a : Bits) :
    (d.map Prod.fst) a = ∑' s, d (a, s) := by
  rw [PMF.map_apply, tsum_prod']
  rw [tsum_eq_single a]
  · simp
  · intro b hb
    simp [Ne.symm hb]

/-- The next state conditioned on the reply. The fallback only totalizes histories
that have probability zero under this oracle. -/
noncomputable def observe (d : PMF (Bits × σ)) (a : Bits) : PMF σ :=
  if h : (d.map Prod.fst) a ≠ 0 then
    PMF.normalize (fun s ↦ d (a, s)) (by rw [← reply_mass]; exact h)
      (by rw [← reply_mass]; exact PMF.apply_ne_top _ _)
  else d.map Prod.snd

theorem observe_mul (d : PMF (Bits × σ)) (a : Bits) (s : σ) :
    (d.map Prod.fst) a * observe d a s = d (a, s) := by
  unfold observe
  split_ifs with h
  · rw [PMF.normalize_apply, ← reply_mass, mul_left_comm,
      ENNReal.mul_inv_cancel h (PMF.apply_ne_top _ _), mul_one]
  · have ha := not_not.mp h
    rw [ha, zero_mul]
    symm
    apply (PMF.apply_eq_zero_iff _ _).mpr
    exact fun hs ↦ (PMF.apply_eq_zero_iff _ _).mp ha
      ((PMF.mem_support_map_iff _ _ _).mpr ⟨(a, s), hs, rfl⟩)

theorem observe_bind (d : PMF (Bits × σ)) :
    (d.map Prod.fst).bind (fun a ↦ (observe d a).map (a, ·)) = d := by
  ext ⟨a, s⟩
  exact (Cslib.Probability.PMF.bind_pair_apply (d.map Prod.fst) (observe d) a s).trans
    (observe_mul d a s)

variable (M : StatefulOracle ops σ)

/-- The posterior state after the given transcript, oldest entry first. -/
noncomputable def replay (log : List (Fin ops × Bits × Bits)) : PMF σ :=
  log.foldl (fun μ e ↦ observe (μ.bind (M.step e.1 e.2.1)) e.2.2) M.init

@[simp] theorem replay_nil : M.replay [] = M.init := rfl

theorem replay_append (log : List (Fin ops × Bits × Bits)) (i : Fin ops) (q a : Bits) :
    M.replay (log ++ [(i, q, a)]) = observe ((M.replay log).bind (M.step i q)) a := by
  simp [replay, List.foldl_append]

/-- The concrete implementation used by the trusted oracle interface. -/
noncomputable def toImpl : OracleImpl ops := fun log q ↦
  ((M.replay log).bind (M.step q.1 q.2)).map Prod.fst

/-- One step of the history-based implementation recovers the original state transition. -/
theorem toImpl_step (log : List (Fin ops × Bits × Bits)) (i : Fin ops) (q : Bits) :
    (M.toImpl log (i, q)).bind (fun a ↦ (M.replay (log ++ [(i, q, a)])).map (a, ·)) =
      (M.replay log).bind (M.step i q) := by
  simp only [replay_append]
  exact observe_bind _

open Cslib in
/-- Calling the generated implementation through the DSL interpreter gives any adaptive
program exactly the output law of a single initialization followed by direct transitions.
Use the privileged interface so the theorem covers public and private calls together. -/
theorem runWith_toImpl {α : Type} (pub : Fin ops → Bool)
    (p : ProbOracleComp (fun _ : Fin ops × Bits ↦ Bits) α) :
    (ProbOracleComp.runWith (fun q ↦ (Ext.ofImpl ops pub M.toImpl).query true q.1.val q.2)
      p []).map Prod.fst =
    (M.init.bind (ProbOracleComp.runWith (fun q ↦ M.step q.1 q.2) p)).map Prod.fst := by
  let back := fun log : List ExtEntry ↦ M.replay (log.filterMap fun e ↦
    if h : e.1 < ops then some (⟨e.1, h⟩, e.2) else none)
  have sim := ProbOracleComp.runWith_simulation
    (fun q ↦ (Ext.ofImpl ops pub M.toImpl).query true q.1.val q.2)
    (fun q ↦ M.step q.1 q.2) back (by
      rintro ⟨i, x⟩ log
      simp only [Ext.query, Ext.ofImpl, i.isLt, true_or, and_self, ite_true, dite_true,
        PMF.bind_map, Function.comp_def, back, List.filterMap_append, List.filterMap_cons,
        List.filterMap_nil, Fin.eta]
      exact M.toImpl_step _ i x) p []
  rw [show back [] = M.init from rfl] at sim
  rw [← sim, PMF.map_bind]
  simp [Function.comp_def, PMF.map, PMF.bind_const]

/-- Frame the reply only. Internal state and private draws need no bit encoding. -/
noncomputable def encode {β : Type} [HasBits β] (d : PMF (β × σ)) : PMF (Bits × σ) :=
  d.map fun r ↦ (bits r.1, r.2)

/-- A direct algorithm sends one word. A product result still needs to supply the
multiple outputs expected by a typed game binding. -/
noncomputable def call {β : Type} [HasBits β] [Outs β] (i : ℕ) (x : Bits) : Call β :=
  if Outs.arity β = 1 then Call.oracle i x
  else .ext fun E log ↦ (E.query true i x log).map fun r ↦
    ((fromBits r.1 : Option β).map Outs.encodeOuts |>.getD [], r.2)

/-- Decode a flat tuple of input words. A single argument uses its word directly. -/
noncomputable def inputs (arity : ℕ) (w : Bits) : Option (List Bits) :=
  if arity = 1 then some [w] else fromBits w

@[simp] theorem inputs_one (w : Bits) : inputs 1 w = some [w] := rfl

@[simp] theorem inputs_tuple (n : ℕ) (xs : List Bits) (h : n ≠ 1) :
    inputs n (encodeTuple xs) = some xs := by
  rw [inputs, ite_eq_right h]
  have hx : bits xs = encodeTuple xs := by
    change encodeTuple (xs.map bits) = _
    exact congrArg encodeTuple (List.map_id xs)
  rw [← hx, HasBits.fromBits_bits]

end StatefulOracle
end SigabaNeo.DSL

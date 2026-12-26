import SigabaNeoStd.Machines.IRMachine.Prog

/-!
# Samplers: randomized IRs without inputs

A sampler is an IR without input ports whose outputs are a function of its random bits. Its
machine here is a coin-free program `pre`, the coin machine drawing `m ps` coins onto a blank tape
`r` (one per cell of the template on tape `t`), then a coin-free program `post`
(`sampMachine`). The number `m ps` of coins drawn may be smaller than `randAt ps` when the meaning
does not depend on the remaining coins, e.g. when the output is empty: a machine may then halt in
`O(1)` steps without drawing the coins.

* `uniformBits_add`: `a + d` uniform bits are `a` uniform bits followed by `d` uniform bits.
* `implements_samp`: the machine implements the sampler, in `sampSteps` steps, if `post` takes the
  same time on all coin words and maps them to the outputs from the first tape after the
  parameter tapes on.
-/

namespace SigabaNeo.IRMachines.ExpLUTSamp

open Cslib Turing SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.IRMachines

variable {k : ℕ}

/-- `a + d` uniform bits are `a` uniform bits followed by `d` uniform bits. -/
theorem uniformBits_add (d : ℕ) : ∀ a : ℕ,
    Graph.IR.uniformBits (a + d) =
      (Graph.IR.uniformBits a).bind fun l => (Graph.IR.uniformBits d).map (l ++ ·)
  | 0 => by
    simp only [Nat.zero_add, Graph.IR.uniformBits, PMF.pure_bind, List.nil_append]
    exact (PMF.map_id _).symm
  | a + 1 => by
    rw [Nat.succ_add]
    show (ProbComp.eval (ProbComp.uniform Bool)).bind
        (fun b => (Graph.IR.uniformBits (a + d)).map (b :: ·)) =
      ((ProbComp.eval (ProbComp.uniform Bool)).bind
        fun b => (Graph.IR.uniformBits a).map (b :: ·)).bind _
    rw [PMF.bind_bind]
    congr 1
    funext b
    rw [uniformBits_add d a, PMF.map_bind, PMF.bind_map]
    congr 1
    funext l
    simp only [Function.comp_apply, PMF.map_comp]
    rfl

/-- The machine of a sampler: `pre`, the coin machine, `post`. -/
noncomputable def sampMachine (pre : Prog k) (r t : Fin k) (post : Prog k) :
    PM k (pre.State ⊕ (Bool ⊕ post.State)) :=
  (progM pre).seq ((coinsM r t).seq (progM post))

/-- The exact time of the machine of a sampler drawing `m ps` coins. -/
def sampSteps (ir : Graph.IR) (pre : Prog k) (r : Fin k) (post : Prog k) (m : List ℕ → ℕ)
    (ps : List ℕ) : ℕ :=
  exactTime pre (ir.inputStore k ps []) + (2 * m ps + 2) +
    exactTime post (Function.update (run pre (ir.inputStore k ps [])) r
      (List.replicate (m ps) false))

theorem admissible_noInputs {ir : Graph.IR} (hin : ir.inputs = []) {ps : List ℕ}
    {xs : List (List ℕ)} (h : ir.Admissible ps xs) : ps.length = ir.params.length ∧ xs = [] := by
  obtain ⟨hps, ⟨hxl, -⟩, -⟩ := h
  rw [hin] at hxl
  exact ⟨hps, List.eq_nil_of_length_eq_zero hxl⟩

/-- **A sampler**: `pre` leaves the tape `r` blank and a template of `m ps ≤ randAt ps` cells on
tape `t`; the coin machine draws `m ps` coins onto `r`; `post` takes the same time on every coin
word, and maps it to the outputs of the meaning on these coins followed by any others. -/
theorem implements_samp (ir : Graph.IR) (hin : ir.inputs = []) (pre post : Prog k) {r t : Fin k}
    (hrt : r ≠ t) (hpre : pre.WF) (hcpre : pre.CoinFree) (hpost : post.WF)
    (hcpost : post.CoinFree) (m : List ℕ → ℕ)
    (hm : ∀ ps, ps.length = ir.params.length → m ps ≤ ir.randAt ps)
    (hr : ∀ ps, ps.length = ir.params.length → run pre (ir.inputStore k ps []) r = [])
    (ht : ∀ ps, ps.length = ir.params.length → (run pre (ir.inputStore k ps []) t).length = m ps)
    (htime : ∀ ps, ps.length = ir.params.length → ∀ l : List Bool, l.length = m ps →
      exactTime post (Function.update (run pre (ir.inputStore k ps [])) r l) =
        exactTime post (Function.update (run pre (ir.inputStore k ps [])) r
          (List.replicate (m ps) false)))
    (hrun : ∀ ps, ps.length = ir.params.length → ∀ l l' : List Bool, l.length = m ps →
      l'.length = ir.randAt ps - m ps →
      cut ps.length (run post (Function.update (run pre (ir.inputStore k ps [])) r l)) =
        cut ps.length (ir.outputStore k ps (ir.meaning ps [] (l ++ l')))) :
    (toIR (sampMachine pre r t post)).Implements ir (sampSteps ir pre r post m) := by
  refine implements_toIR _ ir _ fun ps xs hx => ?_
  obtain ⟨hps, rfl⟩ := admissible_noInputs hin hx
  set s₁ := run pre (ir.inputStore k ps [])
  have hpre' := exact_progM pre hpre hcpre (ir.inputStore k ps [])
  have hc := exact_coinsM hrt s₁ (hr ps hps)
  rw [ht ps hps] at hc
  have hE : Exact (sampMachine pre r t post) (ir.inputStore k ps []) (sampSteps ir pre r post m ps)
      ((PMF.pure s₁).bind fun s => ((Graph.IR.uniformBits (m ps)).map
        fun l => Function.update s r l).bind fun s => PMF.pure (run post s)) := by
    unfold sampMachine sampSteps
    rw [Nat.add_assoc]
    refine hpre'.seq fun s hs => ?_
    rw [PMF.support_pure, Set.mem_singleton_iff] at hs
    subst hs
    refine hc.seq fun s hs => ?_
    obtain ⟨l, hl, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
    have hlen := length_of_mem_uniformBits _ l hl
    rw [← htime ps hps l hlen]
    exact exact_progM post hpost hcpost _
  refine ⟨_, hE, ?_⟩
  · simp only [PMF.pure_bind, PMF.bind_map]
    rw [PMF.map_bind, Graph.IR.law, PMF.map_comp, ← Nat.add_sub_cancel' (hm ps hps),
      uniformBits_add, PMF.map_bind]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun l hl => ?_
    have hlen := length_of_mem_uniformBits _ l hl
    simp only [Function.comp_apply]
    rw [PMF.pure_map, PMF.map_comp, ← PMF.bind_pure_comp]
    rw [Cslib.Probability.PMF.bind_congr_on_support _ _
      (fun _ => PMF.pure (cut ps.length (run post (Function.update s₁ r l)))) fun l' hl' => by
        simp only [Function.comp_apply]
        rw [hrun ps hps l l' hlen (length_of_mem_uniformBits _ l' hl')],
      PMF.bind_const]

end SigabaNeo.IRMachines.ExpLUTSamp

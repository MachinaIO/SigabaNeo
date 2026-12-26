import SigabaNeoStd.Machines.IRMachine.ExpLUTWords.Counters
import SigabaNeoStd.Machines.IRMachine.ExpLUTWords.F1
import SigabaNeoStd.Machines.Prog.RegMacros

/-!
# Generic blocks for the table machine

Blocks of the machine of the ExpLUT IR `TableParse`, independent of its tape layout:

* `oneAllOp`: the digit operation writing `true` everywhere (`carryOp_oneAllOp_snd`);
* `dbl d c`: `d := d ++ 1^|d|` for a unary word `d`, through the blank counter `c` (`run_dbl`);
* `run_forN_G`: the counter idiom on stores given by an abstract state;
* `implements_prog_seq`: a program `p ⨾ q` with `ObP P p` and `q` oblivious implements a
  deterministic IR, so that `q` may write the public tapes (the outputs go to the first tapes);
* `cnt_loop_ge'`: a lower bound on the charged time of a loop from one on its rounds.
-/

namespace SigabaNeo.IRMachines.ExpLUTTable

open Cslib SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.IRMachines
open scoped Prog

variable {k : ℕ}

/-- The digit operation writing `true` everywhere. -/
def oneAllOp : DigitOp := fun _ _ _ => (true, false)

theorem carryOp_oneAllOp_snd (w ys : List Bool) :
    (carryOp oneAllOp w ys).2 = List.replicate w.length true := by
  induction w generalizing ys with
  | nil => rfl
  | cons x xs ih => simp [carryOp, oneAllOp, ih, List.replicate_succ]

/-! ### Doubling a unary word -/

/-- `d := d ++ 1^|d|`, through the counter `c`. -/
def dbl (d c : Fin k) : Prog k := cp c d ⨾ loop c (prim (.snoc d true))

theorem run_snocLoop (c d : Fin k) (hcd : c ≠ d) (s : Store k) (n : ℕ) (hd : s d = List.replicate n true) :
    run (loop c (prim (.snoc d true))) s =
      Function.update (Function.update s c []) d (List.replicate (n + (s c).length) true) := by
  rw [run_loop_one c d _ (fun w => w ++ [true]) hcd (fun s => by rw [run_prim]; rfl)]
  congr 1
  rw [hd]
  generalize (s c).length = m
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', ih, ← Nat.add_assoc, List.replicate_succ']

theorem run_dbl (d c : Fin k) (hcd : c ≠ d) (s : Store k) (hc : s c = []) (n : ℕ)
    (hd : s d = List.replicate n true) :
    run (dbl d c) s = Function.update s d (List.replicate (2 * n) true) := by
  rw [dbl, run_seq, run_copy, run_snocLoop c d hcd _ n (by rw [Function.update_of_ne hcd.symm, hd])]
  simp only [Function.update_self, Function.update_idem, hd, List.length_replicate]
  rw [show n + n = 2 * n by ring]
  funext t
  by_cases h1 : t = d
  · subst h1; simp
  · by_cases h2 : t = c
    · subst h2; simp [h1, hc]
    · simp [h1, h2]

theorem noGrow_dbl_false (d c : Fin k) : (dbl d c).NoGrow = False := by
  simp [dbl, Prog.NoGrow, Prog.noGrowB, Prim.noGrowB]

/-! ### The counter idiom on abstract states -/

/-- `forN c t body` on stores `G a` where the body acts as `step` (the counter `c` aside). -/
theorem run_forN_G {σ : Type} (c t : Fin k) (body : Prog k) (G : σ → Store k) (step : σ → σ)
    (I : σ → Prop) (hc : ∀ a, G a c = [])
    (hstep : ∀ a w, I a → run body (Function.update (G a) c w) = Function.update (G (step a)) c w)
    (hI : ∀ a, I a → I (step a)) (a : σ) (ha : I a) :
    run (forN c t body) (G a) = G (step^[(G a t).length] a) := by
  have h := run_forN_inv c t body G step I hstep hI a ha (G a) rfl
  rw [h]
  funext i
  by_cases hi : i = c
  · subst hi; simp [hc]
  · simp [hi]

theorem iterate_inv {σ : Type} (step : σ → σ) (I : σ → Prop) (hI : ∀ a, I a → I (step a)) :
    ∀ (n : ℕ) (a : σ), I a → I (step^[n] a)
  | 0, _, h => h
  | n + 1, a, h => by rw [Function.iterate_succ_apply']; exact hI _ (iterate_inv step I hI n a h)

/-! ### Implementations: a public part, then an oblivious part -/

section IR

variable (ir : Graph.IR)

/-- **A program `p ⨾ q`**, `p` with time depending only on the lengths and the public words and
`q` oblivious, implements a deterministic IR when it maps the inputs to the outputs. -/
theorem implements_prog_seq (p q : Prog k) (hp : p.WF) (hq : q.WF) (hcp : p.CoinFree)
    (hcq : q.CoinFree) {P : Finset (Fin k)} (hP : ∀ i ∈ P, ParamOrBlank ir i.val)
    (ho : ObP P p) (hoq : q.Obl) (hrand : ∀ ps, ir.randAt ps = 0)
    (hk : ir.params.length + ir.outputs.length ≤ k)
    (hrun : ∀ ps xs, ir.Admissible ps xs →
      run (p ⨾ q) (ir.inputStore k ps xs) = ir.outputStore0 k ps (ir.meaning ps xs [])) :
    (toIR (progM (relay ir (p ⨾ q)))).Implements ir
      fun ps => exactTime (relay ir (p ⨾ q)) (canon ir k ps) := by
  refine implements_toIR _ ir _ fun ps xs hx =>
    ⟨PMF.pure (run (relay ir (p ⨾ q)) (ir.inputStore k ps xs)), ?_, ?_⟩
  · have hA := ho.agree (agree_canon ir hP hx)
    obtain ⟨hl, he⟩ := hoq.sameLens hoq rfl hA.2.1
    have hE : exactTime (p ⨾ q) (ir.inputStore k ps xs) = exactTime (p ⨾ q) (canon ir k ps) := by
      rw [exactTime_seq, exactTime_seq, hA.1, he]
    rw [← exactTime_relay_congr ir (p ⨾ q) (s := ir.inputStore k ps xs) (s' := canon ir k ps)
      hE (by simpa only [run_seq] using hl)]
    have hw : (p ⨾ q).WF := ⟨hp, hq⟩
    have hc : (p ⨾ q).CoinFree := by
      show (p.coinFreeB && q.coinFreeB) = true
      rw [Bool.and_eq_true]; exact ⟨hcp, hcq⟩
    exact exact_progM _ (wf_relay ir hw) (coinFree_relay ir hc) _
  · rw [law_of_randAt_eq_zero ir (hrand ps), PMF.pure_map, PMF.pure_map]
    congr 1
    funext i
    simp only [cut, Function.comp]
    split_ifs with hi
    · exact run_relay_agree ir hk (p ⨾ q) hx.1 _ _ (hrun ps xs hx) i hi
    · rfl

end IR

/-! ### Lower bounds on charged time -/

/-- A loop whose rounds are charged at least `R`. -/
theorem cnt_loop_ge' (M : ℕ) (i : Fin k) (body : Prog k) (s : Store k) {R : ℕ}
    (hR : ∀ j < (s i).length, R ≤ cnt M body (tailAt i ((roundStep i body)^[j] s))) :
    (s i).length * (2 * M + 4 + R) ≤ cnt M (loop i body) s := by
  simp only [cnt]
  split_ifs with h
  · simp [h]
  · have : ∑ _j ∈ Finset.range (s i).length, (2 * M + 4 + R) ≤
        ∑ j ∈ Finset.range (s i).length,
          ((2 * M + 3 + cnt M body (tailAt i ((roundStep i body)^[j] s))) + 1) :=
      Finset.sum_le_sum fun j hj => by have := hR j (Finset.mem_range.mp hj); omega
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
    omega

end SigabaNeo.IRMachines.ExpLUTTable

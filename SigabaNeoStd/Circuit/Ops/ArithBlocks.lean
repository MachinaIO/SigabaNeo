import SigabaNeoStd.Machines.ComponentMachine.Unary
import SigabaNeoStd.Circuit.Ops.Basic

/-!
# Shared facts for arithmetic machines

* `carryOp_takeOp'_eq`: `carry takeOp' i j` writes on tape `i` the first `|s i|` bits of tape `j`,
  padded with zeros: how an element of a vector word is read into a register of its width.
* `iter_of_step`: the stores of the rounds of a loop on an abstract state (`Tape.run_loop_iter`).
* `cnt_loop_bounds`: two-sided bounds on the time of a loop from bounds on its rounds;
  `iter_preserved`: the rounds of a loop leave the tapes its body never writes alone.
* `MaxGe.max`: lower bounds on the longest word combine.
* `implements_of_time`: `ComponentMachines.implements_prog` with the agreement of the exact times given
  directly, for programs whose public tapes change role midway.
-/

namespace SigabaNeo.Circuit.Ops.ArithTM

open SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines

variable {k : ℕ}

/-! ### Reading a register -/

/-- The first `n` bits of `ys`, padded with zeros. -/
def ext (n : ℕ) (ys : List Bool) : List Bool := (ys ++ List.replicate n false).take n

theorem length_ext (n : ℕ) (ys : List Bool) : (ext n ys).length = n := by
  simp [ext]

theorem take_append_replicate (n m m' : ℕ) (h : n ≤ m) (h' : n ≤ m') (ys : List Bool) :
    (ys ++ List.replicate m false).take n = (ys ++ List.replicate m' false).take n := by
  simp only [List.take_append, List.take_replicate]
  congr 2
  omega

theorem ext_nil_succ (n : ℕ) : ext (n + 1) [] = false :: ext n [] := by
  simp [ext, List.replicate_succ]

theorem ext_cons_succ (n : ℕ) (y : Bool) (ys : List Bool) :
    ext (n + 1) (y :: ys) = y :: ext n ys := by
  simp only [ext, List.cons_append, List.take_succ_cons]
  rw [take_append_replicate n (n + 1) n (by omega) le_rfl]

theorem carryOp_takeOp'_eq : ∀ (xs ys : List Bool), (carryOp takeOp' xs ys).2 = ext xs.length ys
  | [], ys => by simp [ext]
  | x :: xs, [] => by
    simp only [carryOp, takeOp', List.headD_nil, List.tail_nil, List.length_cons]
    rw [carryOp_takeOp'_eq xs [], ext_nil_succ]
  | x :: xs, y :: ys => by
    simp only [carryOp, takeOp', List.headD_cons, List.tail_cons, List.length_cons]
    rw [carryOp_takeOp'_eq xs ys, ext_cons_succ]

theorem ext_append {n : ℕ} {a : List Bool} (ha : a.length = n) (b : List Bool) :
    ext n (a ++ b) = a := by
  subst ha; simp [ext]

theorem ext_of_le {n : ℕ} {a : List Bool} (ha : n ≤ a.length) : ext n a = a.take n := by
  simp [ext, List.take_append_of_le_length ha]

theorem drop_flatMap_bitsBE (w : ℕ) : ∀ (xs : List ℕ) (a : ℕ),
    (xs.flatMap (Component.bitsBE w)).drop (a * w) = (xs.drop a).flatMap (Component.bitsBE w)
  | [], a => by simp
  | x :: xs, 0 => by simp
  | x :: xs, a + 1 => by
    rw [List.flatMap_cons, show (a + 1) * w = w + a * w by ring, ← List.drop_drop,
      List.drop_left' (Component.length_bitsBE w x), drop_flatMap_bitsBE w xs a]
    rfl

/-- The element `a` of a vector word, read into a register of width `w`. -/
theorem ext_drop_flatMap {w : ℕ} {xs : List ℕ} {a : ℕ} (ha : a < xs.length) :
    ext w ((xs.flatMap (Component.bitsBE w)).drop (a * w)) = Component.bitsBE w (xs.getD a 0) := by
  rw [drop_flatMap_bitsBE, List.drop_eq_getElem_cons ha, List.flatMap_cons,
    ext_append (Component.length_bitsBE w _), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]
  rfl

theorem hd_drop_natsToBits {xs : List ℕ} {a : ℕ} (ha : a < xs.length) :
    hd ((natsToBits xs).drop a) = (xs.getD a 0 != 0) := by
  simp [natsToBits, hd, ha, List.getD_eq_getElem?_getD]

theorem bitsVal_replicate_false : ∀ n : ℕ, bitsVal (List.replicate n false) = 0
  | 0 => rfl
  | n + 1 => by rw [List.replicate_succ, bitsVal_cons_false, bitsVal_replicate_false n]

theorem ext_nil (n : ℕ) : ext n [] = List.replicate n false := by simp [ext]

theorem bitsVal_ext_one (n : ℕ) (b : Bool) :
    bitsVal (ext (n + 1) [b]) = b.toNat * 2 ^ n := by
  rw [ext_cons_succ, ext_nil, bitsVal, bitsVal_replicate_false, List.length_replicate]
  ring

/-! ### Loops -/

/-- **The rounds of a loop on an abstract state.** -/
theorem iter_of_step {σ : Type} (i : Fin k) (body : Prog k) (G : σ → Tape.Store k) (step : σ → σ)
    (hstep : ∀ a w, run body (Function.update (G a) i w) = Function.update (G (step a)) i w) :
    ∀ (w : List Bool) (a : σ) (j : ℕ), j ≤ w.length →
      (roundStep i body)^[j] (Function.update (G a) i w) =
        Function.update (G (step^[j] a)) i (w.drop j) := by
  intro w a j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega), roundStep, Tape.tailAt,
      Function.update_self, Function.update_idem, List.tail_drop, hstep,
      Function.iterate_succ_apply']

theorem run_loop_of_step {σ : Type} (i : Fin k) (body : Prog k) (G : σ → Tape.Store k)
    (step : σ → σ)
    (hstep : ∀ a w, run body (Function.update (G a) i w) = Function.update (G (step a)) i w)
    (w : List Bool) (a : σ) :
    run (loop i body) (Function.update (G a) i w) = Function.update (G (step^[w.length] a)) i [] :=
  run_loop_iter i body G step (fun _ => True) (fun a w _ => hstep a w) (fun _ _ => trivial) w a
    trivial

/-- The rounds of a loop leave the tapes its body never writes alone. -/
theorem iter_preserved {i c : Fin k} {body : Prog k} (hc : body.CoinFree) (hp : body.Preserves c)
    (hci : c ≠ i) (s : Tape.Store k) : ∀ j, ((roundStep i body)^[j] s) c = s c
  | 0 => rfl
  | j + 1 => by
    rw [Function.iterate_succ_apply', roundStep, run_eq_of_preserves body hc hp, Tape.tailAt,
      Function.update_of_ne hci, iter_preserved hc hp hci s j]

theorem tailAt_iter_preserved {i c : Fin k} {body : Prog k} (hc : body.CoinFree)
    (hp : body.Preserves c) (hci : c ≠ i) (s : Tape.Store k) (j : ℕ) :
    (tailAt i ((roundStep i body)^[j] s)) c = s c := by
  rw [Tape.tailAt, Function.update_of_ne hci, iter_preserved hc hp hci]

/-- **Two-sided bounds on a loop** from bounds on its rounds. -/
theorem cnt_loop_bounds (M : ℕ) (i : Fin k) (body : Prog k) (s : Tape.Store k) {lo hi : ℕ}
    (h : ∀ j < (s i).length, lo ≤ cnt M body (tailAt i ((roundStep i body)^[j] s)) ∧
      cnt M body (tailAt i ((roundStep i body)^[j] s)) ≤ hi) :
    (s i).length * (2 * M + 4 + lo) ≤ cnt M (loop i body) s ∧
      cnt M (loop i body) s ≤ 2 + (s i).length * (2 * M + 4 + hi) := by
  simp only [cnt]
  split_ifs with hs
  · simp [hs]
  · constructor
    · have : ∑ _j ∈ Finset.range (s i).length, (2 * M + 4 + lo) ≤
          ∑ j ∈ Finset.range (s i).length,
            ((2 * M + 3 + cnt M body (tailAt i ((roundStep i body)^[j] s))) + 1) :=
        Finset.sum_le_sum fun j hj => by have := (h j (Finset.mem_range.mp hj)).1; omega
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
      omega
    · have : ∑ j ∈ Finset.range (s i).length,
            ((2 * M + 3 + cnt M body (tailAt i ((roundStep i body)^[j] s))) + 1) ≤
          ∑ j ∈ Finset.range (s i).length, (2 * M + 4 + hi) :=
        Finset.sum_le_sum fun j hj => by have := (h j (Finset.mem_range.mp hj)).2; omega
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
      omega

/-- A loop whose body costs the same on every store. -/
theorem cnt_loop_uniform (M : ℕ) (i : Fin k) (body : Prog k) (s : Tape.Store k) {R : ℕ}
    (h : ∀ t, cnt M body t = R) :
    (s i).length * (2 * M + 4 + R) ≤ cnt M (loop i body) s ∧
      cnt M (loop i body) s ≤ 2 + (s i).length * (2 * M + 4 + R) :=
  cnt_loop_bounds M i body s fun _ _ => ⟨(h _).ge, (h _).le⟩

/-! ### Lower bounds on the longest word -/

theorem MaxGe.max {a b : ℕ} : ∀ {p : Prog k} {s : Tape.Store k}, MaxGe a p s → MaxGe b p s →
    MaxGe (Max.max a b) p s
  | .prim _, _, h₁, h₂ => max_le h₁ h₂
  | .coin _, _, h₁, h₂ => max_le h₁ h₂
  | .seq _ _, _, h₁, h₂ => ⟨MaxGe.max h₁.1 h₂.1, MaxGe.max h₁.2 h₂.2⟩
  | .ifBlank i _ _, s, h₁, h₂ => by
    simp only [MaxGe] at h₁ h₂ ⊢; split_ifs at h₁ h₂ ⊢ <;> exact MaxGe.max h₁ h₂
  | .ifBit i _ _, s, h₁, h₂ => by
    simp only [MaxGe] at h₁ h₂ ⊢; split_ifs at h₁ h₂ ⊢ <;> exact MaxGe.max h₁ h₂
  | .loop _ _, _, h₁, h₂ => fun j hj =>
    ⟨max_le (h₁ j hj).1 (h₂ j hj).1, MaxGe.max (h₁ j hj).2 (h₂ j hj).2⟩

theorem maxGe_zero : ∀ (p : Prog k) (s : Tape.Store k), MaxGe 0 p s
  | .prim _, _ => Nat.zero_le _
  | .coin _, _ => Nat.zero_le _
  | .seq p q, s => ⟨maxGe_zero p s, maxGe_zero q _⟩
  | .ifBlank i p q, s => by simp only [MaxGe]; split_ifs <;> exact maxGe_zero _ s
  | .ifBit i p q, s => by simp only [MaxGe]; split_ifs <;> exact maxGe_zero _ s
  | .loop _ body, _ => fun _ _ => ⟨Nat.zero_le _, maxGe_zero body _⟩

/-- The longest of several preserved words bounds every intermediate store from below. -/
theorem maxGe_of_preserves_list {p : Prog k} (hc : p.CoinFree) (s : Tape.Store k) :
    ∀ (cs : List (Fin k)), (∀ c ∈ cs, p.Preserves c) →
      MaxGe (cs.foldr (fun c m => Max.max (s c).length m) 0) p s
  | [], _ => maxGe_zero p s
  | c :: cs, h => MaxGe.max (maxGe_of_preserves p hc (h c (by simp)) s)
      (maxGe_of_preserves_list hc s cs fun c hc => h c (List.mem_cons_of_mem _ hc))

/-! ### Implementations with the time agreement given directly -/

theorem implements_of_time (component : Component) (p : Prog k) (hp : p.WF) (hc : p.CoinFree)
    (ht : ∀ ps xs, component.Admissible ps xs →
      exactTime p (component.inputStore k ps xs) = exactTime p (canon component k ps) ∧
        SameLens (run p (component.inputStore k ps xs)) (run p (canon component k ps)))
    (hrand : ∀ ps, component.randAt ps = 0)
    (hk : component.params.length + component.outputs.length ≤ k)
    (hrun : ∀ ps xs, component.Admissible ps xs →
      run p (component.inputStore k ps xs) = component.outputStore0 k ps (component.meaning ps xs [])) :
    (toComponent (progM (relay component p))).Implements component fun ps => exactTime (relay component p) (canon component k ps) := by
  refine implements_toComponent _ component _ fun ps xs hx =>
    ⟨PMF.pure (run (relay component p) (component.inputStore k ps xs)), ?_, ?_⟩
  · rw [← exactTime_relay_congr component p (ht ps xs hx).1 (ht ps xs hx).2]
    exact exact_progM _ (wf_relay component hp) (coinFree_relay component hc) _
  · rw [ComponentMachines.law_of_randAt_eq_zero component (hrand ps), PMF.pure_map, PMF.pure_map]
    congr 1
    funext i
    simp only [cut, Function.comp]
    split_ifs with hi
    · exact run_relay_agree component hk p hx.1 _ _ (hrun ps xs hx) i hi
    · rfl

/-- A program in two parts with public tapes `P` in the first and `P' ⊆ P` in the second. -/
theorem time_seq_of_obp {P P' : Finset (Fin k)} {p q : Prog k} (hp : ObP P p) (hq : ObP P' q)
    (hPP : P' ⊆ P) {s s' : Tape.Store k} (hs : Agree P s s') :
    exactTime (seq p q) s = exactTime (seq p q) s' := by
  obtain ⟨e₁, a₁⟩ := hp.agree hs
  have a₂ : Agree P' (run p s) (run p s') := ⟨a₁.1, fun i hi => a₁.2 i (hPP hi)⟩
  simp only [exactTime, e₁, (hq.agree a₂).1]

/-- `time_seq_of_obp`, with the word lengths of the final stores. -/
theorem time_lens_seq_of_obp {P P' : Finset (Fin k)} {p q : Prog k} (hp : ObP P p)
    (hq : ObP P' q) (hPP : P' ⊆ P) {s s' : Tape.Store k} (hs : Agree P s s') :
    exactTime (seq p q) s = exactTime (seq p q) s' ∧ SameLens (run (seq p q) s) (run (seq p q) s') := by
  refine ⟨time_seq_of_obp hp hq hPP hs, ?_⟩
  obtain ⟨_, a₁⟩ := hp.agree hs
  have a₂ : Agree P' (run p s) (run p s') := ⟨a₁.1, fun i hi => a₁.2 i (hPP hi)⟩
  exact (hq.agree a₂).2.1

end SigabaNeo.Circuit.Ops.ArithTM

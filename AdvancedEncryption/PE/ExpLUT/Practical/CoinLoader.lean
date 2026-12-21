import PE.ExpLUT.Practical.PracticalStages
import SigabaNeoStd.Machines.Prog.FamilyCost

/-!
The first m physical transitions store the logical coins in order on one
work tape. Two counters of m+1 states suffice to write and rewind. The
deterministic program starts with its input head untouched and the coin
head at cell zero. Its state count and clock add to the loader's costs.
-/
namespace AdvancedEncryption.ExpLUT.Practical.CoinLoader
open SigabaNeo Cslib Cslib.Probability Turing Turing.MultiTapeMachine
noncomputable section
set_option maxHeartbeats 1200000

variable {k n : ℕ} (M : MultiTapeTM k Bool (Fin n)) (j : Fin k)

private abbrev Control (m n : ℕ) := Fin (m+1) ⊕ Fin (m+1) ⊕ Fin n
private abbrev Index (m n : ℕ) := Fin (Nat.card (Control m n))
private def code {m n : ℕ} : Control m n ≃ Index m n := Finite.equivFin _

private def write {m : ℕ} (q : Control m n) (d : SignType) (b : Option Bool) :
    Turing.Action k Bool (Index m n) :=
  ⟨0, fun t => if t = j then (b.map some, d) else (none,0), none, some (code q)⟩

private def body {m : ℕ} (q : Fin n) : Index m n := code (.inr (.inr q))

private def action {m : ℕ} (q : Control m n) (a : Option Bool)
    (w : Fin k → Option Bool) (b : Bool) : Turing.Action k Bool (Index m n) :=
  match q with
  | .inl r =>
    if h : r.val = 0 then write j (.inr (.inl (Fin.last m))) 0 none
    else write j (.inl ⟨r.val-1, by omega⟩) 1 (some b)
  | .inr (.inl r) =>
    if h : r.val = 0 then write j (.inr (.inr M.q₀)) 0 none
    else write j (.inr (.inl ⟨r.val-1, by omega⟩)) (-1) none
  | .inr (.inr s) =>
    let u := M.tr s a w
    ⟨u.inputTape, u.workTapes, u.output, u.state.map body⟩

private def table (m : ℕ) : MultiTapePTM k Bool (Index m n) (Fin 0) where
  initial := code (.inl (Fin.last m))
  tr q a w _ b := .step (action M j (code.symm q) a w b) Fin.elim0 Fin.elim0

def machine (m t : ℕ) : Machine :=
  ⟨k, Nat.card (Control m n), table M j m, m + (m + 2 + t)⟩

theorem deterministic (t : ℕ) : (machine M j 0 t).Deterministic := by
  intro q a w r
  simp only [machine, table]
  cases (code (m := 0) (n := n)).symm q with
  | inl v => simp [action]
  | inr v => cases v <;> rfl

theorem states (m t : ℕ) : (machine M j m t).states = 2*(m+1)+n := by
  simp only [machine, Control, Nat.card_sum, Nat.card_fin]
  omega

theorem description (m t : ℕ) :
    (machine M j m t).descLen ≤ 6 * (2*(m+1)+n) * 3^k * (4 + 4*k + (2*(m+1)+n)) := by
  rw [Machine.descLen, states, pow_zero, mul_one]
  change 6 * _ * 3^k * Machine.entryBits k _ 0 ≤ _
  apply Nat.mul_le_mul_left
  simp only [Machine.entryBits, Nat.size_zero, mul_zero, add_zero]
  exact Nat.add_le_add_left (Nat.size_le.mpr Nat.lt_two_pow_self) _

theorem clock (m t : ℕ) : (machine M j m t).time = m + (m+2+t) := rfl

/-- The body receives exactly one populated work tape. -/
def loaded (x c : List Bool) : Cfg k Bool (Fin n) x :=
  ⟨some M.q₀, ⟨1, by omega⟩, fun i => if i = j then tapeOfList c else fun _ => none,
    fun _ => 0, []⟩

variable {m : ℕ} {x : List Bool}

private abbrev State (k m n : ℕ) (x : List Bool) := Config k Bool (Index m n) (Fin 0) x

private def play (w : List Bool) (z : State k m n x) :=
  (table M j m).runConfigFromCoins (spec := unifSpec) (fun q => q.elim0) w z

private theorem step (z : State k m n x) (q : Control m n)
    (hz : z.tapes.state = some (code q)) (b : Bool) (w : List Bool) :
    play M j (b :: w) z = play M j w (z.step
      (action M j q z.tapes.inputSymbol z.tapes.workTapeSymbols b) Fin.elim0 Fin.elim0) := by
  unfold play
  rw [MultiTapePTM.runConfigFromCoins_cons]
  simp only [MultiTapePTM.runConfigFrom, MultiTapeMachine.runConfigFrom, hz,
    map_pure, pure_bind, table, Equiv.symm_apply_apply]

private def cfg (x : List Bool) (q : Control m n) (w : List Bool) (h : ℤ) : State k m n x :=
  ⟨⟨some (code q), ⟨1, by omega⟩, fun i => if i = j then tapeOfList w else fun _ => none,
    fun i => if i = j then h else 0, []⟩, Fin.elim0⟩

private theorem advance (q q' : Control m n) (w w' : List Bool) (h : ℤ)
    (d : SignType) (b : Option Bool)
    (hw : (match b with
      | none => tapeOfList w
      | some a => Function.update (tapeOfList w) h (some a)) = tapeOfList w') :
    (cfg j x q w h).step (write j q' d b) Fin.elim0 Fin.elim0 =
      cfg j x q' w' (h+d) := by
  refine Config.ext ?_ (funext fun a => a.elim0)
  refine Cfg.ext rfl (by simp [Config.step, Turing.Action.apply, cfg, write]) ?_ ?_ rfl
  · funext i
    by_cases hi : i = j
    · subst i
      cases b <;> simpa [Config.step, Turing.Action.apply, cfg, write] using hw
    · simp [Config.step, Turing.Action.apply, cfg, write, hi]
  · funext i
    by_cases hi : i = j <;> simp [Config.step, Turing.Action.apply, cfg, write, hi]

private def lift (m : ℕ) (z : Cfg k Bool (Fin n) x) : State k m n x :=
  ⟨z.mapState (Option.map body), Fin.elim0⟩

private theorem execute (z : Cfg k Bool (Fin n) x) (w : List Bool) :
    play M j w (lift m z) = pure (lift m (M.runFrom z w.length)) := by
  induction w generalizing z with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons, MultiTapeTM.runFrom, Function.iterate_succ_apply]
    have hstep : play M j (b::w) (lift m z) = play M j w (lift m (M.step z)) := by
      cases hz : z.state with
      | none =>
        rw [MultiTapeTM.step_of_halt hz]
        unfold play
        rw [MultiTapePTM.runConfigFromCoins_halted _ _ _ _ (by simp [lift, Cfg.mapState, hz]),
          MultiTapePTM.runConfigFromCoins_halted _ _ _ _ (by simp [lift, Cfg.mapState, hz])]
      | some q =>
        rw [step M j _ (.inr (.inr q)) (by simp [lift, Cfg.mapState, hz, body]),
          MultiTapeTM.step_of_state hz]
        apply congrArg (play M j w)
        exact Config.ext rfl (funext fun a => a.elim0)
    exact hstep.trans (ih _)

private theorem rewind (c : List Bool) (r : ℕ) (hr : r ≤ m) (w : List Bool)
    (hw : r + 1 ≤ w.length) :
    play M j w (cfg j x (.inr (.inl (⟨r, Nat.lt_succ_of_le hr⟩ : Fin (m+1)))) c r) =
      pure (lift m (M.runFrom (loaded M j x c) (w.length - (r+1)))) := by
  induction r generalizing w with
  | zero =>
    cases w with
    | nil => simp at hw
    | cons b w =>
      rw [step M j _ _ rfl]
      simp only [action, ↓reduceDIte, Nat.cast_zero]
      rw [advance j _ _ c c 0 0 none rfl]
      have e : cfg (m := m) j x (.inr (.inr M.q₀)) c (0 + ((0 : SignType) : ℤ)) =
          lift m (loaded M j x c) := by
        simp [cfg, lift, loaded, Cfg.mapState, body]
      rw [e, execute, List.length_cons, Nat.add_sub_cancel]
  | succ r ih =>
    cases w with
    | nil => simp at hw
    | cons b w =>
      rw [step M j _ _ rfl]
      simp only [action, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
      rw [advance j _ _ c c _ (-1) none rfl]
      have he : ((r+1 : ℕ) : ℤ) + ((-1 : SignType) : ℤ) = r := by simp
      rw [he]
      conv_rhs => rw [List.length_cons, Nat.add_sub_add_right]
      exact ih (by omega) w (by simp only [List.length_cons] at hw; omega)

private theorem collect (front rest pad : List Bool) (hr : front.length + rest.length = m)
    (hp : m+2 ≤ pad.length) :
    play M j (rest ++ pad) (cfg j x (.inl (⟨rest.length, by omega⟩ : Fin (m+1)))
      front front.length) =
      pure (lift m (M.runFrom (loaded M j x (front ++ rest)) (pad.length - (m+2)))) := by
  induction rest generalizing front with
  | nil =>
    cases pad with
    | nil => simp at hp
    | cons b w =>
      simp only [List.nil_append, List.append_nil, List.length_nil, List.length_cons] at *
      rw [step M j _ _ rfl]
      simp only [action, ↓reduceDIte]
      rw [advance j _ _ front front _ 0 none rfl]
      simp only [SignType.coe_zero, add_zero, Nat.add_sub_add_right]
      have h := rewind (x := x) M j front m (le_refl m) w (by omega)
      simp at hr
      rw [hr]
      exact h
  | cons b rest ih =>
    rw [List.cons_append, step M j _ _ rfl]
    simp only [action, List.length_cons, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
    rw [advance j _ _ front (front ++ [b]) front.length 1 (some b)
      (tapeOfList_append_single _ _).symm]
    simpa only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one,
      SignType.coe_one, List.append_assoc, List.singleton_append] using
      ih (front ++ [b]) (by simp only [List.length_append, List.length_nil, List.length_cons] at *; omega)

/-- Physical replay of the compiled machine, including the actual halt flag. -/
theorem replay (t : ℕ) (x c pad : List Bool) (hc : c.length = m)
    (hp : pad.length = m + 2 + t) :
    FiniteTM.replay (machine M j m t) x (c ++ pad) =
      pure ((M.runFrom (loaded M j x c) t).state.isNone,
        (M.runFrom (loaded M j x c) t).output) := by
  have hinit : (table M j m).initialConfig x =
      cfg j x (.inl (Fin.last m)) [] 0 := by
    refine Config.ext ?_ (funext fun a => a.elim0)
    refine Cfg.ext rfl rfl ?_ ?_ rfl
    · simp [cfg, tapeOfList_nil, MultiTapeMachine.initialConfig, Cfg.init]
    · simp [cfg, MultiTapeMachine.initialConfig, Cfg.init]
  have h := collect (m := m) (x := x) M j [] c pad (by simp [hc]) (by omega)
  simp only [List.length_nil, Nat.cast_zero, List.nil_append,
    show pad.length - (m+2) = t by omega] at h
  have hq : (⟨c.length, by omega⟩ : Fin (m+1)) = Fin.last m := Fin.ext hc
  rw [hq, ← hinit] at h
  unfold FiniteTM.replay machine
  dsimp only
  unfold play at h
  rw [h, map_pure]
  simp [lift, Cfg.mapState]

/-- A deterministic saved-tape evaluator. The only program-specific
obligation is the deterministic run from the populated coin tape. -/
structure Program (s : Stage) where
  tapes : ℕ
  states : ℕ
  tm : MultiTapeTM tapes Bool (Fin states)
  coin : Fin tapes
  time : ℕ
  correct : ∀ (x c : List Bool), x.length ≤ s.inputBound → c.length = s.coinCount →
    let z := tm.runFrom (loaded tm coin x c) time
    z.state = none ∧ z.output = s.eval x c

namespace Program
variable {s : Stage} (P : Program s)

def compile := machine P.tm P.coin s.coinCount P.time

theorem deterministic (h : s.coinCount = 0) : P.compile.Deterministic := by
  rw [compile, h]
  exact CoinLoader.deterministic P.tm P.coin P.time

theorem fixed (x c pad : List Bool) (hx : x.length ≤ s.inputBound)
    (hc : c.length = s.coinCount) (hp : pad.length = s.coinCount + 2 + P.time) :
    FiniteTM.replay P.compile x (c ++ pad) = pure (true, s.eval x c) := by
  rw [compile, replay _ _ _ _ _ _ hc hp, (P.correct x c hx hc).1, (P.correct x c hx hc).2]
  rfl

theorem run (x : List Bool) (hx : x.length ≤ s.inputBound) : P.compile.run x = s.law x := by
  have ht : P.compile.time = s.coinCount + (s.coinCount + 2 + P.time) := rfl
  have hm : s.coinCount ≤ P.compile.time := by omega
  rw [FiniteTM.run_replay, Stage.law, ← BitString.uniformList_take hm, PMF.map_comp]
  apply PMF.bind_congr_on_support
  intro tape hw
  have hl : tape.length = P.compile.time := BitString.length_of_mem_support_uniformList hw
  have he := P.fixed x (tape.take s.coinCount) (tape.drop s.coinCount) hx
    (by simp [hl,hm]) (by rw [List.length_drop]; omega)
  rw [List.take_append_drop] at he
  rw [he, ProbComp.eval_pure, PMF.pure_map]
  rfl

theorem polynomial {stage : ℕ → Stage} (program : ∀ i, Program (stage i))
    {a b d K : ℕ} (hk : ∀ i, (program i).tapes = K)
    (ht : PolyCost (fun i => (program i).time) a)
    (hs : PolyCost (fun i => (program i).states) b)
    (hm : PolyCost (fun i => (stage i).coinCount) d) :
    PolyCost (fun i => (program i).compile.cost) (max (max d a) (max d b + max d b)) := by
  apply Machine.polyCost (k := K) hk
  · simpa only [compile, clock, Nat.max_zero, max_assoc, max_self, max_left_comm, max_comm] using
      hm.add ((hm.add (PolyCost.const 2)).add ht)
  · simp only [compile, CoinLoader.states]
    simpa only [Nat.max_zero, Nat.zero_add] using
      ((PolyCost.const 2).mul (hm.add (PolyCost.const 1))).add hs

end Program
end
end AdvancedEncryption.ExpLUT.Practical.CoinLoader

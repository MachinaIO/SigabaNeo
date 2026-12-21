import PE.ExpLUT.Practical.LoadedStages

/-! A fixed-address Boolean program compiler for saved-tape stages.
A gate reads a single cell, one input symbol and the accumulator. It may
advance the input, update the cell and emit a bit. Addresses are compiled
to head movements. No state stores a word, vector or gate history. -/

namespace AdvancedEncryption.ExpLUT.Practical.CoinLoader.Gates
open SigabaNeo Cslib Cslib.Probability Turing
noncomputable section

structure Result where
  acc : Bool
  consume : Bool := false
  write : Option (Option Bool) := none
  emit : Option Bool := none

abbrev Op := Bool → Option Bool → Option Bool → Result

structure Gate (n : ℕ) where
  address : Fin n
  op : Op

structure Store where
  cursor : ℕ := 0
  mem : ℤ → Option Bool
  acc : Bool := false
  out : List Bool := []

variable {n : ℕ} (x : List Bool)

def update (s : Store) (i : ℤ) (a : Result) : Store :=
  ⟨s.cursor + a.consume.toNat,
    match a.write with
    | none => s.mem
    | some b => Function.update s.mem i b,
    a.acc, s.out ++ a.emit.toList⟩

def evalGate (s : Store) (g : Gate n) : Store :=
  update s g.address.val (g.op s.acc x[s.cursor]? (s.mem g.address.val))

def eval (gs : List (Gate n)) (coins : List Bool) :=
  (gs.foldl (evalGate x) { mem := tapeOfList coins }).out

private inductive Instr where
  | move (d : SignType)
  | act (op : Op)

private def expand (g : Gate n) : List Instr :=
  List.replicate g.address.val (.move 1) ++
    [.act g.op] ++ List.replicate g.address.val (.move (-1))

private def execute (z : Store × ℤ) : Instr → Store × ℤ
  | .move d => (z.1, z.2 + d)
  | .act f => (update z.1 z.2 (f z.1.acc x[z.1.cursor]? (z.1.mem z.2)), z.2)

private theorem travel (s : Store) (h : ℤ) (d : SignType) (k : ℕ) :
    (List.replicate k (.move d)).foldl (execute x) (s,h) = (s,h + k * (d : ℤ)) := by
  induction k generalizing h with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.foldl_cons, execute, ih]
    push_cast
    congr 1
    ring

private theorem simulate (gs : List (Gate n)) (s : Store) :
    (gs.flatMap expand).foldl (execute x) (s,0) = (gs.foldl (evalGate x) s, 0) := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih =>
    rw [List.flatMap_cons, List.foldl_append, expand, List.foldl_append, List.foldl_append,
      travel, List.foldl_cons, List.foldl_nil, execute, travel]
    simpa [SignType.cast, evalGate] using ih (evalGate x s g)

private theorem size (gs : List (Gate n)) :
    (gs.flatMap expand).length ≤ gs.length * (2*n+1) := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.flatMap_cons, List.length_append, expand, List.length_replicate,
      List.length_cons, List.length_nil]
    rw [Nat.succ_mul]
    omega

private abbrev Index (l : List Instr) := Fin ((l.length+1)*2)

private def code (l : List Instr) (pc : ℕ) (b : Bool) : Index l :=
  finProdFinEquiv (⟨min pc l.length, by omega⟩, ⟨b.toNat, by cases b <;> decide⟩)

private def transition (l : List Instr) (q : Index l) (a : Option Bool)
    (w : Fin 1 → Option Bool) : Turing.Action 1 Bool (Index l) :=
  let t := (finProdFinEquiv (m := l.length+1) (n := 2)).symm q
  let pc := t.1.val
  let b := decide (t.2.val = 1)
  match l[pc]? with
  | none => ⟨0, fun _ => (none, 0), none, none⟩
  | some (.move d) => ⟨0, fun _ => (none, d), none, some (code l (pc+1) b)⟩
  | some (.act f) =>
    let r := f b a (w 0)
    ⟨if r.consume then 1 else 0, fun _ => (r.write, 0), r.emit, some (code l (pc+1) r.acc)⟩

private def tm (l : List Instr) : MultiTapeTM 1 Bool (Index l) :=
  MultiTapeTM.ofTr (code l 0 false) (transition l)

private def pos (k : ℕ) : Fin (x.length + 2) := ⟨min k x.length + 1, by omega⟩

private def cfg (l : List Instr) (pc : ℕ) (z : Store × ℤ) : Cfg 1 Bool (Index l) x :=
  ⟨some (code l pc z.1.acc), pos x z.1.cursor, fun _ => z.1.mem, fun _ => z.2, z.1.out⟩

private theorem input (l : List Instr) (pc : ℕ) (z : Store × ℤ) :
    (cfg x l pc z).inputSymbol = x[z.1.cursor]? := by
  by_cases h : z.1.cursor < x.length
  · rw [List.getElem?_eq_getElem h]
    exact inputSymbolInner _ (by simp [cfg, pos, min_eq_left h.le, Nat.add_comm]) h
  · rw [List.getElem?_eq_none (by omega)]
    exact inputSymbol_eq_none_of_boundary (Or.inr (by simp [cfg, pos, min_eq_right (by omega :
      x.length ≤ z.1.cursor)]))

private theorem next (k : ℕ) (b : Bool) :
    moveInputPos (pos x k) (if b then 1 else 0) = pos x (k + b.toNat) := by
  cases b
  · simp
  · apply Fin.ext
    have h := val_moveInputPos_eq (pos x k) 1
    simp [pos, SignType.cast] at h ⊢
    omega

private theorem step {l : List Instr} {pc : ℕ} {i : Instr} (z : Store × ℤ)
    (hi : l[pc]? = some i) :
    (tm l).step (cfg x l pc z) = cfg x l (pc+1) (execute x z i) := by
  have hp : pc < l.length := List.getElem?_eq_some_iff.mp hi |>.choose
  have hb (b : Bool) : decide (b.toNat = 1) = b := by cases b <;> rfl
  rw [MultiTapeTM.step_of_state rfl, input, tm, MultiTapeTM.tr_ofTr]
  simp only [transition, code, Equiv.symm_apply_apply, min_eq_left hp.le, hb, hi]
  cases i with
  | move d =>
    refine Cfg.ext rfl ?_ rfl rfl ?_
    · exact moveInputPos_zero _
    · simp [Turing.Action.apply, execute, cfg]
  | act f =>
    refine Cfg.ext rfl ?_ ?_ ?_ rfl
    · exact next x _ (f z.1.acc x[z.1.cursor]? (z.1.mem z.2)).consume
    · funext j
      simp [Turing.Action.apply, execute, cfg, Cfg.workTapeSymbols, update]
      cases (f z.1.acc x[z.1.cursor]? (z.1.mem z.2)).write <;> rfl
    · funext j
      simp [Turing.Action.apply, execute, cfg]

private theorem run (l front rest : List Instr) (z : Store × ℤ) (hl : front ++ rest = l) :
    let q := (tm l).runFrom (cfg x l front.length z) (rest.length+1)
    q.state = none ∧ q.output = (rest.foldl (execute x) z).1.out := by
  induction rest generalizing z front with
  | nil =>
    rw [List.append_nil] at hl
    subst l
    simp only [List.length_nil, zero_add, MultiTapeTM.runFrom, Function.iterate_one,
      List.foldl_nil]
    rw [MultiTapeTM.step_of_state rfl, tm, MultiTapeTM.tr_ofTr]
    simp [transition, code, Turing.Action.apply, cfg]
  | cons i rest ih =>
    have h : l[front.length]? = some i := by rw [← hl]; simp
    have e := ih (front ++ [i]) (execute x z i) (by simpa using hl)
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at e
    simp only [List.length_cons, List.foldl_cons, MultiTapeTM.runFrom,
      Function.iterate_succ_apply (n := rest.length+1), step x z h]
    exact e

variable {s : Stage}

/-- Only a Boolean circuit identity is required from the stage author.
The table, halting proof and actual saved-tape simulation are generated. -/
structure Circuit (s : Stage) where
  cells : ℕ
  gates : List (Gate cells)
  computes : ∀ x c : List Bool, x.length ≤ s.inputBound → c.length = s.coinCount →
    eval x gates c = s.eval x c

def program (C : Circuit s) : Program s where
  tapes := 1
  states := ((C.gates.flatMap expand).length + 1)*2
  tm := tm (C.gates.flatMap expand)
  coin := 0
  time := (C.gates.flatMap expand).length + 1
  correct x c hx hc := by
    let l := C.gates.flatMap expand
    have init : loaded (tm l) 0 x c = cfg x l 0 ({ mem := tapeOfList c }, 0) := by
      refine Cfg.ext rfl (by simp [loaded, cfg, pos]) ?_ rfl rfl
      funext i
      simp [loaded, cfg, Subsingleton.elim i (0 : Fin 1)]
    have h := run x l [] l ({ mem := tapeOfList c }, 0) rfl
    simp only [List.length_nil, ← init] at h
    unfold l at h
    rw [simulate] at h
    rw [← C.computes x c hx hc]
    exact h

def bound (C : Circuit s) := C.gates.length * (2*C.cells+1) + 1

theorem resources (C : Circuit s) :
    (program C).compile.time ≤ s.coinCount + (s.coinCount + 2 + bound C) ∧
    (program C).compile.states ≤ 2*(s.coinCount+1) + bound C * 2 ∧
    (program C).compile.descLen ≤
      6 * (2*(s.coinCount+1) + bound C * 2) * 3 *
        (8 + (2*(s.coinCount+1) + bound C * 2)) := by
  have ht : (program C).time ≤ bound C := Nat.add_le_add_right (size C.gates) _
  have hs : (program C).states ≤ bound C * 2 := Nat.mul_le_mul_right 2 ht
  rw [Program.compile, clock, states]
  refine ⟨by omega, by omega, (description _ _ _ _).trans ?_⟩
  change 6 * _ * 3^1 * (4 + 4*1 + _) ≤ _
  rw [pow_one]
  gcongr

theorem polynomial {stage : ℕ → Stage} (C : ∀ i, Circuit (stage i)) {a b d : ℕ}
    (hg : PolyCost (fun i => (C i).gates.length) a)
    (hc : PolyCost (fun i => (C i).cells) b)
    (hm : PolyCost (fun i => (stage i).coinCount) d) :
    PolyCost (fun i => (program (C i)).compile.cost)
      (max (max d (a+b)) (max d (a+b) + max d (a+b))) := by
  have hb : PolyCost (fun i => bound (C i)) (a+b) := by
    simpa only [bound, Nat.zero_add, Nat.max_zero] using
      (hg.mul (((PolyCost.const 2).mul hc).add (PolyCost.const 1))).add (PolyCost.const 1)
  have ht : PolyCost (fun i => (program (C i)).time) (a+b) :=
    hb.mono fun i => Nat.add_le_add_right (size (C i).gates) _
  exact Program.polynomial (fun i => program (C i)) (K := 1) (fun _ => rfl)
    ht (ht.mul (PolyCost.const 2)) hm

/-- Fixed-address projection used by the sampler to take a slot of the
logical coin tape. Blank cells do not generate output. -/
def emit (a : Fin n) : Gate n := ⟨a, fun acc _ bit => { acc, emit := bit }⟩

private theorem emit_list (is : List (Fin n)) (s : Store) :
    ((is.map emit).foldl (evalGate x) s).out =
      s.out ++ is.filterMap (fun i => s.mem i.val) := by
  induction is generalizing s with
  | nil => simp
  | cons i is ih =>
    rw [List.map_cons, List.foldl_cons, ih]
    simp only [evalGate, emit, update, List.filterMap_cons, List.append_assoc]
    cases s.mem i.val <;> rfl

def slotGates (start count : ℕ) : List (Gate (start+count)) :=
  (List.ofFn fun i : Fin count => (⟨start + i.val, by omega⟩ : Fin (start+count))).map emit

theorem slot_eval (start count : ℕ) (c : List Bool) :
    eval x (slotGates start count) c = FinitePE.slot c start count := by
  rw [eval, slotGates, emit_list]
  simp only [List.nil_append, tapeOfList_ofNat, FinitePE.slot]
  induction count generalizing start with
  | zero => simp
  | succ count ih =>
    rw [List.ofFn_succ, List.filterMap_cons]
    simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ]
    have tail := ih (start+1)
    simp only [List.ofFn_eq_map, List.filterMap_map, Function.comp_def,
      Nat.add_assoc, Nat.add_comm 1] at tail ⊢
    rw [tail]
    by_cases h : start < c.length
    · rw [List.getElem?_eq_getElem h, List.drop_eq_getElem_cons h]
      rfl
    · rw [List.getElem?_eq_none (by omega), List.drop_eq_nil_of_le (by omega : c.length ≤ start),
        List.drop_eq_nil_of_le (by omega : c.length ≤ start + 1)]
      simp

def slotStage (m start count : ℕ) : Stage where
  inputBound := 0
  coinCount := m
  outputBound := count
  eval _ c := FinitePE.slot c start count
  bounded _ _ := List.length_take_le _ _

def slotCircuit (m start count : ℕ) : Circuit (slotStage m start count) :=
  ⟨_, slotGates start count, fun x c _ _ => slot_eval x start count c⟩

/-- The physical machine exposes exactly the selected slot, including
when the allocated coin tape is longer than the end of this slot. -/
theorem slot_law (m start count : ℕ) (h : start + count ≤ m) :
    (program (slotCircuit m start count)).compile.run [] = BitString.uniformList count := by
  rw [Program.run _ _ (by exact le_rfl)]
  change (BitString.uniformList m).map (fun c => FinitePE.slot c start count) = _
  rw [show m = start + (m-start) by omega, BitString.uniformList_add, PMF.map_bind]
  refine Eq.trans ?_ (PMF.bind_const (BitString.uniformList start) (BitString.uniformList count))
  apply PMF.bind_congr_on_support
  intro a ha
  have hl := BitString.length_of_mem_support_uniformList ha
  rw [PMF.map_comp]
  simpa [FinitePE.slot, Function.comp_def, ← hl] using
    (BitString.uniformList_take (show count ≤ m-start by omega))

/-- Applying the scalar sampler as postprocessing of a physically loaded
slot has the exact capped law, including the abort event. -/
theorem sample_slot (m start : ℕ) (h : start + FiniteSampler.width ≤ m)
    (t : BlockSampler.Table) :
    ((program (slotCircuit m start FiniteSampler.width)).compile.run []).map
      (FiniteSampler.sample t) = BlockSampler.draw t := by
  rw [slot_law _ _ _ h, FiniteSampler.sample_law]

/-- A circuit for each of the encoded calls compiles directly to the joint
replay, PMF and device interface in LoadedStages. -/
def programs {p : Params} {C : Core p} (a : Circuit C.setup) (k : Circuit C.keyGen)
    (e : Circuit C.enc) (d : Circuit C.dec) : Programs C :=
  ⟨program a, program k, program e, program d⟩

end
end AdvancedEncryption.ExpLUT.Practical.CoinLoader.Gates

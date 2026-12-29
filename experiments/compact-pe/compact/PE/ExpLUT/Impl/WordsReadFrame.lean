import PE.ExpLUT.Impl.WordsFrame
import PE.ExpLUT.Impl.WordsField
import PE.ExpLUT.RunStepParse

/-!
An exact-width framed word on three tapes. The parameter tape is idle. The
forward pass reads a marker before each payload bit. A pending marker at
end of tape must be zero. The return pass erases the source while rewinding
both heads, then writes the validity flag at the source origin.
-/

namespace AdvancedCryptography.ExpLUT.Arch.FrameRead
open Cslib Turing SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.ComponentMachines

inductive Phase where
  | mark (ok : Bool)
  | data (ok pending : Bool)
  | eraseMark (ok : Bool)
  | eraseData (ok : Bool)
  | finish (ok : Bool)
  deriving Fintype

abbrev Cmd := Option (Option Bool) × SignType
abbrev Act := Action 3 Bool Phase
abbrev Config := Cfg 3 Bool Phase []

def act (q : Option Phase) (s : Cmd) (d : Cmd := (none, .zero)) : Act :=
  ⟨.zero, fun i => if i = 1 then s else if i = 2 then d else (none, .zero), none, q⟩

def delta : Phase → Option Bool → Act
  | .mark ok, x => act (some (.data ok (x.getD false))) (none, .pos)
  | .data ok h, some b => act (some (.mark (ok && h))) (none, .pos) (some (some b), .pos)
  | .data ok h, none => act (some (.eraseMark (ok && !h))) (none, .neg)
  | .eraseMark ok, _ => act (some (.eraseData ok)) (some none, .neg)
  | .eraseData ok, some _ => act (some (.eraseMark ok)) (some none, .neg) (none, .neg)
  | .eraseData ok, none => act (some (.finish ok)) (none, .pos)
  | .finish ok, _ => act none (some (some ok), .zero)

def tm : MultiTapeTM 3 Bool Phase where
  q₀ := .mark true
  Tr := fun q _ w a => a = delta q (w 1)
  deterministic := fun _ _ _ => ⟨_, rfl, fun _ h => h⟩

noncomputable abbrev step : Config → Config := MultiTapeTM.step (tm := tm)

theorem step_eq (c : Config) (q : Phase) (h : c.state = some q) :
    step c = (delta q (c.workTapeSymbols 1)).apply c := by
  have hs : tm.Step c (step c) := by
    unfold step MultiTapeTM.step
    generalize_proofs e
    exact (Exists.choose_spec e).1
  rw [MultiTapeNTM.Step, h] at hs
  obtain ⟨a, ha, he⟩ := hs
  change a = delta q (c.workTapeSymbols 1) at ha
  rwa [ha] at he

abbrev Word := List Bool

def cfg (p : Word) (q : Option Phase) (s d : Word) (i j : ℤ) : Config :=
  ⟨q, 1, fun k => tapeOfList (if k = 1 then s else if k = 2 then d else p),
    fun k => if k = 1 then i else if k = 2 then j else 0, []⟩

def changeTape (x : Word) (i : ℤ) : Option (Option Bool) → (ℤ → Option Bool)
  | none => tapeOfList x
  | some b => Function.update (tapeOfList x) i b

theorem transition {p s d s' d' : Word} {q : Phase} {q' : Option Phase}
    {i j i' j' : ℤ} {a b : Cmd} {x : Option Bool}
    (read : tapeOfList s i = x) (cmd : delta q x = act q' a b)
    (hs : changeTape s i a.1 = tapeOfList s')
    (hd : changeTape d j b.1 = tapeOfList d')
    (hi : i + (a.2 : ℤ) = i') (hj : j + (b.2 : ℤ) = j') :
    step (cfg p (some q) s d i j) = cfg p q' s' d' i' j' := by
  rw [step_eq _ q rfl, show (cfg p (some q) s d i j).workTapeSymbols 1 = x from read, cmd]
  refine Cfg.ext rfl rfl ?_ ?_ rfl
  · funext k
    fin_cases k
    · rfl
    · rcases a with ⟨_ | v, _⟩ <;> exact hs
    · rcases b with ⟨_ | v, _⟩ <;> exact hd
  · funext k
    fin_cases k
    · rfl
    · exact hi
    · exact hj

theorem writeLast (x : Word) (b : Bool) :
    Function.update (tapeOfList x) (x.length : ℤ) (some b) = tapeOfList (x ++ [b]) := by
  funext i
  cases i with
  | negSucc n => rw [Function.update_of_ne (by omega)]; rfl
  | ofNat n =>
    change Function.update (tapeOfList x) (x.length : ℤ) (some b) (n : ℤ) = tapeOfList (x ++ [b]) (n : ℤ)
    by_cases h : n = x.length
    · subst n
      rw [Function.update_self]
      exact List.getElem?_concat_length.symm
    rw [Function.update_of_ne (by omega)]
    change x[n]? = (x ++ [b])[n]?
    by_cases hl : n < x.length
    · exact (List.getElem?_append_left hl).symm
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

theorem clearLast (x : Word) (b : Bool) :
    Function.update (tapeOfList (x ++ [b])) (x.length : ℤ) none = tapeOfList x := by
  rw [← writeLast, Function.update_idem]
  have h : tapeOfList x (x.length : ℤ) = none := List.getElem?_length x
  rw [← h, Function.update_eq_self]

theorem readNext (p r : Word) (b : Bool) :
    tapeOfList (p ++ b :: r) (p.length : ℤ) = some b := by
  change (p ++ b :: r)[p.length]? = _
  rw [List.getElem?_append_right le_rfl, Nat.sub_self]
  rfl

theorem readEnd (p : Word) : tapeOfList p (p.length : ℤ) = none := List.getElem?_length p

theorem startPair (p s d r : Word) (ok h b : Bool) :
    step (step (cfg p (some (.mark ok)) (s ++ h :: b :: r) d s.length d.length)) =
      cfg p (some (.mark (ok && h))) ((s ++ [h,b]) ++ r) (d ++ [b])
        (s ++ [h,b]).length (d ++ [b]).length := by
  have a : step (cfg p (some (.mark ok)) (s ++ h :: b :: r) d s.length d.length) =
      cfg p (some (.data ok h)) ((s ++ [h]) ++ b :: r) d (s ++ [h]).length d.length := by
    refine transition (a := (none, .pos)) (b := (none, .zero)) (readNext _ _ _) rfl ?_ rfl ?_ ?_
    · simp [changeTape]
    · change (s.length : ℤ) + 1 = _
      simp
    · rfl
  rw [a]
  refine transition (a := (none, .pos)) (b := (some (some b), .pos)) (readNext _ _ _) rfl
    ?_ (writeLast d b) ?_ ?_
  · simp [changeTape]
  · change ((s ++ [h]).length : ℤ) + 1 = _
    simp; omega
  · change (d.length : ℤ) + 1 = _
    simp

theorem backMark (p s d : Word) (ok h : Bool) (j : ℤ) :
    step (cfg p (some (.eraseMark ok)) (s ++ [h]) d s.length j) =
      cfg p (some (.eraseData ok)) s d ((s.length : ℤ) - 1) j := by
  refine transition (a := (some none, .neg)) (b := (none, .zero)) (readNext _ [] h) rfl
    (clearLast s h) rfl ?_ (by change j + 0 = j; omega)
  change (s.length : ℤ) + (-1) = _
  omega

theorem backPair (p s d : Word) (ok h b : Bool) (j : ℤ) :
    step (step (cfg p (some (.eraseData ok)) (s ++ [h,b]) d
      (((s ++ [h,b]).length : ℤ) - 1) (j + 1))) =
    cfg p (some (.eraseData ok)) s d ((s.length : ℤ) - 1) j := by
  rw [show (((s ++ [h,b]).length : ℤ) - 1) = ((s ++ [h]).length : ℤ) by simp; omega,
    show s ++ [h,b] = (s ++ [h]) ++ [b] by simp]
  have e : step (cfg p (some (.eraseData ok)) ((s ++ [h]) ++ [b]) d
       (s ++ [h]).length (j + 1)) = cfg p (some (.eraseMark ok)) (s ++ [h]) d s.length j := by
    refine transition (a := (some none, .neg)) (b := (none, .neg))
      (readNext _ [] b) rfl (clearLast _ b) rfl ?_ ?_
    · change ((s ++ [h]).length : ℤ) + (-1) = _
      simp
    · change j + 1 + (-1) = _
      omega
  rw [e, backMark]

theorem turn (p s d : Word) (ok t : Bool) :
    step^[3] (cfg p (some (.mark ok)) (s ++ [t]) d s.length d.length) =
      cfg p (some (.eraseData (ok && !t))) s d ((s.length : ℤ) - 1) d.length := by
  have a : step (cfg p (some (.mark ok)) (s ++ [t]) d s.length d.length) =
      cfg p (some (.data ok t)) (s ++ [t]) d (s ++ [t]).length d.length := by
    refine transition (a := (none, .pos)) (b := (none, .zero)) (readNext _ [] t) rfl rfl rfl ?_ rfl
    change (s.length : ℤ) + 1 = _
    simp
  have e : step (cfg p (some (.data ok t)) (s ++ [t]) d (s ++ [t]).length d.length) =
      cfg p (some (.eraseMark (ok && !t))) (s ++ [t]) d s.length d.length := by
    refine transition (a := (none, .neg)) (b := (none, .zero)) (readEnd _) rfl rfl rfl ?_ rfl
    change ((s ++ [t]).length : ℤ) + (-1) = _
    simp
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, a, e, backMark]

/-- Extract the payload even on failure. The validity bit guards its use. -/
def decode : Word → Bool × Word
  | [] => (false, [])
  | [t] => (!t, [])
  | h :: b :: r => (h && (decode r).1, b :: (decode r).2)

theorem sweep (p : Word) (n : ℕ) (w s d : Word) (ok : Bool) (len : w.length = 2*n+1) :
    step^[4*n+3] (cfg p (some (.mark ok)) (s ++ w) d s.length d.length) =
      cfg p (some (.eraseData (ok && (decode w).1))) s (d ++ (decode w).2)
        ((s.length : ℤ) - 1) d.length := by
  induction n generalizing s d w ok with
  | zero =>
    match w, len with
    | [t], _ => simpa [decode] using turn p s d ok t
  | succ n ih =>
    rcases w with _ | ⟨h, _ | ⟨b, r⟩⟩
    · simp at len
    · simp at len
    simp only [List.length_cons] at len
    rw [show 4*(n+1)+3 = 2 + (4*n+3+2) by omega, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_succ_apply step 1, Function.iterate_one, show ∀ c, step^[2] c = step (step c) from fun _ => rfl,
      startPair, ih _ _ _ _ (by omega)]
    rw [show (((d ++ [b]).length) : ℤ) = (d.length : ℤ) + 1 by simp,
      backPair]
    simp [decode, Bool.and_assoc]

theorem done (p d : Word) (ok : Bool) :
    step (cfg p (some (.eraseData ok)) [] d (-1) 0) =
      cfg p (some (.finish ok)) [] d 0 0 := by
  exact transition (a := (none, .pos)) (b := (none, .zero)) (x := none) rfl rfl rfl rfl rfl rfl

theorem stop (p d : Word) (ok : Bool) :
    step (cfg p (some (.finish ok)) [] d 0 0) = cfg p none [ok] d 0 0 :=
  transition (a := (some (some ok), .zero)) (b := (none, .zero)) (x := none)
    rfl rfl (writeLast [] ok) rfl rfl rfl

theorem halted_fixed (c : Config) (hc : c.Halted) : step c = c := by
  have hs : tm.Step c (step c) := by
    unfold step MultiTapeTM.step
    generalize_proofs e
    exact (Exists.choose_spec e).1
  change c.state = none at hc
  rw [MultiTapeNTM.Step, hc] at hs
  exact hs

theorem run_exact (p w : Word) (n : ℕ) (hw : w.length = 2*n+1) :
    DetRun tm (ofList [p,w]) (4*n+5) (ofList [p,[(decode w).1],(decode w).2]) := by
  have ini : wordsCfg [] (some tm.q₀) (ofList [p,w]) [] =
      cfg p (some (.mark true)) w [] 0 0 := by
    refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext i <;> fin_cases i <;> rfl
  have fin : cfg p none [(decode w).1] (decode w).2 0 0 =
      wordsCfg [] none (ofList [p,[(decode w).1],(decode w).2]) [] := by
    refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext i <;> fin_cases i <;> rfl
  unfold DetRun
  rw [ini, ← fin]
  have e : step^[4*n+4] (cfg p (some (.mark true)) w [] 0 0) =
      cfg p (some (.finish (decode w).1)) [] (decode w).2 0 0 := by
    rw [Function.iterate_succ_apply']
    have h := sweep p n w [] [] true hw
    simp only [List.nil_append, List.length_nil, Nat.cast_zero, Bool.true_and, zero_sub] at h
    rw [h, done]
  have f : step^[4*n+5] (cfg p (some (.mark true)) w [] 0 0) =
      cfg p none [(decode w).1] (decode w).2 0 0 := by
    rw [Function.iterate_succ_apply', e, stop]
  refine ⟨⟨?_, fun i hi h => ?_⟩, f⟩
  · unfold MultiTapeTM.runFrom
    rw [f]
    rfl
  · unfold MultiTapeTM.runFrom at h
    have fixed := Function.iterate_fixed (halted_fixed _ h) (4*n+4-i)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), e] at fixed
    rw [← fixed] at h
    cases h

theorem decode_length (n : ℕ) (w : Word) (hw : w.length = 2*n+1) : (decode w).2.length = n := by
  induction n generalizing w with
  | zero => match w, hw with | [_], _ => rfl
  | succ n ih =>
    rcases w with _ | ⟨h, _ | ⟨b, r⟩⟩
    · simp at hw
    · simp at hw
    simp only [List.length_cons] at hw
    simp [decode, ih r (by omega)]

def component : Component where
  name := "ReadFrame"
  params := ["n"]
  inputs := [pt "src" (.add (.mul 2 "n") 1) 1]
  outputs := [pt "ok" 1 1, pt "data" "n" 1]
  meaning _ xs _ :=
    let a := decode (natsToBits (port xs 0))
    [[a.1.toNat], bitsToNats a.2]

theorem admissible {ps : List ℕ} {xs : List (List ℕ)} (ha : component.Admissible ps xs) :
    ∃ n x, ps = [n] ∧ xs = [x] ∧ x.length = 2*n+1 ∧ ∀ y ∈ x, y < 2 := by
  obtain ⟨hps, ⟨hxl, hsh⟩, -⟩ := ha
  match ps, xs, hps, hxl with
  | [n], [x], _, _ =>
    have h := hsh _ (List.mem_cons_self ..)
    exact ⟨n, x, rfl, rfl, h⟩

theorem shaped : component.OutputsShaped := by
  intro ps xs ha cs _
  obtain ⟨n,x,rfl,rfl,hl,-⟩ := admissible ha
  have hd := decode_length n (natsToBits x) (by rw [Ops.length_natsToBits, hl])
  simp only [Component.Shaped, component, pt, port, List.getD_cons_zero, List.zip_cons_cons, List.zip_nil_left,
    List.length_cons, List.length_nil, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Size.eval, Ops.length_bitsToNats, hd]
  simp [Component.env]
  exact ⟨Bool.toNat_le _, fun _ hx => Nat.le_of_lt_succ (lt_of_mem_bitsToNats hx)⟩

def steps (ps : List ℕ) : ℕ := 4 * par ps 0 + 5

theorem implements :
    (toComponent (MultiTapePTM.ofDeterministic tm : PM 3 _)).Implements component steps := by
  refine implements_det tm component steps (fun _ => rfl) fun ps xs ha => ?_
  obtain ⟨n,x,rfl,rfl,hl,hb⟩ := admissible ha
  have ini : component.inputStore 3 [n] [x] =
      ofList [Component.bitsBE (Nat.size n) n, natsToBits x] := by
    funext i
    fin_cases i <;> simp [Component.inputStore, Component.words, component, pt, Size.eval, Ops.flatMap_bitsBE_one hb]
  rw [ini]
  refine ⟨_, run_exact _ _ n (by rw [Ops.length_natsToBits, hl]), fun i hi => ?_⟩
  have e : ∀ b : Bool, Component.bitsBE 1 b.toNat = [b] := by intro b; cases b <;> rfl
  fin_cases i
  · exact absurd hi (by simp)
  · simp [Component.outputStore, Component.words, component, pt, Size.eval, port, e]
  · simp [Component.outputStore, Component.words, component, pt, Size.eval, port, Ops.flatMap_bitsToNats]

def impl : Impl component where
  label := "tm"
  cost := "n"
  steps := steps
  size := 6 * Fintype.card Phase * 3 ^ 3 * ComponentMachine.entryBits 3 (Fintype.card Phase)
  shaped := shaped
  machine := ⟨_, implements, by decide, le_of_eq (descLen_toComponent _)⟩
  tight := by
    refine ⟨5, by decide, fun ps hp => ?_⟩
    match ps, hp with
    | [n], _ =>
      change 4*n+5 ≤ 5*(n+1) ∧ n ≤ 5*(4*n+5)
      omega

end AdvancedCryptography.ExpLUT.Arch.FrameRead

namespace AdvancedCryptography.ExpLUT.Arch.FrameRead
open SigabaNeo SigabaNeo.Circuit

theorem decode_frame (f : Word) : decode (frameBits f) = (true,f) := by
  induction f with
  | nil => rfl
  | cons b f ih => simp [frameBits_cons, decode, ih]

theorem valid_frame : ∀ v : Word, (decode v).1 = true → frameBits (decode v).2 = v
  | [], h => by simp [decode] at h
  | [false], _ => rfl
  | [true], h => by simp [decode] at h
  | h :: b :: r, hv => by
    simp only [decode, Bool.and_eq_true] at hv
    simp only [decode, frameBits_cons, valid_frame r hv.2, hv.1]

theorem decode_iff (v f : Word) : decode v = (true,f) ↔ v = frameBits f := by
  constructor
  · intro e
    have h := valid_frame v (by rw [e])
    rw [e] at h
    exact h.symm
  · rintro rfl
    exact decode_frame f

/-- The flag and payload on the actual ports, without an assumption about marker bits. -/
theorem meaning_iff (v f : Word) (n : ℕ) (cs : List Bool) :
    component.meaning [n] [bitsToNats v] cs = [[1], bitsToNats f] ↔ v = frameBits f := by
  rw [← decode_iff]
  have inj : Function.Injective bitsToNats :=
    Function.LeftInverse.injective natsToBits_bitsToNats
  simp only [component, port, List.getD_cons_zero, natsToBits_bitsToNats]
  rcases decode v with ⟨_ | _, bs⟩ <;> simp [inj.eq_iff]

/-- One fixed-width slice with a check for truncation. -/
def read (n : ℕ) (v : Word) : Option (Word × Word) :=
  let k := 2*n+1
  let a := decode (v.take k)
  if k ≤ v.length ∧ a.1 then some (a.2, v.drop k) else none

theorem read_iff (n : ℕ) (v f r : Word) :
    read n v = some (f,r) ↔ f.length = n ∧ v = frameBits f ++ r := by
  unfold read
  dsimp only
  constructor
  · split_ifs with h
    · intro e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
      rw [valid_frame _ h.2, List.take_append_drop]
      exact ⟨decode_length _ _ (by simp [min_eq_left h.1]), rfl⟩
    · simp
  · rintro ⟨hl,rfl⟩
    have e : (frameBits f).length = 2*n+1 := by rw [length_frameBits, hl]
    rw [← e, List.take_left, List.drop_left, decode_frame]
    simp
end AdvancedCryptography.ExpLUT.Arch.FrameRead

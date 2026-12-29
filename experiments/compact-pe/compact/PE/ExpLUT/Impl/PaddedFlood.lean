import PE.ExpLUT.Impl.SampCommon
import PE.ExpLUT.Impl.WordsReadFrame

/-!
# A single flooding coefficient

The two read-only circuit inputs supply only word lengths. On the machine their
copies have K and B cells. The standard coin machine writes B independent bits
on a fresh tape. A two-state sweep positions the heads at the right ends, then
copies low bits into the K-cell word and erases both auxiliary words. Each head
waits independently at a blank. This also covers zero lengths and B > K.
-/

namespace AdvancedCryptography.ExpLUT.Arch.PaddedFlood
open Cslib Turing SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.ComponentMachines
open FrameRead (Word Cmd changeTape readNext readEnd clearLast)

def pad (K : ℕ) (l : Word) : Word :=
  List.replicate (K - l.length) false ++ l.drop (l.length - K)

@[simp] theorem length_pad (K : ℕ) (l : Word) : (pad K l).length = K := by
  simp [pad]; omega

@[simp] theorem pad_zero (l : Word) : pad 0 l = [] := by simp [pad]

theorem pad_snoc (K : ℕ) (l : Word) (b : Bool) :
    pad (K+1) (l ++ [b]) = pad K l ++ [b] := by
  simp only [pad, List.length_append, List.length_singleton, Nat.add_sub_add_right]
  rw [List.drop_append_of_le_length (Nat.sub_le _ _), List.append_assoc]

theorem pad_nil (K : ℕ) : pad (K+1) [] = pad K [] ++ [false] := by
  simp [pad, List.replicate_succ']

theorem value_pad (K : ℕ) (l : Word) (h : l.length ≤ K) : bitsVal (pad K l) = bitsVal l := by
  simp only [pad, Nat.sub_eq_zero_of_le h, List.drop_zero]
  generalize K - l.length = n
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.cons_append, bitsVal_cons_false, ih]

def component : Component where
  name := "PaddedFlood"
  params := ["K", "B"]
  inputs := [pt "dst" "K" 1, pt "src" "B" 1]
  outputs := [pt "x" 1 "K"]
  rand := "B"
  meaning ps _ cs := [[bitsVal (pad (par ps 0) (Samplers.block (par ps 1) cs 0))]]

theorem meaning {K B : ℕ} (h : B < K) (xs : List (List ℕ)) (cs : Word) :
    component.meaning [K,B] xs cs = [sampleCoefs 1 K 1 B (floodCoef K B) cs] := by
  let l := Samplers.block B cs 0
  have hl : l.length = B := by simp [l, Samplers.block]
  have hv := bitsVal_lt l
  rw [hl] at hv
  have hpow : 2 ^ (B+1) ≤ (2:ℕ) ^ K := Nat.pow_le_pow_right (by decide) h
  rw [pow_succ] at hpow
  have hq : bitsVal l < modQ K := by unfold modQ; omega
  have he : Samplers.beVal B l = bitsVal l := hl ▸ beVal_eq_bitsVal l
  change [[bitsVal (pad K l)]] = [[(floodCoef K B l).val % 2^K]]
  rw [value_pad _ _ (by omega), floodCoef, he, ZMod.val_natCast, Nat.mod_eq_of_lt hq,
    Nat.mod_eq_of_lt (by omega)]

theorem shaped : component.OutputsShaped := by
  intro ps xs ha cs _
  have h := ha.1
  match ps, h with
  | [K,B], _ =>
    have hv := bitsVal_lt (pad K (Samplers.block B cs 0))
    rw [length_pad] at hv
    simp [Component.Shaped, component, pt, Component.env, Size.eval, par, hv]

/-! ### The right-aligned copy -/

abbrev Act := Action 5 Bool Bool
abbrev Config := Cfg 5 Bool Bool []

def act (q : Option Bool) (x y z : Cmd) : Act :=
  ⟨.zero, fun i => if i = 2 then x else if i = 3 then y else if i = 4 then z else (none, .zero),
    none, q⟩

def idle : Cmd := (none, .zero)
def right : Cmd := (none, .pos)
def left : Cmd := (none, .neg)
def erase : Cmd := (some none, .neg)
def put (b : Bool) : Cmd := (some (some b), .neg)

def delta : Bool → Option Bool → Option Bool → Act
  | false, none, none => act (some true) left left left
  | false, none, some _ => act (some false) idle right right
  | false, some _, none => act (some false) right idle idle
  | false, some _, some _ => act (some false) right right right
  | true, none, none => act none right right right
  | true, none, some _ => act (some true) idle erase erase
  | true, some _, none => act (some true) (put false) idle idle
  | true, some _, some b => act (some true) (put b) erase erase

def copyTM : MultiTapeTM 5 Bool Bool where
  q₀ := false
  Tr := fun q _ w a => a = delta q (w 2) (w 4)
  deterministic := fun _ _ _ => ⟨_, rfl, fun _ h => h⟩

noncomputable abbrev step : Config → Config := MultiTapeTM.step (tm := copyTM)

theorem step_rel (c : Config) : copyTM.Step c (step c) := by
  unfold step MultiTapeTM.step
  generalize_proofs e
  exact (Exists.choose_spec e).1

variable (p r : Word)

def cfg (q : Option Bool) (x y z : Word) (i j : ℤ) : Config :=
  ⟨q, 1, fun k => tapeOfList (if k = 2 then x else if k = 3 then y else if k = 4 then z
    else if k = 0 then p else r),
    fun k => if k = 2 then i else if k = 3 ∨ k = 4 then j else 0, []⟩

theorem transition {x y z x' y' z' : Word} {q : Bool} {q' : Option Bool}
    {i j i' j' : ℤ} {a b c : Cmd} {u v : Option Bool}
    (rx : tapeOfList x i = u) (rz : tapeOfList z j = v)
    (cmd : delta q u v = act q' a b c)
    (hx : changeTape x i a.1 = tapeOfList x')
    (hy : changeTape y j b.1 = tapeOfList y')
    (hz : changeTape z j c.1 = tapeOfList z')
    (hi : i + (a.2 : ℤ) = i') (hj : j + (b.2 : ℤ) = j') (hc : c.2 = b.2) :
    step (cfg p r (some q) x y z i j) = cfg p r q' x' y' z' i' j' := by
  have hs := step_rel (cfg p r (some q) x y z i j)
  rw [MultiTapeNTM.Step, show (cfg p r (some q) x y z i j).state = some q from rfl] at hs
  obtain ⟨d, hd, he⟩ := hs
  change d = delta q (tapeOfList x i) (tapeOfList z j) at hd
  rw [rx, rz, cmd] at hd
  rw [he, hd]
  refine Cfg.ext rfl rfl ?_ ?_ rfl
  · funext k
    fin_cases k
    · rfl
    · rfl
    · rcases a with ⟨_ | t, _⟩ <;> exact hx
    · rcases b with ⟨_ | t, _⟩ <;> exact hy
    · rcases c with ⟨_ | t, _⟩ <;> exact hz
  · funext k
    fin_cases k
    · rfl
    · rfl
    · exact hi
    · exact hj
    · exact (show j + (c.2 : ℤ) = j' by rw [hc, hj])

theorem advance (x z : Word) (a b y : Word) :
    step^[max x.length z.length + 1]
      (cfg p r (some false) (a ++ x) y (b ++ z) a.length b.length) =
      cfg p r (some true) (a ++ x) y (b ++ z)
        ((a ++ x).length - 1 : ℤ) ((b ++ z).length - 1 : ℤ) := by
  induction x generalizing a b z with
  | nil =>
    induction z generalizing b with
    | nil =>
      simp only [List.append_nil, List.length_nil, max_self]
      exact transition p r (a := left) (b := left) (c := left) (readEnd a) (readEnd b)
        rfl rfl rfl rfl rfl rfl rfl
    | cons t z ih =>
      have e := transition p r (q := false) (a := idle) (b := right) (c := right)
        (y := y) (y' := y) (x' := a) (z' := (b ++ [t]) ++ z)
        (q' := some false) (i' := a.length) (j' := (b ++ [t]).length)
        (readEnd a) (readNext b z t) rfl rfl rfl (by simp [changeTape, right])
        rfl (by change (b.length : ℤ) + 1 = _; simp) rfl
      simp only [List.length_nil, List.length_cons, Nat.zero_max, List.append_nil,
        Function.iterate_succ_apply step (z.length+1), e]
      simpa using ih (b ++ [t])
  | cons t x ih =>
    cases z with
    | nil =>
      have e := transition p r (q := false) (a := right) (b := idle) (c := idle)
        (y := y) (y' := y) (x' := (a ++ [t]) ++ x) (z' := b)
        (q' := some false) (i' := (a ++ [t]).length) (j' := b.length)
        (readNext a x t) (readEnd b) rfl (by simp [changeTape, right]) rfl rfl
        (by change (a.length : ℤ) + 1 = _; simp) rfl rfl
      simp only [List.length_nil, List.length_cons, Nat.max_zero, List.append_nil,
        Function.iterate_succ_apply step (x.length+1), e]
      simpa using ih [] (a ++ [t]) b
    | cons u z =>
      have e := transition p r (q := false) (a := right) (b := right) (c := right)
        (y := y) (y' := y) (x' := (a ++ [t]) ++ x) (z' := (b ++ [u]) ++ z)
        (q' := some false) (i' := (a ++ [t]).length) (j' := (b ++ [u]).length)
        (readNext a x t) (readNext b z u) rfl (by simp [changeTape, right]) rfl
        (by simp [changeTape, right]) (by change (a.length : ℤ) + 1 = _; simp)
        (by change (b.length : ℤ) + 1 = _; simp) rfl
      rw [List.length_cons, List.length_cons, Nat.succ_max_succ, Function.iterate_succ_apply, e]
      simpa using ih z (a ++ [t]) (b ++ [u])

theorem overwrite (a d : Word) (t b : Bool) :
    Function.update (tapeOfList (a ++ t :: d)) (a.length : ℤ) (some b) =
      tapeOfList (a ++ b :: d) := by
  funext i
  by_cases hi : i = a.length
  · subst i; rw [Function.update_self, readNext]
  rw [Function.update_of_ne hi]
  cases i with
  | negSucc n => rfl
  | ofNat n =>
    change (a ++ t :: d)[n]? = (a ++ b :: d)[n]?
    change (n : ℤ) ≠ (a.length : ℤ) at hi
    by_cases hn : n < a.length
    · rw [List.getElem?_append_left hn, List.getElem?_append_left hn]
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
    obtain ⟨m, hm⟩ : ∃ m, n - a.length = m+1 := ⟨n - a.length - 1, by omega⟩
    rw [hm]; rfl

def back (x y z d : Word) : Config :=
  cfg p r (some true) (x.reverse ++ d) y.reverse z.reverse
    (x.length - 1 : ℤ) (z.length - 1 : ℤ)

theorem retreat (x y z d : Word) (hy : y.length = z.length) :
    step^[max x.length z.length] (back p r x y z d) =
      back p r [] [] [] (pad x.length z.reverse ++ d) := by
  induction x generalizing y z d with
  | nil =>
    induction z generalizing y with
    | nil =>
      have : y = [] := List.eq_nil_of_length_eq_zero hy
      simp [this]
    | cons b z ih =>
      cases y with
      | nil => simp at hy
      | cons a y =>
        simp only [List.length_cons, Nat.succ.injEq] at hy
        have e : step (back p r [] (a :: y) (b :: z) d) = back p r [] y z d := by
          simp only [back, List.reverse_cons, List.reverse_nil, List.nil_append, List.length_cons,
            List.length_nil, Nat.cast_zero, zero_sub, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
          rw [← show z.reverse.length = z.length from List.length_reverse]
          refine transition p r (a := idle) (b := erase) (c := erase)
            (u := none) rfl (readNext _ [] b) rfl rfl ?_ (clearLast _ _) rfl rfl rfl
          rw [show z.reverse.length = y.reverse.length by simp [hy]]
          exact clearLast _ _
        rw [List.length_nil, Nat.zero_max, List.length_cons, Function.iterate_succ_apply, e]
        simpa using ih y hy
  | cons t x ih =>
    cases z with
    | nil =>
      have : y = [] := List.eq_nil_of_length_eq_zero hy
      subst y
      have e : step (back p r (t :: x) [] [] d) = back p r x [] [] (false :: d) := by
        simp only [back, List.reverse_cons, List.reverse_nil, List.append_assoc,
          List.singleton_append, List.length_cons, List.length_nil, Nat.cast_zero, zero_sub,
          Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
        rw [← show x.reverse.length = x.length from List.length_reverse]
        exact transition p r (a := put false) (b := idle) (c := idle)
          (v := none) (readNext _ _ _) rfl rfl (overwrite _ _ _ _) rfl rfl rfl rfl rfl
      rw [List.length_nil, Nat.max_zero, List.length_cons, Function.iterate_succ_apply, e]
      simpa [pad_nil] using ih [] [] (false :: d) rfl
    | cons b z =>
      cases y with
      | nil => simp at hy
      | cons a y =>
        simp only [List.length_cons, Nat.succ.injEq] at hy
        have e : step (back p r (t :: x) (a :: y) (b :: z) d) = back p r x y z (b :: d) := by
          simp only [back, List.reverse_cons, List.append_assoc, List.singleton_append,
            List.length_cons, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
          rw [← show x.reverse.length = x.length from List.length_reverse, ← show z.reverse.length = z.length from List.length_reverse]
          refine transition p r (a := put b) (b := erase) (c := erase)
            (readNext _ _ _) (readNext _ [] _) rfl (overwrite _ _ _ _) ?_
            (clearLast _ _) rfl rfl rfl
          rw [show z.reverse.length = y.reverse.length by simp [hy]]
          exact clearLast _ _
        rw [List.length_cons, List.length_cons, Nat.succ_max_succ, Function.iterate_succ_apply, e]
        simpa [pad_snoc] using ih y z (b :: d) hy

theorem run_exact (x y z : Word) (hy : y.length = z.length) :
    DetRun copyTM (ofList [p,r,x,y,z]) (2 * max x.length z.length + 2)
      (ofList [p,r,pad x.length z]) := by
  have ini : wordsCfg [] (some copyTM.q₀) (ofList [p,r,x,y,z]) [] =
      cfg p r (some false) x y z 0 0 := by
    refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext i <;> fin_cases i <;> rfl
  have fin : cfg p r none (pad x.length z) [] [] 0 0 =
      wordsCfg [] none (ofList [p,r,pad x.length z]) [] := by
    refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext i <;> fin_cases i <;> rfl
  let n := max x.length z.length
  have e : step^[2*n+1] (cfg p r (some false) x y z 0 0) =
      back p r [] [] [] (pad x.length z) := by
    have a := advance p r x z [] [] y
    simp only [List.nil_append, List.length_nil, Nat.cast_zero] at a
    rw [show 2*n+1 = n + (n+1) by omega, Function.iterate_add_apply]
    unfold n
    rw [a]
    simpa [back] using retreat p r x.reverse y.reverse z.reverse [] (by simp [hy])
  have f : step^[2*n+2] (cfg p r (some false) x y z 0 0) =
      cfg p r none (pad x.length z) [] [] 0 0 := by
    rw [Function.iterate_succ_apply', e]
    exact transition p r (a := right) (b := right) (c := right) (u := none) (v := none)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
  unfold DetRun
  rw [ini, ← fin]
  refine ⟨⟨?_, fun i hi h => ?_⟩, f⟩
  · unfold MultiTapeTM.runFrom
    rw [f]
    rfl
  · have fixed (c : Config) (hc : c.Halted) : step c = c := by
      have hs := step_rel c
      change c.state = none at hc
      rwa [MultiTapeNTM.Step, hc] at hs
    unfold MultiTapeTM.runFrom at h
    have he := Function.iterate_fixed (fixed _ h) (2*n+1-i)
    change i < 2*n+2 at hi
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), e] at he
    rw [← he] at h
    cases h

/-! ### The exact sampling law and cost -/

noncomputable def machine : ComponentMachines.PM 5 (Bool ⊕ Bool) :=
  (coinsM 4 3).seq (MultiTapePTM.ofDeterministic copyTM)

def steps (ps : List ℕ) : ℕ :=
  (2 * par ps 1 + 2) + (2 * max (par ps 0) (par ps 1) + 2)

theorem sample (x y : Word) :
    Exact machine (ofList [p,r,x,y]) (2*y.length+2 + (2*max x.length y.length+2))
      ((Component.uniformBits y.length).map fun l => ofList [p,r,pad x.length l]) := by
  let s : Tape.Store 5 := ofList [p,r,x,y]
  let ν := fun t : Tape.Store 5 => PMF.pure (ofList [p,r,pad x.length (t 4)] : Tape.Store 5)
  have hc := exact_coinsM (r := 4) (t := 3) (by decide) s rfl
  have h : Exact machine s (2*y.length+2 + (2*max x.length y.length+2))
      (((Component.uniformBits y.length).map fun l => Function.update s 4 l).bind ν) := by
    refine hc.seq (ν := ν) ?_
    intro t ht
    obtain ⟨l,hl,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
    have he : l.length = y.length := length_of_mem_uniformBits _ _ hl
    have hd := run_exact p r x y l he.symm
    rw [he] at hd
    have hup : Function.update s 4 l = ofList [p,r,x,y,l] := by
      funext i; fin_cases i <;> rfl
    simp only [ν, hup]
    exact Exact.ofDeterministic hd.1 hd.2
  rw [PMF.bind_map] at h
  rw [← PMF.bind_pure_comp]
  simpa only [ν, Function.comp_def, Function.update_self] using h

theorem implements : (toComponent machine).Implements component steps := by
  refine implements_toComponent machine component steps fun ps xs ha => ?_
  obtain ⟨hp, ⟨hx, hshape⟩, -⟩ := ha
  match ps, xs, hp, hx with
  | [K,B], [x,y], _, _ =>
    have hxl : x.length = K := (hshape _ (List.mem_cons_self ..)).1
    have hyl : y.length = B := (hshape _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).1
    let f := fun l : List ℕ => l.flatMap (Component.bitsBE 1)
    have hf (l : List ℕ) : (f l).length = l.length := by
      unfold f
      induction l with
      | nil => rfl
      | cons a l ih =>
        rw [List.flatMap_cons, List.length_append, Component.length_bitsBE, ih, List.length_cons,
          Nat.add_comm]
    let w := fun a => Component.bitsBE (Nat.size a) a
    have h := sample (w K) (w B) (f x) (f y)
    rw [hf, hf, hxl, hyl] at h
    refine ⟨_, h, ?_⟩
    rw [Component.law, PMF.map_comp, PMF.map_comp, show component.randAt [K,B] = B from rfl]
    simp only [← PMF.bind_pure_comp]
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro l hl
    have he := length_of_mem_uniformBits B l hl
    have hb : Samplers.block B l 0 = l := by
      have := block_append B 0 l [] (by simp [he])
      simpa [← he] using this
    have hm : component.meaning [K,B] [x,y] l = [[bitsVal (pad K l)]] := by
      change [[bitsVal (pad K (Samplers.block B l 0))]] = _
      rw [hb]
    have hout : component.outputStore 5 [K,B] [[bitsVal (pad K l)]] =
        ofList [[],[],pad K l] := by
      have hw := eq_bitsBE (length_pad K l) (x := bitsVal (pad K l)) rfl
      funext i
      simp [Component.outputStore, component, Component.words, pt, Component.env, Size.eval, ← hw, ofList]
    simp only [Function.comp_apply, hm, hout]
    congr 1
    funext i
    fin_cases i <;> rfl

end AdvancedCryptography.ExpLUT.Arch.PaddedFlood

namespace AdvancedCryptography.ExpLUT.Arch
open SigabaNeo.Circuit SigabaNeo.ComponentMachines

def PaddedFlood := PaddedFlood.component

noncomputable def PaddedFlood.tm : Impl PaddedFlood where
  label := "tm"
  cost := .add "K" "B"
  steps := PaddedFlood.steps
  size := (toComponent PaddedFlood.machine).descLen
  machine := ⟨_, PaddedFlood.implements, show 4 ≤ (5 : ℕ) by decide, le_rfl⟩
  shaped := PaddedFlood.shaped
  tight := by
    refine ⟨4, by decide, fun ps hp => ?_⟩
    match ps, hp with
    | [K,B], _ =>
      change (2*B+2 + (2*max K B+2)) ≤ 4*(K+B+1) ∧ K+B ≤ 4*(2*B+2 + (2*max K B+2))
      omega

end AdvancedCryptography.ExpLUT.Arch

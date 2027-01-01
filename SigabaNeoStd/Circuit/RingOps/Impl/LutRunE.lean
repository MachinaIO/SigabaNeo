import SigabaNeoStd.Circuit.RingOps.Impl.LutSem

/-!
# The tables of the `LutCoefs` program

`run_bitLoop`: the `E` bits of one entry give `x mod 2N` and a representative of `x` modulo
`2^K − 1`; `run_eBody`: the mode, the factor `2^{K − b}`, both values to the end of their
tables; `run_table`: the loop over the `W` entries.
-/

namespace SigabaNeo.Circuit.RingOps.LutTM

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.RingArithmetic

section

variable {n N : ℕ}

theorem oneM_eq_wide (K : ℕ) : oneM K = wide K 1 := by
  rw [wide, bitsBE_succ_last]; simp [oneM, bitsBE_zero]

/-- One bit of the residue modulo `2N`. -/
def eStep (N e : ℕ) (b : Bool) : ℕ := (e + e + b.toNat) % (2 * N)

/-- One bit of the representative modulo `2^K − 1`. -/
def aStep (K a : ℕ) (b : Bool) : ℕ := mfold K (mfold K (a + a) + b.toNat * 1)

theorem eStep_lt {N e : ℕ} (hN : 0 < N) (b : Bool) : eStep N e b < 2 * N := Nat.mod_lt _ (by omega)

theorem aStep_lt {K a : ℕ} (hK : 0 < K) (ha : a < 2 ^ K) (b : Bool) : aStep K a b < 2 ^ K := by
  have hp := two_pow_succ_eq K
  have h1 : mfold K (a + a) < 2 ^ K := mfold_lt (by omega)
  have h2 : 1 < 2 ^ K := Nat.one_lt_two_pow (by omega)
  refine mfold_lt ?_
  cases b <;> simp <;> omega

theorem run_bitStep (X : Tape.Store 68) {K e a : ℕ} {b : Bool} {rest : List Bool} (hN : 0 < N)
    (hK : 0 < K) (h2N : 2 * N < 2 ^ n) (he : e < 2 * N) (ha : a < 2 ^ K)
    (hL : X tL = b :: rest) (hEH : X tEH = Component.bitsBE (n + 1) e) (hAH : X tAH = wide K a)
    (hBt : X tBt = []) (hDk : X tDk = List.replicate (K + 1) false) (hDs : X tDs = [])
    (hM2 : X tM2 = Component.bitsBE (n + 1) (2 * N)) (hONEw : X tONEw = Component.bitsBE (n + 1) 1)
    (hONEK : X tONEK = oneM K) (hTOP : X tTOP = topM K) (hLOW : X tLOW = lowM K) :
    run bitStep X = Function.update (Function.update (Function.update X tL rest)
      tEH (Component.bitsBE (n + 1) (eStep N e b))) tAH (wide K (aStep K a b)) := by
  have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have hpK := two_pow_succ_eq K
  have h1K : 1 < 2 ^ K := Nat.one_lt_two_pow (by omega)
  simp only [bitStep, run_seqs_cons, run_seqs_nil, run_pop]
  have e1 : ∀ Y : Tape.Store 68, Y tEH = Component.bitsBE (n + 1) e →
      run (add tEH tEH) Y = Function.update Y tEH (Component.bitsBE (n + 1) (e + e)) := by
    intro Y h; simp only [add, run_prim, Prim.apply, h]; rw [carryOp_add_bitsBE (by omega)]
  rw [e1 _ (by simp [hEH])]
  have e2 : ∀ Y : Tape.Store 68, Y tEH = Component.bitsBE (n + 1) (e + e) →
      Y tONEw = Component.bitsBE (n + 1) 1 →
      run (.ifBit tBt (add tEH tONEw) (.prim (.carry keepOp tEH tONEw))) Y =
        Function.update Y tEH (Component.bitsBE (n + 1) (e + e + (hd (Y tBt)).toNat)) := by
    intro Y h h'
    rw [run_ifBit]
    cases hd (Y tBt)
    · simp [run_prim, Prim.apply, h, carryOp_keepOp]
    · simp only [ite_true, add, run_prim, Prim.apply, h, h']
      rw [carryOp_add_bitsBE (by omega)]; rfl
  rw [e2 _ (by simp) (by simp [hONEw])]
  simp only [Function.update_self, Function.update_of_ne (show tBt ≠ tEH by decide), hL,
    List.take_succ_cons, List.take_zero, hd_cons]
  rw [run_condSub' (by decide) (by decide) (by decide) _ (n := n) (a := e + e + b.toNat)
    (m := 2 * N) (by simp) (by simp [hM2]) h2N (by cases b <;> simp <;> omega)]
  rw [run_dblB (by decide) (by decide) (by decide) (by decide) (by decide) ha _ (by simp [hAH])
    (by simp [hTOP]) (by simp [hLOW])]
  have hm : mfold K (a + a) < 2 ^ K := mfold_lt (by omega)
  rw [run_cmaddB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) hm h1K _ (by simp) (by simp [hONEK, oneM_eq_wide]) (by simp [hTOP])
    (by simp [hLOW])]
  simp only [run_clear, run_setZero]
  funext t'
  fin_cases t' <;> simp [Function.update_apply, eStep, aStep, hBt, hDk, hDs]

/-- The residue modulo `2N` of the first bits. -/
def eV (N : ℕ) (l : List Bool) : ℕ := l.foldl (eStep N) 0

/-- The representative modulo `2^K − 1` of the first bits. -/
def aV (K : ℕ) (l : List Bool) : ℕ := l.foldl (aStep K) 0

theorem eV_lt {N : ℕ} (hN : 0 < N) (l : List Bool) : eV N l < 2 * N := by
  unfold eV
  induction l using List.reverseRecOn with
  | nil => simp; omega
  | append_singleton l b _ => rw [List.foldl_append]; exact eStep_lt hN b

theorem aV_lt {K : ℕ} (hK : 0 < K) (l : List Bool) : aV K l < 2 ^ K := by
  unfold aV
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l b ih => rw [List.foldl_append]; exact aStep_lt hK ih b

/-- The stage store of the loop over the bits of one entry. -/
def bG (N K : ℕ) (X : Tape.Store 68) (m : ℕ) : Tape.Store 68 :=
  Function.update (Function.update (Function.update X tL ((X tL).drop m))
    tEH (Component.bitsBE (n + 1) (eV N ((X tL).take m)))) tAH (wide K (aV K ((X tL).take m)))

theorem run_bitLoop (X : Tape.Store 68) {K E : ℕ} (hN : 0 < N) (hK : 0 < K) (h2N : 2 * N < 2 ^ n)
    (hUE : (X tUE).length = E) (hLl : E ≤ (X tL).length) (hCb : X tCb = [])
    (hEH : X tEH = Component.bitsBE (n + 1) 0) (hAH : X tAH = wide K 0)
    (hBt : X tBt = []) (hDk : X tDk = List.replicate (K + 1) false) (hDs : X tDs = [])
    (hM2 : X tM2 = Component.bitsBE (n + 1) (2 * N)) (hONEw : X tONEw = Component.bitsBE (n + 1) 1)
    (hONEK : X tONEK = oneM K) (hTOP : X tTOP = topM K) (hLOW : X tLOW = lowM K) :
    run (cloop tCb tUE bitStep) X = bG (n := n) N K X E := by
  refine (run_cloop tCb tUE bitStep (bG (n := n) N K X) X ?_ ?_ ?_).trans (by rw [hUE])
  · funext t'
    fin_cases t' <;> simp [bG, Function.update_apply, hEH, hAH, eV, aV]
  · simp [bG, Function.update_apply, hCb]
  · intro m hm w
    rw [hUE] at hm
    have hmL : m < (X tL).length := by omega
    have hdrop : (X tL).drop m = (X tL)[m] :: (X tL).drop (m + 1) := List.drop_eq_getElem_cons hmL
    rw [run_bitStep _ (n := n) (N := N) (K := K) (e := eV N ((X tL).take m))
      (a := aV K ((X tL).take m)) (b := (X tL)[m]) (rest := (X tL).drop (m + 1)) hN hK h2N
      (eV_lt hN _) (aV_lt hK _)
      (by simp only [bG, Function.update_of_ne (show tL ≠ tAH by decide),
        Function.update_of_ne (show tL ≠ tEH by decide), Function.update_self]; exact hdrop) (by simp [bG]) (by simp [bG])
      (by simp [bG, hBt]) (by simp [bG, hDk]) (by simp [bG, hDs]) (by simp [bG, hM2])
      (by simp [bG, hONEw]) (by simp [bG, hONEK]) (by simp [bG, hTOP]) (by simp [bG, hLOW])]
    have ht : (X tL).take (m + 1) = (X tL).take m ++ [(X tL)[m]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hmL]; rfl
    have e1 : eStep N (eV N ((X tL).take m)) (X tL)[m] = eV N ((X tL).take (m + 1)) := by
      rw [ht]; simp only [eV, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have e2 : aStep K (aV K ((X tL).take m)) (X tL)[m] = aV K ((X tL).take (m + 1)) := by
      rw [ht]; simp only [aV, List.foldl_append, List.foldl_cons, List.foldl_nil]
    funext t'
    fin_cases t' <;> simp [bG, Function.update_apply, e1, e2]

/-- `r` doublings modulo `2^K − 1`. -/
def dblN (K r a : ℕ) : ℕ := Nat.iterate (fun a => mfold K (a + a)) r a

theorem dblN_lt {K : ℕ} : ∀ r {a : ℕ}, a < 2 ^ K → dblN K r a < 2 ^ K
  | 0, _, ha => ha
  | r + 1, a, ha => by
    have hp := two_pow_succ_eq K
    rw [dblN, Function.iterate_succ_apply]
    exact dblN_lt r (mfold_lt (by omega))

theorem dblN_succ (K r a : ℕ) : dblN K (r + 1) a = mfold K (dblN K r a + dblN K r a) := by
  rw [dblN, dblN, Function.iterate_succ_apply']

theorem run_dblLoop (X : Tape.Store 68) {K a r : ℕ} (ha : a < 2 ^ K)
    (hU : (X tUKb).length = r) (hCl : X tCl = []) (hAH : X tAH = wide K a)
    (hDk : X tDk = List.replicate (K + 1) false)
    (hTOP : X tTOP = topM K) (hLOW : X tLOW = lowM K) :
    run (cloop tCl tUKb (.seq (dblB tAH tDk tTOP tLOW) (setZero tDk))) X =
      Function.update X tAH (wide K (dblN K r a)) := by
  let G : ℕ → Tape.Store 68 := fun i => Function.update X tAH (wide K (dblN K i a))
  refine (run_cloop tCl tUKb _ G X ?_ ?_ ?_).trans (by rw [hU])
  · funext t'
    fin_cases t' <;> simp [G, Function.update_apply, hAH, dblN]
  · simp [G, hCl]
  · intro i _ w
    simp only [run_seq]
    rw [run_dblB (by decide) (by decide) (by decide) (by decide) (by decide) (dblN_lt i ha) _
      (by simp [G]) (by simp [G, hTOP]) (by simp [G, hLOW])]
    rw [run_setZero]
    funext t'
    fin_cases t' <;> simp [G, Function.update_apply, hDk, dblN_succ]

/-- The value of an entry in the `e` table. -/
def eE (N : ℕ) (md : Bool) (x : List Bool) : ℕ := if md then 0 else eV N x

/-- The value of an entry in the `a` table. -/
def aE (K r : ℕ) (md : Bool) (x : List Bool) : ℕ := dblN K r (if md then aV K x else 1)

theorem eE_lt {N : ℕ} (hN : 0 < N) (md : Bool) (x : List Bool) : eE N md x < 2 * N := by
  unfold eE; split_ifs
  · omega
  · exact eV_lt hN x

theorem aE_lt {K r : ℕ} (hK : 0 < K) (md : Bool) (x : List Bool) : aE K r md x < 2 ^ K := by
  unfold aE; refine dblN_lt r ?_; split_ifs
  · exact aV_lt hK x
  · exact Nat.one_lt_two_pow (by omega)

theorem run_eBody (X : Tape.Store 68) {K E r : ℕ} (hN : 0 < N) (hK : 0 < K) (h2N : 2 * N < 2 ^ n)
    (hUE : (X tUE).length = E) (hLl : E ≤ (X tL).length) (hCb : X tCb = []) (hCl : X tCl = [])
    (hEH : X tEH = Component.bitsBE (n + 1) 0) (hAH : X tAH = wide K 0)
    (hBt : X tBt = []) (hDk : X tDk = List.replicate (K + 1) false) (hDs : X tDs = [])
    (hM2 : X tM2 = Component.bitsBE (n + 1) (2 * N)) (hONEw : X tONEw = Component.bitsBE (n + 1) 1)
    (hONEK : X tONEK = oneM K) (hTOP : X tTOP = topM K) (hLOW : X tLOW = lowM K)
    (hU : (X tUKb).length = r) (hTw : (X tTw).length = n + 1) (hTa : (X tTa).length = K + 1)
    (hFx : X tFx = []) (hTE : n + 1 ≤ (X tTE).length) (hTA : K + 1 ≤ (X tTA).length) :
    run eBody X = Function.update (Function.update (Function.update (Function.update
      (Function.update X tL ((X tL).drop E))
      tTE ((X tTE).drop (n + 1) ++ Component.bitsBE (n + 1) (eE N (hd (X tMd)) ((X tL).take E))))
      tEH ((X tTE).take (n + 1)))
      tTA ((X tTA).drop (K + 1) ++ wide K (aE K r (hd (X tMd)) ((X tL).take E))))
      tAH ((X tTA).take (K + 1)) := by
  simp only [eBody, run_seqs_cons, run_seqs_nil]
  rw [run_bitLoop X (n := n) (N := N) (K := K) (E := E) hN hK h2N hUE hLl hCb hEH hAH hBt hDk hDs
    hM2 hONEw hONEK hTOP hLOW]
  have e1 : ∀ Y : Tape.Store 68,
      run (.ifBit tMd (setZero tEH) (.prim (.carry keepOp tEH tEH))) Y =
        Function.update Y tEH (if hd (Y tMd) then List.replicate (Y tEH).length false
          else Y tEH) := by
    intro Y; rw [run_ifBit]; split_ifs
    · simp
    · simp [run_prim, Prim.apply, carryOp_keepOp]
  have e2 : ∀ Y : Tape.Store 68, (Y tAH).length = (Y tONEK).length →
      run (.ifBit tMd (.prim (.carry keepOp tAH tONEK)) (.prim (.carry takeOp' tAH tONEK))) Y =
        Function.update Y tAH (if hd (Y tMd) then Y tAH else Y tONEK) := by
    intro Y hl; rw [run_ifBit]; split_ifs
    · simp [run_prim, Prim.apply, carryOp_keepOp]
    · simp [run_prim, Prim.apply, carryOp_takeOp' _ _ hl]
  rw [e1, e2 _ (by simp [bG, hONEK, oneM])]
  have hx := aV_lt hK ((X tL).take E)
  have ha0 : (if hd (X tMd) then aV K ((X tL).take E) else 1) < 2 ^ K := by
    split_ifs
    · exact hx
    · exact Nat.one_lt_two_pow (by omega)
  have hAH' : (if hd ((bG (n := n) N K X E) tMd) then (bG (n := n) N K X E) tAH
      else (bG (n := n) N K X E) tONEK) = wide K (if hd (X tMd) then aV K ((X tL).take E) else 1) := by
    simp only [bG]; simp [hONEK, oneM_eq_wide]; split_ifs <;> rfl
  rw [run_dblLoop _ (K := K) (r := r) ha0 (by simp [bG, hU]) (by simp [bG, hCl])
    (by simp only [Function.update_self]; exact hAH') (by simp [bG, hDk])
    (by simp [bG, hTOP]) (by simp [bG, hLOW])]
  rw [run_swapG (C := tCl) (W := tTw) (q := tTE) (a := tEH) (f := tFx)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _
    (by simp [bG, hCl]) (by simp [bG, hFx]) (by simp [bG, hTw]; split_ifs <;> simp)
    (by simp [bG, hTw, hTE])]
  rw [run_swapG (C := tCl) (W := tTa) (q := tTA) (a := tAH) (f := tFx)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _
    (by simp [bG, hCl]) (by simp [bG, hFx]) (by simp [bG, hTa]) (by simp [bG, hTa, hTA])]
  funext t'
  fin_cases t' <;> simp [bG, Function.update_apply, hTw, hTa, eE, aE] <;>
    split_ifs <;> simp [bitsBE_zero]

/-- Entry `i` of a word of entries of `E` bits. -/
def chunk (E : ℕ) (l : List Bool) (i : ℕ) : List Bool := (l.drop (i * E)).take E

/-- The stage store of the loop over the entries. -/
def tabG (N K E r W : ℕ) (X : Tape.Store 68) (i : ℕ) : Tape.Store 68 :=
  Function.update (Function.update (Function.update X tL ((X tL).drop (i * E)))
    tTE (List.replicate ((W - i) * (n + 1)) false ++ (List.range i).flatMap fun i' =>
      Component.bitsBE (n + 1) (eE N (hd (X tMd)) (chunk E (X tL) i'))))
    tTA (List.replicate ((W - i) * (K + 1)) false ++ (List.range i).flatMap fun i' =>
      wide K (aE K r (hd (X tMd)) (chunk E (X tL) i')))

theorem run_table (X : Tape.Store 68) {K E r W : ℕ} (hN : 0 < N) (hK : 0 < K)
    (h2N : 2 * N < 2 ^ n) (hUW : (X tUW).length = W) (hCe : X tCe = [])
    (hUE : (X tUE).length = E) (hLl : (X tL).length = W * E) (hCb : X tCb = []) (hCl : X tCl = [])
    (hEH : X tEH = Component.bitsBE (n + 1) 0) (hAH : X tAH = wide K 0)
    (hBt : X tBt = []) (hDk : X tDk = List.replicate (K + 1) false) (hDs : X tDs = [])
    (hM2 : X tM2 = Component.bitsBE (n + 1) (2 * N)) (hONEw : X tONEw = Component.bitsBE (n + 1) 1)
    (hONEK : X tONEK = oneM K) (hTOP : X tTOP = topM K) (hLOW : X tLOW = lowM K)
    (hU : (X tUKb).length = r) (hTw : (X tTw).length = n + 1) (hTa : (X tTa).length = K + 1)
    (hFx : X tFx = []) (hTE : X tTE = List.replicate (W * (n + 1)) false)
    (hTA : X tTA = List.replicate (W * (K + 1)) false) :
    run table X = tabG (n := n) N K E r W X W := by
  refine (run_cloop tCe tUW eBody (tabG (n := n) N K E r W X) X ?_ ?_ ?_).trans (by rw [hUW])
  · funext t'
    fin_cases t' <;> simp [tabG, Function.update_apply, hTE, hTA]
  · simp [tabG, Function.update_apply, hCe]
  · intro i hi w
    rw [hUW] at hi
    have hiE : (i + 1) * E ≤ W * E := Nat.mul_le_mul_right _ (by omega)
    have hW1 : W - i = (W - (i + 1)) + 1 := by omega
    have lTE : n + 1 ≤ (List.replicate ((W - i) * (n + 1)) false).length := by
      simp [hW1, Nat.succ_mul]
    have lTA : K + 1 ≤ (List.replicate ((W - i) * (K + 1)) false).length := by
      simp [hW1, Nat.succ_mul]
    rw [run_eBody _ (n := n) (N := N) (K := K) (E := E) (r := r) hN hK h2N
      (by simp [tabG, hUE]) (by simp [tabG, hLl]; rw [Nat.succ_mul] at hiE; omega)
      (by simp [tabG, hCb]) (by simp [tabG, hCl]) (by simp [tabG, hEH]) (by simp [tabG, hAH])
      (by simp [tabG, hBt]) (by simp [tabG, hDk]) (by simp [tabG, hDs]) (by simp [tabG, hM2])
      (by simp [tabG, hONEw]) (by simp [tabG, hONEK]) (by simp [tabG, hTOP]) (by simp [tabG, hLOW])
      (by simp [tabG, hU]) (by simp [tabG, hTw]) (by simp [tabG, hTa]) (by simp [tabG, hFx])
      (by simp [tabG]; have := Nat.le_mul_of_pos_left (n + 1) (show 0 < W - i by omega); omega)
      (by simp [tabG]; have := Nat.le_mul_of_pos_left (K + 1) (show 0 < W - i by omega); omega)]
    have c : ((X tL).drop (i * E)).take E = chunk E (X tL) i := rfl
    have d : ((X tL).drop (i * E)).drop E = (X tL).drop ((i + 1) * E) := by
      rw [List.drop_drop, Nat.succ_mul, Nat.add_comm]
    have e1 : (List.replicate ((W - i) * (n + 1)) false ++ (List.range i).flatMap fun i' =>
          Component.bitsBE (n + 1) (eE N (hd (X tMd)) (chunk E (X tL) i'))).drop (n + 1) ++
        Component.bitsBE (n + 1) (eE N (hd (X tMd)) (chunk E (X tL) i)) =
        List.replicate ((W - (i + 1)) * (n + 1)) false ++ (List.range (i + 1)).flatMap fun i' =>
          Component.bitsBE (n + 1) (eE N (hd (X tMd)) (chunk E (X tL) i')) := by
      rw [List.drop_append_of_le_length lTE, List.drop_replicate, List.range_succ,
        List.flatMap_append, hW1, Nat.succ_mul]
      simp
    have e2 : (List.replicate ((W - i) * (K + 1)) false ++ (List.range i).flatMap fun i' =>
          wide K (aE K r (hd (X tMd)) (chunk E (X tL) i'))).drop (K + 1) ++
        wide K (aE K r (hd (X tMd)) (chunk E (X tL) i)) =
        List.replicate ((W - (i + 1)) * (K + 1)) false ++ (List.range (i + 1)).flatMap fun i' =>
          wide K (aE K r (hd (X tMd)) (chunk E (X tL) i')) := by
      rw [List.drop_append_of_le_length lTA, List.drop_replicate, List.range_succ,
        List.flatMap_append, hW1, Nat.succ_mul]
      simp
    have e3 : (List.replicate ((W - i) * (n + 1)) false ++ (List.range i).flatMap fun i' =>
          Component.bitsBE (n + 1) (eE N (hd (X tMd)) (chunk E (X tL) i'))).take (n + 1) =
        Component.bitsBE (n + 1) 0 := by
      rw [List.take_append_of_le_length lTE, List.take_replicate, bitsBE_zero]
      congr 1; simp [hW1, Nat.succ_mul]
    have e4 : (List.replicate ((W - i) * (K + 1)) false ++ (List.range i).flatMap fun i' =>
          wide K (aE K r (hd (X tMd)) (chunk E (X tL) i'))).take (K + 1) = wide K 0 := by
      rw [List.take_append_of_le_length lTA, List.take_replicate, wide_zero]
      congr 1; simp [hW1, Nat.succ_mul]
    funext t'
    fin_cases t' <;> simp only [tabG, Function.update_apply] <;> simp [c, d, e1, e2, e3, e4, hEH, hAH]

theorem eV_eq {N : ℕ} (l : List Bool) : eV N l = bitsVal l % (2 * N) := by
  unfold eV
  induction l using List.reverseRecOn with
  | nil => simp [bitsVal]
  | append_singleton l b ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih, bitsVal_append_one, eStep]
    rw [← two_mul, Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]

theorem cast_aV {K : ℕ} (l : List Bool) : ((aV K l : ℕ) : ZMod (2 ^ K - 1)) = bitsVal l := by
  unfold aV
  induction l using List.reverseRecOn with
  | nil => simp [bitsVal]
  | append_singleton l b ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, aStep, cast_mfold, Nat.cast_add,
      cast_mfold, Nat.cast_add, ih, bitsVal_append_one]
    push_cast; ring

theorem cast_dblN {K : ℕ} : ∀ r a, ((dblN K r a : ℕ) : ZMod (2 ^ K - 1)) = 2 ^ r * a
  | 0, a => by simp [dblN]
  | r + 1, a => by
    rw [dblN_succ, cast_mfold, Nat.cast_add, cast_dblN r a, pow_succ]; ring

theorem eE_bitsBE {N E md v : ℕ} (hv : v < 2 ^ E) :
    eE N (decide (md ≠ 0)) (Component.bitsBE E v) = LutMath.lutE md v % (2 * N) := by
  unfold eE LutMath.lutE
  rw [eV_eq, bitsVal_bitsBE_of_lt' hv]
  by_cases h : md = 0 <;> simp [h]

theorem cast_aE_bitsBE {K E r md v : ℕ} (hv : v < 2 ^ E) :
    ((aE K r (decide (md ≠ 0)) (Component.bitsBE E v) : ℕ) : ZMod (2 ^ K - 1)) =
      2 ^ r * LutMath.lutA K md v := by
  unfold aE LutMath.lutA
  rw [cast_dblN]
  by_cases h : md = 0
  · simp [h]
  · simp [h, cast_aV, bitsVal_bitsBE_of_lt' hv]

end

end SigabaNeo.Circuit.RingOps.LutTM

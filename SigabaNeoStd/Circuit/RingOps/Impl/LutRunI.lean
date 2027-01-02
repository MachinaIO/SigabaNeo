import SigabaNeoStd.Circuit.RingOps.Impl.LutBlocks

/-!
# The run of one entry of the innermost loop of `LutCoefs`
-/

namespace SigabaNeo.Circuit.RingOps.LutTM

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.RingArithmetic

/-- Equality of stores given by updates on concrete tapes. -/
macro "store_eq" : tactic =>
  `(tactic| (funext t; simp only [Function.update_apply]; split_ifs <;> first | rfl | (exfalso; simp_all) | simp_all))

section

variable {n N : ℕ}

theorem run_addN (X : Tape.Store 68) {x : ℕ} (hV : X tV = Component.bitsBE (n + 1) x)
    (hN : X tNw = Component.bitsBE (n + 1) N) (hlt : x + N < 2 ^ (n + 1)) :
    run (.ifBit tZ (add tV tNw) (.prim (.carry keepOp tV tNw))) X =
      Function.update X tV (Component.bitsBE (n + 1) (x + if hd (X tZ) then N else 0)) := by
  rw [run_ifBit]
  cases hd (X tZ)
  · simp [run_prim, Prim.apply, hV, carryOp_keepOp]
  · simp only [ite_true, add, run_prim, Prim.apply, hV, hN]
    rw [carryOp_add_bitsBE hlt]

theorem run_iV (s : Tape.Store 68) {e o : ℕ} (h2N : 2 * N < 2 ^ n) (he : e < 2 * N)
    (ho : o < 2 * N) (hEw : s tEw = Component.bitsBE (n + 1) e) (hO : s tO = Component.bitsBE (n + 1) o)
    (hM2 : s tM2 = Component.bitsBE (n + 1) (2 * N)) (hNw : s tNw = Component.bitsBE (n + 1) N) :
    run iV s = Function.update (Function.update (Function.update s tDs []) tV
      (Component.bitsBE (n + 1) (((e + o) % (2 * N) + (if hd (s tZ) then N else 0)) % (2 * N))))
        tZ (s tZ).tail := by
  have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  simp only [iV, run_seqs_cons, run_seqs_nil]
  rw [run_copy]
  rw [run_addModB' (by decide) (by decide) (by decide) _ (n := n) (a := e) (b := o) (m := 2 * N)
    (by simp [hEw]) (by simp [hO]) (by simp [hM2]) h2N he ho]
  have hxl : (e + o) % (2 * N) < 2 * N := Nat.mod_lt _ (by omega)
  generalize (e + o) % (2 * N) = x at hxl ⊢
  rw [run_addN _ (n := n) (N := N) (x := x) (by simp) (by simp [hNw]) (by omega)]
  rw [run_condSub' (by decide) (by decide) (by decide) _ (n := n)
    (a := x + if hd (s tZ) then N else 0) (m := 2 * N) (by simp) (by simp [hM2]) h2N
    (by split_ifs <;> omega)]
  simp only [run_tail]
  store_eq

/-- The difference word of two values on `n + 1` bits. -/
def subW (n a b : ℕ) : List Bool := (carryOp subBit (Component.bitsBE (n + 1) a) (Component.bitsBE (n + 1) b)).2

@[simp] theorem length_subW (n a b : ℕ) : (subW n a b).length = n + 1 := by simp [subW]

/-- The sum before the end-around fold. -/
def caddPre (a p : ℕ) (c : Bool) : ℕ := p + if c then a else 0

theorem caddPre_lt {K a p : ℕ} (ha : a < 2 ^ K) (hp : p < 2 ^ K) (c : Bool) :
    caddPre a p c + 2 ≤ 2 ^ (K + 1) := by
  have := two_pow_succ_eq K
  unfold caddPre; cases c <;> simp <;> omega

theorem run_condAddW (X : Tape.Store 68) {K a p : ℕ} (A : Fin 68) (ha : a < 2 ^ K)
    (hp : p < 2 ^ K) (hA : X A = wide K a) (hP : X tP = wide K p) (c : Bool)
    (hc : (hd (X tD1) = false ∧ hd (X tD2) = false) ↔ c = true) :
    run (condAdd tD1 tD2 tP A) X = Function.update X tP (wide K (caddPre a p c)) := by
  have := two_pow_succ_eq K
  rw [run_condAdd]
  congr 1
  by_cases h : c = true
  · simp only [hc.mpr h, and_self, ite_true, hP, hA, wide, caddPre, h]
    rw [carryOp_add_bitsBE (by omega)]
  · have h' : ¬ (hd (X tD1) = false ∧ hd (X tD2) = false) := fun h' => h (hc.mp h')
    simp only [h', ite_false, hP, caddPre, h, Bool.false_eq_true, Nat.add_zero]

theorem run_iHalf (s : Tape.Store 68) (T A : Fin 68) {K v t a p : ℕ} (hv : v < 2 ^ n)
    (ht : t < 2 ^ n) (ha : a < 2 ^ K) (hp : p < 2 ^ K)
    (hT1 : T ≠ tD1) (hT2 : T ≠ tD2) (hA1 : A ≠ tD1) (hA2 : A ≠ tD2) (hAP : A ≠ tP)
    (hV : s tV = Component.bitsBE (n + 1) v)
    (hT : s T = Component.bitsBE (n + 1) t) (hA : s A = wide K a) (hP : s tP = wide K p)
    (hTOP : s tTOP = topM K) (hLOW : s tLOW = lowM K) :
    run (iHalf T A) s = Function.update (Function.update (Function.update
      (Function.update s tD1 (subW n v t)) tD2 (subW n t v)) tDk
        (wide K (caddPre a p (decide (v = t)) / 2 ^ K))) tP
      (wide K (mfold K (caddPre a p (decide (v = t))))) := by
  have h1 : caddPre a p (decide (v = t)) + 2 ≤ 2 ^ (K + 1) := caddPre_lt ha hp _
  have c1 := condAdd_test hv ht
  simp only [iHalf, run_seqs_cons, run_seqs_nil, sub, run_prim, Prim.apply]
  simp (config := { decide := true }) only [Function.update_self, Function.update_idem,
    ne_eq, Function.update_of_ne hT1, Function.update_of_ne hT2, Function.update_of_ne,
    not_false_eq_true]
  generalize hX : Function.update (Function.update s tD1 (carryOp subBit (s tV) (s T)).2) tD2
    (carryOp subBit (s T) (s tV)).2 = X
  have xA : X A = wide K a := by subst hX; simp [Function.update_apply, hA1, hA2, hA]
  have xP : X tP = wide K p := by subst hX; simp [Function.update_apply, hP]
  have xc : (hd (X tD1) = false ∧ hd (X tD2) = false) ↔ decide (v = t) = true := by
    subst hX; simpa [Function.update_apply, hV, hT] using c1
  rw [run_condAddW X A ha hp xA xP _ xc]
  have hK := two_pow_succ_eq K
  rw [run_maddRest (by decide) (by decide) (by decide) (by decide) (by decide) (K := K)
    (x := caddPre a p (decide (v = t))) (by omega)
    (Function.update X tP (wide K (caddPre a p (decide (v = t))))) (by simp)
    (by subst hX; simp [Function.update_apply, hTOP])
    (by subst hX; simp [Function.update_apply, hLOW])]
  subst hX
  rw [Function.update_comm (show tP ≠ tDk by decide), Function.update_idem]
  simp only [hV, hT, subW]

theorem run_iAdd (s : Tape.Store 68) {K v t a p : ℕ} (hN2 : 2 * N < 2 ^ n) (hv : v < 2 * N)
    (ht : t < N) (ha : a < 2 ^ K) (hp : p < 2 ^ K) (hV : s tV = Component.bitsBE (n + 1) v)
    (hT : s tTt = Component.bitsBE (n + 1) t) (hTN : s tTN = Component.bitsBE (n + 1) (t + N))
    (hA : s tAw = wide K a) (hP : s tP = wide K p) (hTOP : s tTOP = topM K)
    (hLOW : s tLOW = lowM K) :
    run iAdd s = Function.update (Function.update (Function.update (Function.update
      (Function.update s tD1 (subW n v (t + N))) tD2 (subW n (t + N) v)) tAn
        (wide K (2 ^ K - 1 - a))) tDk
        (wide K (caddPre (2 ^ K - 1 - a) (mfold K (caddPre a p (decide (v = t))))
          (decide (v = t + N)) / 2 ^ K))) tP
      (wide K (mfold K (caddPre (2 ^ K - 1 - a) (mfold K (caddPre a p (decide (v = t))))
          (decide (v = t + N))))) := by
  have hK := two_pow_succ_eq K
  have h1 : caddPre a p (decide (v = t)) + 2 ≤ 2 ^ (K + 1) := caddPre_lt ha hp _
  have hm1 : mfold K (caddPre a p (decide (v = t))) < 2 ^ K := mfold_lt h1
  have hv' : v < 2 ^ n := by omega
  have ht' : t < 2 ^ n := by omega
  have htN : t + N < 2 ^ n := by omega
  simp only [iAdd, run_seqs_cons, run_seqs_nil, run_prim, Prim.apply]
  rw [run_iHalf s tTt tAw hv' ht' ha hp (by decide) (by decide) (by decide) (by decide)
    (by decide) hV hT hA hP hTOP hLOW]
  generalize hX : Function.update (Function.update (Function.update (Function.update s tD1
    (subW n v t)) tD2 (subW n t v)) tDk (wide K (caddPre a p (decide (v = t)) / 2 ^ K))) tP
      (wide K (mfold K (caddPre a p (decide (v = t))))) = X
  have xA : X tAw = wide K a := by subst hX; simp [Function.update_apply, hA]
  have xL : X tLOW = lowM K := by subst hX; simp [Function.update_apply, hLOW]
  rw [xA]
  generalize hY : Function.update (Function.update X tAn (wide K a)) tAn
    (carryOp xorOp (Function.update X tAn (wide K a) tAn)
      (Function.update X tAn (wide K a) tLOW)).2 = Y
  have yAn : Y tAn = wide K (2 ^ K - 1 - a) := by
    subst hY; simp [Function.update_apply, xL, carryOp_xorOp_low ha]
  rw [run_iHalf Y tTN tAn hv' htN (by omega) hm1 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by subst hY hX; simp [Function.update_apply, hV])
    (by subst hY hX; simp [Function.update_apply, hTN]) yAn
    (by subst hY hX; simp [Function.update_apply])
    (by subst hY hX; simp [Function.update_apply, hTOP])
    (by subst hY hX; simp [Function.update_apply, hLOW])]
  have hYe : Y = Function.update X tAn (wide K (2 ^ K - 1 - a)) := by
    rw [← yAn]; subst hY; rw [Function.update_idem]; simp
  rw [hYe]
  subst hX
  store_eq

theorem run_iOff (X : Tape.Store 68) {nk o : ℕ} (h2N : 2 * N < 2 ^ n) (hnk : nk < 2 * N)
    (ho : o < 2 * N) (hZw : X tZw = Component.bitsBE (n + 1) 0) (hNK : X tNK = Component.bitsBE (n + 1) nk)
    (hO : X tO = Component.bitsBE (n + 1) o) (hM2 : X tM2 = Component.bitsBE (n + 1) (2 * N)) :
    run iOff X = Function.update (Function.update (Function.update (Function.update X
      tNKs (Component.bitsBE (n + 1) (if X tC2 = [] then 0 else nk))) tDp [])
        tO (Component.bitsBE (n + 1) ((o + if X tC2 = [] then 0 else nk) % (2 * N)))) tC2 (X tC2).tail := by
  simp only [iOff, run_seqs_cons, run_seqs_nil, run_ifBlank]
  have key : (if X tC2 = [] then run (.prim (.copy tNKs tZw)) X else run (.prim (.copy tNKs tNK)) X) =
      Function.update X tNKs (Component.bitsBE (n + 1) (if X tC2 = [] then 0 else nk)) := by
    split_ifs <;> simp [hZw, hNK]
  rw [key]
  rw [run_addModB' (by decide) (by decide) (by decide) _ (n := n) (a := o)
    (b := if X tC2 = [] then 0 else nk) (m := 2 * N)
    (by simp [hO]) (by simp) (by simp [hM2]) h2N ho (by split_ifs <;> omega)]
  simp only [run_tail]
  store_eq

theorem run_iClr (X : Tape.Store 68) :
    run iClr X = Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (Function.update X
      tEw (List.replicate (X tEw).length false)) tAw (List.replicate (X tAw).length false))
      tV (List.replicate (X tV).length false)) tD1 (List.replicate (X tD1).length false))
      tD2 (List.replicate (X tD2).length false)) tAn (List.replicate (X tAn).length false))
      tDk (List.replicate (X tDk).length false)) tNKs (List.replicate (X tNKs).length false) := by
  simp (config := { decide := true }) only [iClr, run_seqs_cons, run_seqs_nil, run_setZero,
    Function.update_of_ne, ne_eq, not_false_eq_true]

theorem run_iLoad (X : Tape.Store 68) (hCl : X tCl = [])
    (hE : (X tTw).length ≤ (X tEw).length) (hTE : (X tTw).length ≤ (X tTE).length)
    (hA : (X tTa).length ≤ (X tAw).length) (hTA : (X tTa).length ≤ (X tTA).length) :
    run iLoad X = Function.update (Function.update (Function.update (Function.update X
      tEw ((X tEw).drop (X tTw).length ++ (X tTE).take (X tTw).length))
      tTE (rot (X tTw).length (X tTE)))
      tAw ((X tAw).drop (X tTa).length ++ (X tTA).take (X tTa).length))
      tTA (rot (X tTa).length (X tTA)) := by
  simp only [iLoad, run_seq]
  rw [run_loadG (by decide) (by decide) (by decide) X hCl hE hTE]
  rw [run_loadG (by decide) (by decide) (by decide) _ (by simp [hCl]) (by simpa using hA)
    (by simpa using hTA)]
  simp only [Function.update_apply]
  store_eq

/-- The value `V` of an entry. -/
def vI (N e o : ℕ) (f : Bool) : ℕ := ((e + o) % (2 * N) + (if f then N else 0)) % (2 * N)

/-- The accumulator after an entry. -/
def pI (K a p v t N : ℕ) : ℕ :=
  mfold K (caddPre (2 ^ K - 1 - a) (mfold K (caddPre a p (decide (v = t)))) (decide (v = t + N)))

theorem vI_lt {N e o : ℕ} (hN : 0 < N) (f : Bool) : vI N e o f < 2 * N :=
  Nat.mod_lt _ (by omega)

theorem pI_lt {K a p v t N : ℕ} (ha : a < 2 ^ K) (hp : p < 2 ^ K) : pI K a p v t N < 2 ^ K := by
  have h1 : caddPre a p (decide (v = t)) + 2 ≤ 2 ^ (K + 1) := caddPre_lt ha hp _
  have hm1 : mfold K (caddPre a p (decide (v = t))) < 2 ^ K := mfold_lt h1
  exact mfold_lt (caddPre_lt (by omega) hm1 _)

theorem run_iBody (X : Tape.Store 68) {K e a o p t nk : ℕ} (hN : 0 < N) (h2N : 2 * N < 2 ^ n)
    (he : e < 2 * N) (ha : a < 2 ^ K) (ho : o < 2 * N) (hp : p < 2 ^ K) (ht : t < N)
    (hnk : nk < 2 * N) (hCl : X tCl = [])
    (hTw : (X tTw).length = n + 1) (hTa : (X tTa).length = K + 1)
    (hTEl : n + 1 ≤ (X tTE).length) (hTE : (X tTE).take (n + 1) = Component.bitsBE (n + 1) e)
    (hTAl : K + 1 ≤ (X tTA).length) (hTA : (X tTA).take (K + 1) = wide K a)
    (hEw : X tEw = List.replicate (n + 1) false) (hAw : X tAw = List.replicate (K + 1) false)
    (hV : X tV = List.replicate (n + 1) false) (hD1 : X tD1 = List.replicate (n + 1) false)
    (hD2 : X tD2 = List.replicate (n + 1) false) (hNKs : X tNKs = List.replicate (n + 1) false)
    (hAn : X tAn = List.replicate (K + 1) false) (hDk : X tDk = List.replicate (K + 1) false)
    (hDs : X tDs = []) (hDp : X tDp = [])
    (hO : X tO = Component.bitsBE (n + 1) o) (hM2 : X tM2 = Component.bitsBE (n + 1) (2 * N))
    (hNw : X tNw = Component.bitsBE (n + 1) N) (hT : X tTt = Component.bitsBE (n + 1) t)
    (hTN : X tTN = Component.bitsBE (n + 1) (t + N)) (hZw : X tZw = Component.bitsBE (n + 1) 0)
    (hNK : X tNK = Component.bitsBE (n + 1) nk) (hP : X tP = wide K p)
    (hTOP : X tTOP = topM K) (hLOW : X tLOW = lowM K) :
    run iBody X = Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update X
        tTE (rot (n + 1) (X tTE))) tTA (rot (K + 1) (X tTA)))
        tO (Component.bitsBE (n + 1) ((o + if X tC2 = [] then 0 else nk) % (2 * N))))
        tC2 (X tC2).tail) tZ (X tZ).tail)
        tP (wide K (pI K a p (vI N e o (hd (X tZ))) t N)) := by
  simp only [iBody, run_seqs_cons, run_seqs_nil]
  rw [run_iLoad X hCl (by simp [hTw, hEw]) (by omega) (by simp [hTa, hAw]) (by omega)]
  simp only [hTw, hTa, hEw, hAw, List.drop_replicate, Nat.sub_self, List.replicate_zero,
    List.nil_append, hTE, hTA]
  rw [run_iV _ (n := n) (N := N) h2N he ho (by simp) (by simp [hO]) (by simp [hM2])
    (by simp [hNw])]
  have hv := vI_lt (e := e) (o := o) hN (hd (X tZ))
  have e1 : ((e + o) % (2 * N) + (if hd (X tZ) then N else 0)) % (2 * N) =
      vI N e o (hd (X tZ)) := rfl
  simp only [Function.update_of_ne (show tZ ≠ tTE by decide),
    Function.update_of_ne (show tZ ≠ tTA by decide), Function.update_of_ne (show tZ ≠ tEw by decide),
    Function.update_of_ne (show tZ ≠ tAw by decide), e1]
  rw [run_iAdd _ (n := n) (N := N) h2N hv ht ha hp (by simp) (by simp [hT]) (by simp [hTN])
    (by simp) (by simp [hP]) (by simp [hTOP]) (by simp [hLOW])]
  rw [run_iOff _ (n := n) (N := N) h2N hnk ho (by simp [hZw]) (by simp [hNK]) (by simp [hO])
    (by simp [hM2])]
  rw [run_iClr]
  funext t'
  fin_cases t' <;> simp [Function.update_apply, hEw, hAw, hV, hD1, hD2, hNKs, hAn, hDk, hDs, hDp,
    pI, wide]

end

end SigabaNeo.Circuit.RingOps.LutTM

import SigabaNeoStd.Machines.ComponentMachine.RingArithmetic.Loops

/-!
# Element loops modulo `2^K − 1`

* `macB Cw W P B R D TOP LOW`: the scalar multiply-accumulate `P := P + B · R` modulo `2^K − 1`
  by Horner's rule over the `K` bits of the register `R` (most significant first): `K` rounds of a
  doubling and a conditional addition (`run_macB`). Since `2^K = 1`, starting from `P` instead of
  `0` adds `P`: the value is `hornerV K b p r = 2^K p + b r` modulo `2^K − 1`
  (`cast_hornerV`).
* `elemLoop Ce U Cw W Q S P B D f op`: for each of the `E = |U|` blocks of `K = |W|` bits of the
  queue `Q`, and the block of the rotating source `S` at the same position, run `op` on the wide
  registers `P` (the queue block) and `B` (the source block); the queue then holds the results
  (`run_elemLoop`). It is a register swapped with the head of the queue: the result of each block
  goes to the end of the queue as the next block arrives, and a last swap flushes the register.
  `op` is described by its value function `F` (`P := F v b`); it may write the scratch register
  `D`, which is cleared after it.
-/

namespace SigabaNeo.ComponentMachines.RingArithmetic

open SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog

variable {k : ℕ}

/-! ### The scalar multiply-accumulate -/

/-- One Horner round: double, add `b` if the bit is set. -/
def hstepV (K b v : ℕ) (bit : Bool) : ℕ := mfold K (mfold K (v + v) + bit.toNat * b)

/-- Horner's rule over the bits `r`, from `p`. -/
def hornerV (K b p : ℕ) (r : List Bool) : ℕ := r.foldl (hstepV K b) p

theorem hstepV_lt {K b v : ℕ} (hb : b < 2 ^ K) (hv : v < 2 ^ K) (bit : Bool) :
    hstepV K b v bit < 2 ^ K := by
  have hp := two_pow_succ_eq K
  have h1 := mfold_lt (K := K) (x := v + v) (by omega)
  exact mfold_lt (by cases bit <;> simp <;> omega)

theorem hornerV_lt {K b : ℕ} (hb : b < 2 ^ K) : ∀ (r : List Bool) {p : ℕ}, p < 2 ^ K →
    hornerV K b p r < 2 ^ K
  | [], _, hp => hp
  | bit :: r, _, hp => hornerV_lt hb r (hstepV_lt hb hp bit)

theorem cast_hornerV (K b : ℕ) : ∀ (r : List Bool) (p : ℕ),
    ((hornerV K b p r : ℕ) : ZMod (2 ^ K - 1)) =
      (2 : ZMod (2 ^ K - 1)) ^ r.length * (p : ZMod (2 ^ K - 1)) +
        (b : ZMod (2 ^ K - 1)) * (bitsVal r : ZMod (2 ^ K - 1))
  | [], p => by simp [hornerV, bitsVal]
  | bit :: r, p => by
    have ih := cast_hornerV K b r (hstepV K b p bit)
    simp only [hornerV, List.foldl_cons] at ih ⊢
    rw [ih, hstepV, cast_mfold, Nat.cast_add, cast_mfold]
    simp only [bitsVal, List.length_cons, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, pow_succ]
    cases bit <;> simp <;> ring

/-- With `K` bits: `p + b r` modulo `2^K − 1`. -/
theorem cast_hornerV_K {K b p : ℕ} {r : List Bool} (hr : r.length = K) :
    ((hornerV K b p r : ℕ) : ZMod (2 ^ K - 1)) =
      (p : ZMod (2 ^ K - 1)) + (b : ZMod (2 ^ K - 1)) * (bitsVal r : ZMod (2 ^ K - 1)) := by
  rw [cast_hornerV, hr]
  have : (2 : ZMod (2 ^ K - 1)) ^ K = 1 := by
    have := cast_two_pow_M K; push_cast at this; exact this
  rw [this, one_mul]

/-- One round of the multiply-accumulate. -/
def macStep (P B R D TOP LOW : Fin k) : Prog k :=
  .seq (dblB P D TOP LOW) (.seq (cmaddB R P B D TOP LOW) (.seq (push R R) (setZero D)))

/-- `P := P + B · R` modulo `2^K − 1`, `K = |W|`. -/
def macB (Cw W P B R D TOP LOW : Fin k) : Prog k := cloop Cw W (macStep P B R D TOP LOW)

section Mac

variable {Cw W P B R D TOP LOW : Fin k}

theorem run_macB (h1 : Cw ≠ P) (h2 : Cw ≠ R) (h3 : Cw ≠ D) (h4 : P ≠ B) (h5 : P ≠ D)
    (h6 : P ≠ TOP) (h7 : P ≠ LOW) (h8 : D ≠ TOP) (h9 : D ≠ LOW) (h10 : P ≠ R) (h11 : R ≠ D)
    (h12 : R ≠ B) (h13 : R ≠ TOP) (h14 : R ≠ LOW) (h15 : D ≠ B)
    (h16 : Cw ≠ B) (h17 : Cw ≠ TOP) (h18 : Cw ≠ LOW)
    {K p b : ℕ} (hp : p < 2 ^ K) (hb : b < 2 ^ K) (s : Store k) (hC : s Cw = [])
    (hW : (s W).length = K) (hR : (s R).length = K)
    (hP : s P = wide K p) (hB : s B = wide K b) (hD : s D = wide K 0) (hT : s TOP = topM K)
    (hL : s LOW = lowM K) :
    run (macB Cw W P B R D TOP LOW) s = Function.update s P (wide K (hornerV K b p (s R))) := by
  let G : ℕ → Store k := fun j => Function.update (Function.update s
    P (wide K (hornerV K b p ((s R).take j)))) R (rot j (s R))
  have hGK : G (s W).length = Function.update s P (wide K (hornerV K b p (s R))) := by
    simp only [G, hW, ← hR, List.take_length, rot_length, Function.update_eq_self_iff]
    simp [Function.update_of_ne (Ne.symm h10)]
  rw [← hGK]
  refine run_cloop Cw W _ G s
    (by simp only [G, List.take_zero, rot_zero, hornerV, List.foldl_nil, ← hP, Function.update_eq_self]) (by simp [G, h1, h2, hC])
    fun j hj w => ?_
  have hj' : j < (s R).length := by omega
  obtain ⟨v, hv⟩ : ∃ v, hornerV K b p ((s R).take j) = v := ⟨_, rfl⟩
  have hvl : v < 2 ^ K := hv ▸ hornerV_lt hb _ hp
  have tP : (Function.update (G j) Cw w) P = wide K v := by simp [G, Ne.symm h1, h10, hv]
  have tB : (Function.update (G j) Cw w) B = wide K b := by
    simp [G, Ne.symm h4, Ne.symm h12, hB, Ne.symm h16]
  have tT : (Function.update (G j) Cw w) TOP = topM K := by
    simp [G, Ne.symm h6, Ne.symm h13, hT, Ne.symm h17]
  have tL : (Function.update (G j) Cw w) LOW = lowM K := by
    simp [G, Ne.symm h7, Ne.symm h14, hL, Ne.symm h18]
  have tR : (Function.update (G j) Cw w) R = rot j (s R) := by simp [G, Ne.symm h2]
  simp only [macStep, run_seq]
  rw [run_dblB h5 h6 h7 h8 h9 hvl _ tP tT tL]
  have hm := mfold_lt (K := K) (x := v + v) (by have := two_pow_succ_eq K; omega)
  rw [run_cmaddB h4 h5 h6 h7 h8 h9 h10 hm hb _ (by simp)
    (by simp [Ne.symm h15, Ne.symm h4, tB]) (by simp [Ne.symm h8, Ne.symm h6, tT])
    (by simp [Ne.symm h9, Ne.symm h7, tL])]
  have eV : hornerV K b p ((s R).take (j + 1)) =
      mfold K (mfold K (v + v) + (hd ((s R).drop j)).toNat * b) := by
    rw [take_succ_hd hj']
    simp only [hornerV, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [show List.foldl (hstepV K b) p ((s R).take j) = v from hv]; rfl
  have eR := rot_succ hj'
  rw [hd_rot hj'] at eR
  simp only [run_push, run_setZero, Function.update_apply]
  funext u
  simp only [G, Function.update_apply, eV]
  by_cases hu1 : u = D
  · subst hu1; simp [h11, h11.symm, h5.symm, h3.symm, hD, wide_zero]
  by_cases hu2 : u = R
  · subst hu2; simp [hu1, h10.symm, h2.symm, h11, hd_rot hj', eR]
  by_cases hu3 : u = P
  · subst hu3; simp [hu1, hu2, h1.symm, hd_rot hj', h10, h10.symm, h5, h11, h2.symm, hv]
  by_cases hu4 : u = Cw
  · subst hu4; simp [hu1, hu2, hu3]
  simp [hu1, hu2, hu3, hu4]

theorem noGrow_macB : (macB Cw W P B R D TOP LOW).NoGrow := rfl

theorem cnt_macStep (M : ℕ) (t : Store k) :
    cnt M (macStep P B R D TOP LOW) t = 14 * (2 * M + 3) + 4 := by
  simp only [macStep, dblB, cmaddB, maddRest, push, sin, setZero, add, cnt, Prim.pad, ite_self]
  ring

theorem cnt_macB (M : ℕ) (s : Store k) (hw : 0 < (s W).length) :
    cnt M (macB Cw W P B R D TOP LOW) s = 2 * M + 4 + (s W).length * (30 * M + 50) := by
  rw [macB, cnt_cloop_const M Cw W _ _ (cnt_macStep M) s hw]; ring

end Mac

/-! ### Wide registers and blocks -/

theorem wide_of_lt {K v : ℕ} (hv : v < 2 ^ K) : wide K v = false :: Component.bitsBE K v := by
  rw [wide, bitsBE_succ, Nat.testBit_eq_false_of_lt hv]

theorem push_wide {K v : ℕ} (hv : v < 2 ^ K) :
    (wide K v ++ [hd (wide K v)]).tail = Component.bitsBE K v ++ [false] := by
  rw [wide_of_lt hv]; rfl

theorem cons_false_eq_wide {K : ℕ} {l : List Bool} (hl : l.length = K) :
    false :: l = wide K (bitsVal l) := wide_eq (by simp [hl]) (by simp)

theorem bitsVal_bitsBE_of_lt {K v : ℕ} (hv : v < 2 ^ K) : bitsVal (Component.bitsBE K v) = v := by
  rw [bitsVal_bitsBE, Nat.mod_eq_of_lt hv]

/-- The value of block `e` of `K` bits of a word. -/
def blk (K e : ℕ) (l : List Bool) : ℕ := bitsVal ((l.drop (e * K)).take K)

theorem blk_lt (K e : ℕ) (l : List Bool) : blk K e l < 2 ^ K := by
  have := bitsVal_lt ((l.drop (e * K)).take K)
  exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by simp))

/-! ### The element loop -/

/-- One element: rotate `P` to put its value first, swap it with the head of `Q`, load the
source block into `B`, run `op`, clear `B` and `D`. -/
def elemBody (Cw W Q S P B D f : Fin k) (op : Prog k) : Prog k :=
  .seq (push P P) (.seq (swapG Cw W Q P f) (.seq (loadG Cw W B S)
    (.seq op (.seq (setZero B) (setZero D)))))

/-- The element loop over the `|U|` blocks, then the last swap. -/
def elemLoop (Ce U Cw W Q S P B D f : Fin k) (op : Prog k) : Prog k :=
  .seq (cloop Ce U (elemBody Cw W Q S P B D f op)) (.seq (push P P) (swapG Cw W Q P f))

/-- The register after element `j`: `0` before the first. -/
def rres (F : ℕ → ℕ → ℕ) (K : ℕ) (q x : List Bool) : ℕ → ℕ
  | 0 => 0
  | i + 1 => F (blk K i q) (blk K i x)

theorem rres_lt {F : ℕ → ℕ → ℕ} {K : ℕ} (hF : ∀ v b, v < 2 ^ K → b < 2 ^ K → F v b < 2 ^ K)
    (q x : List Bool) : ∀ i, rres F K q x i < 2 ^ K
  | 0 => Nat.two_pow_pos K
  | i + 1 => hF _ _ (blk_lt _ _ _) (blk_lt _ _ _)

theorem length_flat_bitsBE (K : ℕ) (g : ℕ → ℕ) (j : ℕ) :
    ((List.range j).flatMap fun i => Component.bitsBE K (g i)).length = j * K := by
  induction j with
  | zero => simp
  | succ j ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp; ring

section Loop

variable {Ce U Cw W Q S P B D f : Fin k} {op : Prog k}

set_option maxHeartbeats 2000000 in
theorem run_elemLoop (hnd : [Ce, U, Cw, W, Q, S, P, B, D, f].Nodup)
    {K E : ℕ} (hE : 0 < E) {F : ℕ → ℕ → ℕ} {dv : ℕ → ℕ → List Bool}
    (hF : ∀ v b, v < 2 ^ K → b < 2 ^ K → F v b < 2 ^ K) (hdv : ∀ v b, (dv v b).length = K + 1)
    (s : Store k)
    (hop : ∀ (t : Store k) (v b : ℕ), v < 2 ^ K → b < 2 ^ K →
      (∀ i, i ≠ Q → i ≠ S → i ≠ P → i ≠ B → i ≠ Ce → t i = s i) → t P = wide K v →
      t B = wide K b →
      run op t = Function.update (Function.update t D (dv v b)) P (wide K (F v b)))
    (hCe : s Ce = []) (hCw : s Cw = []) (hf : s f = []) (hW : (s W).length = K)
    (hU : (s U).length = E) (hQ : (s Q).length = E * K) (hS : (s S).length = E * K)
    (hP : s P = wide K 0) (hB : s B = wide K 0) (hD : s D = wide K 0) :
    run (elemLoop Ce U Cw W Q S P B D f op) s = Function.update s Q
      ((List.range E).flatMap fun i => Component.bitsBE K (F (blk K i (s Q)) (blk K i (s S)))) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hCeU, hCeCw, hCeW, hCeQ, hCeS, hCeP, hCeB, hCeD, hCef⟩, ⟨hUCw, hUW, hUQ, hUS, hUP, hUB, hUD, hUf⟩, ⟨hCwW, hCwQ, hCwS, hCwP, hCwB, hCwD, hCwf⟩, ⟨hWQ, hWS, hWP, hWB, hWD, hWf⟩, ⟨hQS, hQP, hQB, hQD, hQf⟩, ⟨hSP, hSB, hSD, hSf⟩, ⟨hPB, hPD, hPf⟩, ⟨hBD, hBf⟩, hDf, -⟩ := hnd
  have hUCe := Ne.symm hCeU; have hCwCe := Ne.symm hCeCw; have hWCe := Ne.symm hCeW; have hQCe := Ne.symm hCeQ; have hSCe := Ne.symm hCeS; have hPCe := Ne.symm hCeP; have hBCe := Ne.symm hCeB; have hDCe := Ne.symm hCeD; have hfCe := Ne.symm hCef; have hCwU := Ne.symm hUCw; have hWU := Ne.symm hUW; have hQU := Ne.symm hUQ; have hSU := Ne.symm hUS; have hPU := Ne.symm hUP; have hBU := Ne.symm hUB; have hDU := Ne.symm hUD; have hfU := Ne.symm hUf; have hWCw := Ne.symm hCwW; have hQCw := Ne.symm hCwQ; have hSCw := Ne.symm hCwS; have hPCw := Ne.symm hCwP; have hBCw := Ne.symm hCwB; have hDCw := Ne.symm hCwD; have hfCw := Ne.symm hCwf; have hQW := Ne.symm hWQ; have hSW := Ne.symm hWS; have hPW := Ne.symm hWP; have hBW := Ne.symm hWB; have hDW := Ne.symm hWD; have hfW := Ne.symm hWf; have hSQ := Ne.symm hQS; have hPQ := Ne.symm hQP; have hBQ := Ne.symm hQB; have hDQ := Ne.symm hQD; have hfQ := Ne.symm hQf; have hPS := Ne.symm hSP; have hBS := Ne.symm hSB; have hDS := Ne.symm hSD; have hfS := Ne.symm hSf; have hBP := Ne.symm hPB; have hDP := Ne.symm hPD; have hfP := Ne.symm hPf; have hDB := Ne.symm hBD; have hfB := Ne.symm hBf; have hfD := Ne.symm hDf
  have hrl := rres_lt hF (s Q) (s S)
  let fl : ℕ → List Bool := fun j => (List.range j).flatMap fun i =>
    Component.bitsBE K (rres F K (s Q) (s S) i)
  let G : ℕ → Store k := fun j => Function.update (Function.update (Function.update s
    Q ((s Q).drop (j * K) ++ fl j)) S (rot (j * K) (s S))) P
      (wide K (rres F K (s Q) (s S) j))
  have hloop : run (cloop Ce U (elemBody Cw W Q S P B D f op)) s = G E := by
    rw [← hU]
    refine run_cloop Ce U _ G s ?_ (by simp [G, hCeQ, hCeS, hCeP, hCe]) fun j hj w => ?_
    · simp only [G, Nat.zero_mul, List.drop_zero, rot_zero, fl, List.range_zero,
        List.flatMap_nil, List.append_nil]
      rw [show rres F K (s Q) (s S) 0 = 0 from rfl, ← hP]
      simp
    rw [hU] at hj
    have hjK : j * K + K ≤ E * K := by
      have := Nat.mul_le_mul_right K (show j + 1 ≤ E by omega); rw [Nat.succ_mul] at this
      exact this
    have hQd : K ≤ ((s Q).drop (j * K)).length := by simp [hQ]; omega
    have hlfl : ∀ j, (fl j).length = j * K := fun j => length_flat_bitsBE K _ j
    set rj := rres F K (s Q) (s S) j with hrj
    set bq := ((s Q).drop (j * K)).take K with hbq
    set bs := ((s S).drop (j * K)).take K with hbs
    have hbql : bq.length = K := by simp [hbq]; omega
    have hbsl : bs.length = K := by simp [hbs, hS]; omega
    -- the store before `op`
    have e3 : run (loadG Cw W B S) (run (swapG Cw W Q P f) (run (push P P)
        (Function.update (G j) Ce w))) = Function.update (Function.update (Function.update
          (Function.update (Function.update s Q ((s Q).drop ((j + 1) * K) ++ fl (j + 1))) S
            (rot ((j + 1) * K) (s S))) P (wide K (bitsVal bq))) Ce w) B (wide K (bitsVal bs)) := by
      rw [run_push]
      rw [run_swapG hCwQ hCwP hCwf hQP hQf hPf _ (by simp [G, hCwCe, hCwQ, hCwS, hCwP, hCw])
        (by simp [G, hfCe, hfQ, hfS, hfP, hf]) (by simp [G, hW, hPCe, hWP, hWCe, hWQ, hWS])
        (by simp [G, hW, hQCe, hWP, hWCe, hWQ, hWS, hQP, hQS, hlfl]; omega)]
      rw [run_loadG hCwB hCwS hBS _ (by simp [hCwQ, hCwP, hCwCe, hCwS, hCw, G])
        (by simp [G, hW, hBQ, hBP, hBCe, hBS, hWQ, hWP, hWCe, hWS, hB])
        (by simp [G, hW, hSQ, hSP, hSCe, hWQ, hWP, hWCe, hWS, hS, rot]; omega)]
      simp only [G, Function.update_apply, hW, hPCe, hQCe, hSCe, hBCe, hQP, hPQ, hSP, hPS, hQS,
        hSQ, hBQ, hBP, hBS, hWQ, hWP, hWS, hWCe, if_true, if_false, push_wide (hrl j), hB]
      have eQ : ((s Q).drop (j * K) ++ fl j).drop K ++ (Component.bitsBE K rj ++ [false]).take K =
          (s Q).drop ((j + 1) * K) ++ fl (j + 1) := by
        rw [List.drop_append_of_le_length hQd, List.drop_drop, List.take_left' (by simp)]
        simp only [fl, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.append_assoc, Nat.succ_mul]
        rfl
      have eP : (Component.bitsBE K rj ++ [false]).drop K ++ ((s Q).drop (j * K) ++ fl j).take K =
          wide K (bitsVal bq) := by
        rw [List.drop_left' (by simp), List.take_append_of_le_length hQd]
        exact cons_false_eq_wide hbql
      have eB : (wide K 0).drop K ++ (rot (j * K) (s S)).take K = wide K (bitsVal bs) := by
        rw [wide_zero, List.drop_replicate, show K + 1 - K = 1 by omega, take_rot (by omega)]
        exact cons_false_eq_wide hbsl
      have eS : rot K (rot (j * K) (s S)) = rot ((j + 1) * K) (s S) := by
        rw [rot_rot (by omega), Nat.succ_mul]
      rw [eQ, eP, eB, eS]
      funext u; simp only [Function.update_apply]
      split_ifs <;> first | rfl | contradiction | (subst_vars; first | rfl | contradiction)
    simp only [elemBody, run_seq]
    rw [e3]
    rw [hop _ (bitsVal bq) (bitsVal bs) (bitsVal_lt _ |>.trans_le (by rw [hbql]))
      (bitsVal_lt _ |>.trans_le (by rw [hbsl])) (fun i h1 h2 h3 h4 h5 => by
        simp [h1, h2, h3, h4, h5]) (by simp [hPB, hPCe]) (by simp)]
    simp only [run_setZero, Function.update_apply]
    have eR : rres F K (s Q) (s S) (j + 1) = F (bitsVal bq) (bitsVal bs) := rfl
    show _ = Function.update (Function.update (Function.update (Function.update s
      Q ((s Q).drop ((j + 1) * K) ++ fl (j + 1))) S (rot ((j + 1) * K) (s S))) P
        (wide K (rres F K (s Q) (s S) (j + 1)))) Ce w
    rw [eR]
    funext u
    simp only [Function.update_apply]
    split_ifs <;> first | rfl | contradiction |
      (subst_vars; first | rfl | contradiction | simp [hdv, wide_zero, hD, hB])
  clear hop
  simp only [elemLoop, run_seq, hloop]
  obtain ⟨E', rfl⟩ : ∃ E', E = E' + 1 := ⟨E - 1, by omega⟩
  have hfl : fl (E' + 1) = Component.bitsBE K 0 ++ (List.range E').flatMap fun i =>
      Component.bitsBE K (rres F K (s Q) (s S) (i + 1)) := by
    simp only [fl, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]; rfl
  rw [run_push]
  rw [run_swapG hCwQ hCwP hCwf hQP hQf hPf _ (by simp [G, hCwQ, hCwS, hCwP, hCw])
    (by simp [G, hfQ, hfS, hfP, hf]) (by simp [G, hW, hWP, hWQ, hWS])
    (by simp [G, hW, hWP, hWQ, hWS, hQP, hQS, hfl]; omega)]
  simp only [G, Function.update_apply, hW, hQP, hPQ, hSP, hPS, hQS, hSQ, hWQ, hWP, hWS, ite_true,
    ite_false, push_wide (hrl _), hQ, List.drop_length, List.nil_append, List.drop_eq_nil_of_le,
    le_refl, hfl]
  simp only [List.drop_left' (Component.length_bitsBE K 0),
    List.drop_left' (Component.length_bitsBE K (rres F K (s Q) (s S) (E' + 1))),
    List.take_left' (Component.length_bitsBE K 0),
    List.take_left' (Component.length_bitsBE K (rres F K (s Q) (s S) (E' + 1))), List.singleton_append, List.cons_append,
    List.nil_append]
  rw [← wide_of_lt (Nat.two_pow_pos K), ← hP]
  have eL : ((List.range E').flatMap fun i => Component.bitsBE K (rres F K (s Q) (s S) (i + 1))) ++
      Component.bitsBE K (rres F K (s Q) (s S) (E' + 1)) =
      (List.range (E' + 1)).flatMap fun i => Component.bitsBE K (F (blk K i (s Q)) (blk K i (s S))) := by
    rw [List.range_succ, List.flatMap_append]; simp; rfl
  rw [eL, show (E' + 1) * K = (s S).length from hS.symm, rot_length]
  funext u; simp only [Function.update_apply]
  split_ifs <;> first | rfl | contradiction | (subst_vars; first | rfl | contradiction)

/-- The steps of one element, with every sweep charged `M`. -/
def cBody (M K Rop : ℕ) : ℕ := 10 * M + 18 + K * (18 * M + 33) + Rop

/-- The steps of the element loop, with every sweep charged `M`. -/
def cElem (M K E Rop : ℕ) : ℕ :=
  2 * M + 4 + E * (2 * M + 4 + cBody M K Rop) + (4 * M + 8 + K * (12 * M + 21))

theorem cnt_elemLoop (M : ℕ) (hCeW : Ce ≠ W) (hCwW : Cw ≠ W) (hPW : P ≠ W) (hQW : Q ≠ W)
    (hBW : B ≠ W) (hSW : S ≠ W) (hDW : D ≠ W) (hfW : f ≠ W) (hop : op.Preserves W)
    (hc : op.CoinFree) {K E Rop : ℕ} (s : Store k) (hW : (s W).length = K) (hK : 0 < K)
    (hU : (s U).length = E) (hE : 0 < E)
    (hcop : ∀ t : Store k, t W = s W → cnt M op t = Rop) :
    cnt M (elemLoop Ce U Cw W Q S P B D f op) s = cElem M K E Rop := by
  have pb : (elemBody Cw W Q S P B D f op).Preserves W := by
    simp [elemBody, swapG, loadG, cloop, swapStep, loadStep, push, sin, takeHead, setZero,
      Prog.Preserves, Prim.writes, hCwW.symm, hPW.symm, hQW.symm, hBW.symm, hSW.symm, hDW.symm, hfW.symm, hop, hCwW, hPW, hQW, hBW, hSW, hDW, hfW]
  have cb : (elemBody Cw W Q S P B D f op).CoinFree := by
    simp only [elemBody, swapG, loadG, cloop, swapStep, loadStep, push, sin, takeHead, setZero,
      Prog.CoinFree, coinFreeB, Bool.and_eq_true] at hc ⊢
    simp [hc]
  have hbody : ∀ t : Store k, t W = s W → cnt M (elemBody Cw W Q S P B D f op) t =
      cBody M K Rop := by
    intro t ht
    have hpos : 0 < (t W).length := by rw [ht, hW]; exact hK
    have pp : (push P P : Prog k).Preserves W := by simp [push, sin, Prog.Preserves, Prim.writes, hCwW.symm, hPW.symm, hQW.symm, hBW.symm, hSW.symm, hDW.symm, hfW.symm, hPW]
    have ps : (swapG Cw W Q P f).Preserves W := by
      simp [swapG, cloop, swapStep, push, sin, takeHead, Prog.Preserves, Prim.writes, hCwW.symm, hPW.symm, hQW.symm, hBW.symm, hSW.symm, hDW.symm, hfW.symm, hCwW, hPW,
        hQW, hfW]
    have pl : (loadG Cw W B S).Preserves W := by
      simp [loadG, cloop, loadStep, push, sin, Prog.Preserves, Prim.writes, hCwW.symm, hPW.symm, hQW.symm, hBW.symm, hSW.symm, hDW.symm, hfW.symm, hCwW, hBW, hSW]
    set t1 := run (push P P) t
    have e1 : t1 W = t W := run_eq_of_preserves (push P P) rfl pp t
    set t2 := run (swapG Cw W Q P f) t1
    have e2 : t2 W = t W := (run_eq_of_preserves (swapG Cw W Q P f) rfl ps t1).trans e1
    set t3 := run (loadG Cw W B S) t2
    have e3 : t3 W = t W := (run_eq_of_preserves (loadG Cw W B S) rfl pl t2).trans e2
    have e : cnt M (elemBody Cw W Q S P B D f op) t = cnt M (push P P) t +
        (cnt M (swapG Cw W Q P f) t1 + (cnt M (loadG Cw W B S) t2 +
          (cnt M op t3 + ((2 * M + 3) + (2 * M + 3))))) := by
      simp [elemBody, cnt, setZero, Prim.pad, t1, t2, t3]
    rw [e, cnt_swapG M _ _ _ _ _ _ (by rw [e1]; exact hpos),
      cnt_loadG M _ _ _ _ _ (by rw [e2]; exact hpos), hcop _ (e3.trans ht), e1, e2, ht, hW]
    simp only [push, sin, cnt, Prim.pad, ite_self, cBody]
    ring
  have hl := cnt_cloop_pos M Ce U (elemBody Cw W Q S P B D f op) (fun t => t W = s W)
    (cBody M K Rop)
    (fun t ht => by
      rw [roundStep, run_eq_of_preserves _ cb pb]
      simp [Tape.tailAt, Function.update_of_ne (Ne.symm hCeW), ht])
    (fun t ht => hbody _ (by simp [Tape.tailAt, Function.update_of_ne (Ne.symm hCeW), ht]))
    s (by simp [Function.update_of_ne (Ne.symm hCeW)]) (by rw [hU]; exact hE)
  have pc : (cloop Ce U (elemBody Cw W Q S P B D f op)).Preserves W := by
    simp [cloop, Prog.Preserves, Prim.writes, hCeW, hCeW.symm, pb]
  set t := run (cloop Ce U (elemBody Cw W Q S P B D f op)) s
  have et : t W = s W := run_eq_of_preserves _ (by simpa [cloop, Prog.CoinFree, coinFreeB]
    using cb) pc s
  have e : cnt M (elemLoop Ce U Cw W Q S P B D f op) s =
      cnt M (cloop Ce U (elemBody Cw W Q S P B D f op)) s +
        (cnt M (push P P) t + cnt M (swapG Cw W Q P f) (run (push P P) t)) := rfl
  have e1 : (run (push P P) t) W = s W := by
    rw [run_push, Function.update_of_ne (Ne.symm hPW), et]
  rw [e, hl, cnt_swapG M _ _ _ _ _ _ (by rw [e1, hW]; exact hK), e1, hU, hW]
  simp only [push, sin, cnt, Prim.pad, ite_self, cElem]
  ring

end Loop

end SigabaNeo.ComponentMachines.RingArithmetic

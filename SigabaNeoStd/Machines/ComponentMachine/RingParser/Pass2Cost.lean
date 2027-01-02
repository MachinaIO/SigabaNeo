import SigabaNeoStd.Machines.ComponentMachine.RingParser.Pass2Prog

/-!
# The check pass: charged time

The charged time `cnt M p s` of every block of `pass2` depends on the store only through the
lengths `L3 s = (|s 1|, |s 2|, |s 3|) = (m, N, K)` of the unary parameter tapes, which the program
never writes: every loop counter is a copy of one of them (`costForN`, `costForP`), and every bit
branch chooses between programs of equal cost. `cost_pass2` gives the exact time, and
`cnt_pass2_ge`, `cnt_pass2_le` the two-sided bounds.
-/

namespace SigabaNeo.ComponentMachines.RingParser

namespace Pass2

open SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines SigabaNeo.ComponentMachines.Words
open scoped Prog

/-- The lengths of the unary parameter tapes. -/
def L3 (s : Store 35) : ℕ × ℕ × ℕ := ((s 1).length, (s 2).length, (s 3).length)

/-- The program never writes the parameter tapes. -/
def pres123B (p : Prog 35) : Bool := p.preservesB 1 && p.preservesB 2 && p.preservesB 3

theorem L3_run {p : Prog 35} (hp : pres123B p = true) (hc : p.CoinFree) (s : Store 35) :
    L3 (run p s) = L3 s := by
  simp only [pres123B, Bool.and_eq_true] at hp
  simp only [L3, run_eq_of_preserves p hc (preserves_of_preservesB hp.1.1),
    run_eq_of_preserves p hc (preserves_of_preservesB hp.1.2),
    run_eq_of_preserves p hc (preserves_of_preservesB hp.2)]

theorem L3_update {c : Fin 35} (h1 : c ≠ 1) (h2 : c ≠ 2) (h3 : c ≠ 3) (s : Store 35)
    (w : List Bool) : L3 (Function.update s c w) = L3 s := by
  simp [L3, Function.update_of_ne h1.symm, Function.update_of_ne h2.symm,
    Function.update_of_ne h3.symm]

/-- The time of a loop of `n` rounds of cost `R`. -/
def lp (M n R : ℕ) : ℕ := 1 + if n = 0 then 1 else n * (2 * M + 4 + R)

/-- The time of `forN` over `n` rounds of cost `R`. -/
def fN (M n R : ℕ) : ℕ := 2 * M + 3 + lp M n R

theorem ite_lp (M R : ℕ) (w : List Bool) :
    (1 + if w = [] then 1 else w.length * (2 * M + 4 + R)) = lp M w.length R := by
  simp [lp, List.length_eq_zero_iff]

variable (M : ℕ)

/-- The block `p` costs `c` on every store with parameter lengths `l`. -/
def Cost (p : Prog 35) (l : ℕ × ℕ × ℕ) (c : ℕ) : Prop := ∀ s, L3 s = l → cnt M p s = c

theorem hsel1 (l : ℕ × ℕ × ℕ) : ∀ s : Store 35, L3 s = l → (s 1).length = l.1 :=
  fun _ h => h ▸ rfl
theorem hsel2 (l : ℕ × ℕ × ℕ) : ∀ s : Store 35, L3 s = l → (s 2).length = l.2.1 :=
  fun _ h => h ▸ rfl
theorem hsel3 (l : ℕ × ℕ × ℕ) : ∀ s : Store 35, L3 s = l → (s 3).length = l.2.2 :=
  fun _ h => h ▸ rfl

variable {l : ℕ × ℕ × ℕ}

theorem costPrim (p : Prim 35) : Cost M (prim p) l (2 * (M + p.pad) + 3) := fun _ _ => rfl

theorem costConst {X : Prog 35} {c : ℕ} (h : ∀ s, cnt M X s = c) : Cost M X l c := fun s _ => h s

theorem costEq {X : Prog 35} {a b : ℕ} (h : Cost M X l a) (e : a = b) : Cost M X l b :=
  fun s hs => (h s hs).trans e

theorem costSeq {p q : Prog 35} {a b : ℕ} (hF : Cost M p l a) (hG : Cost M q l b)
    (hp : pres123B p = true) (hc : p.CoinFree) : Cost M (p ⨾ q) l (a + b) := by
  intro s hs
  show cnt M p s + cnt M q (run p s) = _
  rw [hF s hs, hG _ (by rw [L3_run hp hc, hs])]

theorem costForN {c t : Fin 35} {body : Prog 35} {R n : ℕ} (hR : Cost M body l R)
    (hsel : ∀ s, L3 s = l → (s t).length = n) (h1 : c ≠ 1) (h2 : c ≠ 2) (h3 : c ≠ 3)
    (hp : pres123B body = true) (hc : body.CoinFree) : Cost M (forN c t body) l (fN M n R) := by
  intro s hs
  rw [cnt_forN_pr M c t body (fun s' => L3 s' = l) (fun s' w h => by rw [L3_update h1 h2 h3, h])
    (fun s' h => by rw [L3_run hp hc, h]) (R := R) (fun s' h => hR s' h) s hs,
    ite_lp, hsel s hs]
  rfl

theorem costForP {c t : Fin 35} {body : Prog 35} {R n : ℕ} (hR : Cost M body l R)
    (hsel : ∀ s, L3 s = l → (s t).length = n) (h1 : c ≠ 1) (h2 : c ≠ 2) (h3 : c ≠ 3)
    (hp : pres123B body = true) (hc : body.CoinFree) :
    Cost M (forP c t body) l (2 * M + 3 + (2 * M + 3 + lp M (n - 1) R)) := by
  intro s hs
  show 2 * (M + 0) + 3 + (2 * (M + 0) + 3 +
    cnt M (.loop c body) (run (tl c) (run (cp c t) s))) = _
  have e : run (tl c) (run (cp c t) s) = Function.update s c (s t).tail := by
    simp [run_tail, run_copy]
  rw [e, cnt_loop_pr M c body (fun s' => L3 s' = l)
    (fun s' w h => by rw [L3_update h1 h2 h3, h]) (fun s' h => by rw [L3_run hp hc, h])
    (R := R) (fun s' h => hR s' h) _ (by rw [L3_update h1 h2 h3, hs]),
    Function.update_self, ite_lp, List.length_tail, hsel s hs]
  rfl

/-! ### The blocks -/

/-- The time of `chunk … L`. -/
def cChunk (L : ℕ) : ℕ := 15 * (2 * M + 3) + 1 + (2 * L - 1 + 1) * (2 * M + 5)

theorem cnt_chunk (g b O : Fin 35) (L : ℕ) (s : Store 35) :
    cnt M (chunk g b O L) s = cChunk M L := by
  simp only [chunk, cnt, cnt_push, cnt_repP' M _ (cnt_condPush M g 9 9), Prim.pad, cChunk]
  ring

theorem costChunk (g b O : Fin 35) (L : ℕ) : Cost M (chunk g b O L) l (cChunk M L) :=
  fun s _ => cnt_chunk M g b O L s

theorem costBitB (O : Fin 35) (L : ℕ) : Cost M (bitB O L) l (4 * (2 * M + 3) + cChunk M L) := by
  intro s _
  simp only [bitB, cnt, cnt_chunk, Prim.pad]
  ring

theorem costRotW (c W : Fin 35) : Cost M (rotW c 3 W) l (fN M l.2.2 (2 * M + 4)) := by
  intro s hs
  rw [cnt_rotW, ← hsel3 l s hs]; simp only [fN, lp, List.length_eq_zero_iff]; split_ifs <;> ring

theorem costOutW (c d Y : Fin 35) : Cost M (outW c 3 d Y) l (fN M l.2.2 (4 * M + 7)) := by
  intro s hs
  rw [cnt_outW, ← hsel3 l s hs]; simp only [fN, lp, List.length_eq_zero_iff]; split_ifs <;> ring

theorem costTakeW (d o src : Fin 35) : Cost M (takeW d o src) l (2 * (2 * M + 3)) :=
  fun s _ => cnt_takeW M d o src s

theorem costCondCarry (f i j : Fin 35) (op₁ op₂ : DigitOp) :
    Cost M (condCarry f i j op₁ op₂) l (2 * M + 4) := fun s _ => cnt_condCarry M f i j op₁ op₂ s

theorem costSetZero (i : Fin 35) : Cost M (setZero i) l (2 * M + 3) := fun _ _ => rfl

theorem costPush (i f : Fin 35) : Cost M (push i f) l (2 * M + 4) := fun s _ => cnt_push M i f s

set_option hygiene false in
/-- Decompose a cost goal `Cost M p l ?c` along the structure of `p`. -/
macro "cost_tac" : tactic => `(tactic| repeat' (first
  | with_reducible exact costPrim M _
  | with_reducible exact costChunk M _ _ _ _
  | with_reducible exact costBitB M _ _
  | with_reducible exact costRotW M _ _
  | with_reducible exact costOutW M _ _ _
  | with_reducible exact costTakeW M _ _ _
  | with_reducible exact costCondCarry M _ _ _ _ _
  | with_reducible exact costPush M _ _
  | with_reducible exact costSetZero M _
  | with_reducible exact costRed M
  | with_reducible exact costEntry M
  | with_reducible exact costRow M
  | with_reducible exact costValue M
  | with_reducible exact costElem M
  | with_reducible exact costInit M
  | with_reducible apply costForN M (hsel := hsel3 _)
  | with_reducible apply costForN M (hsel := hsel2 _)
  | with_reducible apply costForN M (hsel := hsel1 _)
  | with_reducible apply costForP M (hsel := hsel2 _)
  | with_reducible apply costForP M (hsel := hsel1 _)
  | with_reducible apply costSeq M
  | decide
  | rfl))

/-- The time of `redFirst`. -/
def cRed : ℕ := 5 * (2 * M + 3) + (2 * M + 4)

theorem costRed : Cost M redFirst l (cRed M) := by
  unfold redFirst
  apply costEq M
  · cost_tac
  · simp only [cRed, Prim.pad]; ring

/-- The time of `entry`. -/
def cEntry (K : ℕ) : ℕ :=
  4 * (2 * M + 3) + fN M K (4 * (2 * M + 3) + cChunk M 8) + cChunk M 4 + fN M K (2 * M + 4)

theorem costEntry : Cost M entry l (cEntry M l.2.2) := by
  unfold entry
  apply costEq M
  · cost_tac
  · simp only [cEntry, Prim.pad]; ring

/-- The time of `row`. -/
def cRow (N K : ℕ) : ℕ :=
  2 * (2 * M + 3) + fN M K (4 * M + 7) + fN M N (cEntry M K) + cChunk M 2 +
    (2 * M + 3 + (2 * M + 3 + lp M (N - 1) (fN M K (2 * M + 4)))) + (2 * M + 3) + cRed M

theorem costRow : Cost M row l (cRow M l.2.1 l.2.2) := by
  unfold row
  apply costEq M
  · cost_tac
  · simp only [cRow, Prim.pad]; ring

/-- The time of `elem`. -/
def cElem (N K : ℕ) : ℕ :=
  3 * (2 * M + 3) + fN M N (fN M K (2 * (2 * M + 4))) +
    fN M N (cRed M + fN M K (2 * M + 4)) + fN M N (cRow M N K) + 2 * (2 * M + 3)

theorem costElem : Cost M elem l (cElem M l.2.1 l.2.2) := by
  unfold elem
  apply costEq M
  · cost_tac
  · simp only [cElem, Prim.pad]; ring_nf

/-- The time of `value`. -/
def cValue (K : ℕ) : ℕ :=
  2 * (2 * M + 3) + fN M K (2 * M + 4) + (2 * M + 3) + (2 * M + 4) + 2 * (2 * M + 3) +
    fN M K (4 * M + 7) + 2 * (2 * M + 3) + fN M K (4 * (2 * M + 3) + cChunk M 2) + cChunk M 1

theorem costValue : Cost M value l (cValue M l.2.2) := by
  unfold value
  apply costEq M
  · cost_tac
  · simp only [cValue, Prim.pad]; ring

/-- The time of `init`. -/
def cInit (m N K : ℕ) : ℕ :=
  11 * (2 * M + 3) + (2 * M + 3 + (2 * M + 3 + lp M (m - 1) (fN M N (fN M K (2 * M + 3)))))

theorem costInit : Cost M init l (cInit M l.1 l.2.1 l.2.2) := by
  unfold init
  apply costEq M
  · cost_tac
  · simp only [cInit, Prim.pad]; ring_nf

/-- The time of `fin`. -/
def cFin : ℕ := 13 * (2 * M + 3)

theorem cnt_fin (s : Store 35) : cnt M fin s = cFin M := by
  simp only [fin, cnt, Prim.pad, cFin]; ring

/-- The time of `templates`. -/
def cTemplates : ℕ := 32 * (2 * M + 5)

theorem cnt_templates (s : Store 35) : cnt M templates s = cTemplates M := by
  have hf : ∀ i n s, cnt M (fillT i n) s = (n + 1) * (2 * M + 5) := fun i n s => by
    rw [fillT, cnt_repP' M _ (c := 2 * M + 5) (fun _ => by simp [cnt, Prim.pad]; ring)]
  simp only [templates, cnt, hf, Prim.pad, cTemplates]; ring

/-- **The exact time of the check pass.** -/
def cPass2 (m N K : ℕ) : ℕ :=
  cTemplates M + (cInit M m N K + fN M m (cElem M N K) + cChunk M 1 +
    fN M m (fN M N (cValue M K)) + cFin M)

theorem costMain : Cost M main l (cInit M l.1 l.2.1 l.2.2 + fN M l.1 (cElem M l.2.1 l.2.2) +
    cChunk M 1 + fN M l.1 (fN M l.2.1 (cValue M l.2.2)) + cFin M) := by
  unfold main
  apply costEq M
  · cost_tac
    exact costConst M (cnt_fin M)
  · ring

theorem cost_pass2 (s : Store 35) :
    cnt M pass2 s = cPass2 M (s 1).length (s 2).length (s 3).length := by
  show cnt M templates s + cnt M main (run templates s) = _
  rw [cnt_templates, costMain M _ (L3_run (p := templates) (by decide) (by rfl) s)]
  simp only [cPass2, L3]

/-! ### Two-sided bounds -/

theorem lp_ge (n R : ℕ) : n * R ≤ lp M n R := by
  unfold lp; split_ifs with h
  · simp [h]
  · nlinarith

theorem lp_le {n R r : ℕ} (hR : R ≤ r * (M + 1)) : lp M n R ≤ 2 + n * ((r + 4) * (M + 1)) := by
  unfold lp; split_ifs
  · omega
  · have : 2 * M + 4 + R ≤ (r + 4) * (M + 1) := by nlinarith
    have := Nat.mul_le_mul_left n this
    omega

theorem fN_ge (n R : ℕ) : n * R ≤ fN M n R := by
  have := lp_ge M n R; unfold fN; omega

theorem fN_le {n R r : ℕ} (hR : R ≤ r * (M + 1)) :
    fN M n R ≤ 5 * (M + 1) + n * ((r + 4) * (M + 1)) := by
  have := lp_le M (n := n) hR; unfold fN; omega

theorem cChunk_le {L : ℕ} (hL : L ≤ 8) : cChunk M L ≤ 126 * (M + 1) := by
  unfold cChunk
  have : (2 * L - 1 + 1) * (2 * M + 5) ≤ 16 * (2 * M + 5) := Nat.mul_le_mul_right _ (by omega)
  omega

theorem cEntry_le {K : ℕ} (hK : 1 ≤ K) : cEntry M K ≤ 300 * (K * (M + 1)) := by
  unfold cEntry
  have h1 := fN_le M (n := K) (R := 4 * (2 * M + 3) + cChunk M 8) (r := 138)
    (by have := cChunk_le M (L := 8) le_rfl; omega)
  have h2 := fN_le M (n := K) (R := 2 * M + 4) (r := 4) (by omega)
  have h3 := cChunk_le M (L := 4) (by omega)
  have hB : M + 1 ≤ K * (M + 1) := Nat.le_mul_of_pos_left _ hK
  nlinarith

theorem cRow_le {N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) : cRow M N K ≤ 1000 * (N * K * (M + 1)) := by
  unfold cRow cRed
  have h1 := fN_le M (n := K) (R := 4 * M + 7) (r := 7) (by omega)
  have h2 := fN_le M (n := N) (R := cEntry M K) (r := 300 * K) (by
    have := cEntry_le M hK; nlinarith)
  have h3 := cChunk_le M (L := 2) (by omega)
  have h4 := lp_le M (n := N - 1) (R := fN M K (2 * M + 4)) (r := 5 + K * 8) (by
    have := fN_le M (n := K) (R := 2 * M + 4) (r := 4) (by omega); nlinarith)
  have hB : M + 1 ≤ K * (M + 1) := Nat.le_mul_of_pos_left _ hK
  have hB' : K * (M + 1) ≤ N * (K * (M + 1)) := Nat.le_mul_of_pos_left _ hN
  have hN1 : (N - 1) * ((5 + K * 8 + 4) * (M + 1)) ≤ N * ((5 + K * 8 + 4) * (M + 1)) :=
    Nat.mul_le_mul_right _ (by omega)
  nlinarith

theorem cElem_le {N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) :
    cElem M N K ≤ 2000 * (N * N * K * (M + 1)) := by
  unfold cElem cRed
  have h1 := fN_le M (n := N) (R := fN M K (2 * (2 * M + 4))) (r := 5 + K * 12) (by
    have := fN_le M (n := K) (R := 2 * (2 * M + 4)) (r := 8) (by omega); nlinarith)
  have h2 := fN_le M (n := N) (R := 5 * (2 * M + 3) + (2 * M + 4) + fN M K (2 * M + 4))
    (r := 24 + K * 8) (by
    have := fN_le M (n := K) (R := 2 * M + 4) (r := 4) (by omega); nlinarith)
  have h3 := fN_le M (n := N) (R := cRow M N K) (r := 1000 * N * K) (by
    have := cRow_le M hN hK; nlinarith)
  have hB : M + 1 ≤ K * (M + 1) := Nat.le_mul_of_pos_left _ hK
  have hB' : K * (M + 1) ≤ N * (K * (M + 1)) := Nat.le_mul_of_pos_left _ hN
  have hB'' : N * (K * (M + 1)) ≤ N * (N * (K * (M + 1))) := Nat.le_mul_of_pos_left _ hN
  nlinarith

theorem cValue_le {K : ℕ} (hK : 1 ≤ K) : cValue M K ≤ 400 * (K * (M + 1)) := by
  unfold cValue
  have h1 := fN_le M (n := K) (R := 2 * M + 4) (r := 4) (by omega)
  have h2 := fN_le M (n := K) (R := 4 * M + 7) (r := 7) (by omega)
  have h3 := fN_le M (n := K) (R := 4 * (2 * M + 3) + cChunk M 2) (r := 138)
    (by have := cChunk_le M (L := 2) (by omega); omega)
  have h4 := cChunk_le M (L := 1) (by omega)
  have hB : M + 1 ≤ K * (M + 1) := Nat.le_mul_of_pos_left _ hK
  nlinarith

theorem cInit_le {m N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) :
    cInit M m N K ≤ 100 * ((m * N * N * K + 1) * (M + 1)) := by
  unfold cInit
  have h1 := lp_le M (n := m - 1) (R := fN M N (fN M K (2 * M + 3))) (r := 5 + N * (9 + K * 7))
    (by
      have a := fN_le M (n := K) (R := 2 * M + 3) (r := 3) (by omega)
      have b := fN_le M (n := N) (R := fN M K (2 * M + 3)) (r := 5 + K * 7) (by nlinarith)
      nlinarith)
  have hm : (m - 1) * ((5 + N * (9 + K * 7) + 4) * (M + 1)) ≤
      m * ((5 + N * (9 + K * 7) + 4) * (M + 1)) := Nat.mul_le_mul_right _ (by omega)
  have e1 : 1 ≤ N * K := Nat.mul_pos hN hK
  have e2 : N * K ≤ N * N * K := by nlinarith
  have e3 : m ≤ m * N * N * K := by nlinarith
  have e4 : m * N ≤ m * N * N * K := by nlinarith
  have e5 : m * N * K ≤ m * N * N * K := by nlinarith
  nlinarith

/-- **Lower bound on the time of the check pass.** -/
theorem le_cPass2 (m N K : ℕ) : m * N * N * K * M ≤ cPass2 M m N K := by
  unfold cPass2
  have h1 := fN_ge M m (cElem M N K)
  have h2 : N * cRow M N K ≤ cElem M N K := by
    have := fN_ge M N (cRow M N K); unfold cElem; omega
  have h3 : N * cEntry M K ≤ cRow M N K := by
    have := fN_ge M N (cEntry M K); unfold cRow; omega
  have h4 : K * M ≤ cEntry M K := by
    have := fN_ge M K (4 * (2 * M + 3) + cChunk M 8)
    have : K * M ≤ K * (4 * (2 * M + 3) + cChunk M 8) := Nat.mul_le_mul_left _ (by omega)
    unfold cEntry; omega
  have e1 : m * N * N * K * M ≤ m * (N * (N * (K * M))) := le_of_eq (by ring)
  have e2 := Nat.mul_le_mul_left m (Nat.mul_le_mul_left N (Nat.mul_le_mul_left N h4))
  have e3 := Nat.mul_le_mul_left m (Nat.mul_le_mul_left N h3)
  have e4 := Nat.mul_le_mul_left m h2
  omega

/-- **Upper bound on the time of the check pass.** -/
theorem cPass2_le {m N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) :
    cPass2 M m N K ≤ 10000 * (m * N * N * K + 1) * (M + 1) := by
  unfold cPass2 cTemplates cFin
  have h1 := cInit_le M (m := m) hN hK
  have h2 := fN_le M (n := m) (R := cElem M N K) (r := 2000 * N * N * K) (by
    have := cElem_le M hN hK; nlinarith)
  have h3 := cChunk_le M (L := 1) (by omega)
  have h4 := fN_le M (n := m) (R := fN M N (cValue M K)) (r := 5 + N * (404 * K)) (by
    have a := cValue_le M hK
    have b := fN_le M (n := N) (R := cValue M K) (r := 400 * K) (by nlinarith)
    have c : N * ((400 * K + 4) * (M + 1)) ≤ N * ((404 * K) * (M + 1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    nlinarith)
  have e1 : 1 ≤ N * K := Nat.mul_pos hN hK
  have e3 : m ≤ m * N * N * K := by
    have : 1 ≤ N * N * K := Nat.mul_pos (Nat.mul_pos hN hN) hK
    nlinarith
  have e5 : m * N * K ≤ m * N * N * K := by nlinarith
  nlinarith

theorem cnt_pass2_ge (s : Store 35) :
    (s 1).length * (s 2).length * (s 2).length * (s 3).length * M ≤ cnt M pass2 s := by
  rw [cost_pass2]; exact le_cPass2 M _ _ _

theorem cnt_pass2_le (s : Store 35) (hN : 1 ≤ (s 2).length) (hK : 1 ≤ (s 3).length) :
    cnt M pass2 s ≤
      10000 * ((s 1).length * (s 2).length * (s 2).length * (s 3).length + 1) * (M + 1) := by
  rw [cost_pass2]; exact cPass2_le M hN hK

end Pass2

end SigabaNeo.ComponentMachines.RingParser

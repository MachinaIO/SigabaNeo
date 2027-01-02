import SigabaNeoStd.Machines.ComponentMachine.Sampler.Horner
import SigabaNeoStd.Machines.Prog.Gaussian.Ops

/-!
# Generic blocks for the Gaussian sampler machine

* `lc`, `cnt_loop_inv`: the steps of a loop whose rounds all cost `R` on the stores of an
  invariant that the body and the counter keep.
* `run_shiftL_take`: shifting a prefix of a tape into a register.
* `hornerStepG`, `run_hornerLoop`: Horner's rule modulo `2^K − 1` on any distinct tapes.
-/

namespace SigabaNeo.ComponentMachines.Gaussian

open Cslib SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.Sampler

variable {k : ℕ}

/-! ### Loops of constant rounds -/

/-- The steps of a loop of `n` rounds whose bodies cost `R`, every sweep charged `M`. -/
def lc (n R M : ℕ) : ℕ := 1 + if n = 0 then 1 else n * (2 * M + 4 + R)

theorem lc_le (n R M : ℕ) : lc n R M ≤ n * (2 * M + 4 + R) + 2 := by
  unfold lc; split_ifs <;> omega

theorem le_lc (n R M : ℕ) : n * (2 * M + 4 + R) ≤ lc n R M := by
  unfold lc; split_ifs with h
  · subst h; simp
  · omega

theorem cnt_loop_inv (M : ℕ) (i : Fin k) (body : Prog k) (I : Store k → Prop)
    (hT : ∀ t, I t → I (tailAt i t)) (hB : ∀ t, I t → I (run body t)) {R : ℕ}
    (hR : ∀ t, I t → cnt M body t = R) (s : Store k) (hs : I s) :
    cnt M (.loop i body) s = lc (s i).length R M := by
  have hiter : ∀ j, I ((roundStep i body)^[j] s) := by
    intro j
    induction j with
    | zero => exact hs
    | succ j ih => rw [Function.iterate_succ_apply', roundStep]; exact hB _ (hT _ ih)
  rw [cnt_loop_const M i body s (R := R) fun j _ => hR _ (hT _ (hiter j)), lc]
  congr 1
  by_cases h : s i = []
  · simp [h]
  · rw [if_neg h, if_neg (by simpa using h)]

/-! ### Shifting a prefix into a register -/

section Shift

variable {C O Y : Fin k}

/-- **Shifting in a prefix**: `O := (O ++ Y.take m).drop m`, `Y := Y.drop m`, over a counter of
`m ≤ |Y|` bits. -/
theorem run_shiftL_take (hCO : C ≠ O) (hCY : C ≠ Y) (hOY : O ≠ Y) (s : Store k) (c : List Bool)
    (hc : c.length ≤ (s Y).length) :
    run (shiftL C O Y) (Function.update s C c) = Function.update (Function.update
      (Function.update s O ((s O ++ (s Y).take c.length).drop c.length)) Y
        ((s Y).drop c.length)) C [] := by
  have e : Function.update s C c = Function.update (shiftG s O Y 0) C c := by simp [shiftG]
  rw [e, shiftL, run_stage C _ (shiftG s O Y) c fun j hj w =>
    shift_step hCO hCY hOY s (by omega) w]
  rfl

theorem zero_append_drop (h : ℕ) (l : List Bool) :
    (rp false (h + 1) ++ l).drop h = false :: l := by
  rw [List.drop_append_of_le_length (by simp)]
  simp [rp]

end Shift

/-! ### Horner's rule -/

/-- Shift in the first bit of `src`, drop it, then reduce modulo `q`. -/
def hornerStepG (r src q c : Fin k) : Prog k :=
  .seq (push r src) (.seq (.prim (.tail src)) (condSub r q c))

theorem cnt_hornerStepG (M : ℕ) (r src q c : Fin k) (t : Store k) :
    cnt M (hornerStepG r src q c) t = 14 * M + 23 := by
  simp only [hornerStepG, push, sin, condSub, cnt, Prim.pad, ite_self]
  ring

section Horner

variable {r src q c C : Fin k}

/-- The stages of the Horner loop. -/
def hornerGG (t : Store k) (r src : Fin k) (K : ℕ) (i : ℕ) : Store k :=
  Function.update (Function.update t r
    (Circuit.Component.bitsBE (K + 1) (bitsVal ((t src).take i) % (2 ^ K - 1)))) src
      ((t src).drop i)

theorem horner_stepG {K : ℕ} (hK : 1 ≤ K) (hrs : r ≠ src) (hrq : r ≠ q) (hrc : r ≠ c)
    (hsq : src ≠ q) (hsc : src ≠ c) (hqc : q ≠ c) (hCr : C ≠ r) (hCs : C ≠ src) (hCq : C ≠ q)
    (hCc : C ≠ c) (t : Store k) (h8 : t q = false :: rp true K) (h14 : t c = []) {i : ℕ}
    (hi : i < (t src).length) (w : List Bool) :
    run (hornerStepG r src q c) (Function.update (hornerGG t r src K i) C w) =
      Function.update (hornerGG t r src K (i + 1)) C w := by
  set M := 2 ^ K - 1 with hM
  have hM1 : 1 ≤ M := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hK; simp at this; omega
  have hM2 : M < 2 ^ K := by have := Nat.one_le_two_pow (n := K); omega
  set a := bitsVal ((t src).take i) % M
  have ha : a < M := Nat.mod_lt _ (by omega)
  set b := hd ((t src).drop i)
  set s := Function.update (hornerGG t r src K i) C w
  have e12 : s r = false :: Circuit.Component.bitsBE K a := by
    simp only [s, hornerGG, ← hM, Function.update_of_ne hCr.symm,
      Function.update_of_ne hrs, Function.update_self]
    exact bitsBE_succ_of_lt (show a < 2 ^ K by omega)
  have e11 : s src = (t src).drop i := by
    simp [s, hornerGG, Function.update_of_ne hCs.symm]
  set s' := Function.update (Function.update s r (Circuit.Component.bitsBE K a ++ [b])) src
    ((t src).drop (i + 1))
  have e1 : run (.seq (push r src) (.prim (.tail src))) s = s' := by
    simp only [run_seq, run_push, run_tail, e12, e11, List.cons_append, List.tail_cons]
    rw [Function.update_of_ne hrs.symm, e11, List.tail_drop]
  have h8' : s' q = false :: rp true K := by
    simp [s', s, hornerGG, h8, Function.update_of_ne hsq.symm, Function.update_of_ne hrq.symm,
      Function.update_of_ne hCq.symm]
  have hv : bitsVal (s' r) = 2 * a + b.toNat := by
    simp only [s', Function.update_of_ne hrs, Function.update_self]
    rw [bitsVal_append_one, bitsVal_bitsBE, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨res, hrl, hrv, hrun⟩ := run_condSub (t := r) (q := q) (c := c) hrq hrc hqc s' (n := K)
    (by simp [s', Function.update_of_ne hrs]) (by rw [h8']; simp)
    (by rw [h8', bitsVal_q]; omega)
    (by rw [hv, h8', bitsVal_q]; cases b <;> simp <;> omega)
  have hr : res = Circuit.Component.bitsBE (K + 1) (bitsVal ((t src).take (i + 1)) % M) := by
    refine eq_bitsBE hrl ?_
    rw [hrv, hv, h8', bitsVal_q, bitsVal_take_succ hi, ← hM, horner_mod]
  have e2 : run (hornerStepG r src q c) s = run (condSub r q c) s' := by
    rw [← e1]; rfl
  rw [e2, hrun, hr]
  funext x
  by_cases x12 : x = r
  · subst x12; simp [hornerGG, ← hM, Function.update_of_ne hCr.symm, Function.update_of_ne hrs]
  by_cases x14 : x = c
  · subst x14
    simp [hornerGG, h14, x12, Function.update_of_ne hCc.symm, Function.update_of_ne hsc.symm]
  by_cases x11 : x = src
  · subst x11; simp [s', hornerGG, x12, x14, Function.update_of_ne hCs.symm]
  by_cases x13 : x = C
  · subst x13; simp [s', s, hornerGG, x12, x14, x11]
  simp [s', s, hornerGG, x12, x14, x11, x13]

/-- **Horner's rule**: over a counter of `m ≤ |src|` bits, the zero register `r` ends with the
value of the first `m` bits of `src` modulo `2^K − 1`, and `src` loses them. -/
theorem run_hornerLoop {K : ℕ} (hK : 1 ≤ K) (hrs : r ≠ src) (hrq : r ≠ q) (hrc : r ≠ c)
    (hsq : src ≠ q) (hsc : src ≠ c) (hqc : q ≠ c) (hCr : C ≠ r) (hCs : C ≠ src) (hCq : C ≠ q)
    (hCc : C ≠ c) (t : Store k) (h8 : t q = false :: rp true K) (h14 : t c = [])
    (h12 : t r = rp false (K + 1)) (w : List Bool) (hw : w.length ≤ (t src).length) :
    run (.loop C (hornerStepG r src q c)) (Function.update t C w) =
      Function.update (Function.update (Function.update t r
        (Circuit.Component.bitsBE (K + 1) (bitsVal ((t src).take w.length) % (2 ^ K - 1)))) src
          ((t src).drop w.length)) C [] := by
  have e0 : hornerGG t r src K 0 = t := by
    funext x; simp only [hornerGG, Function.update_apply]
    split_ifs <;> simp_all [bitsBE_zero]
  have := run_stage C _ (hornerGG t r src K) w fun j hj v =>
    horner_stepG hK hrs hrq hrc hsq hsc hqc hCr hCs hCq hCc t h8 h14 (by omega) v
  rw [e0] at this
  rw [this]; rfl

end Horner

end SigabaNeo.ComponentMachines.Gaussian

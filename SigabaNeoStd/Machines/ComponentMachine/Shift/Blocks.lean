import SigabaNeoStd.Machines.ComponentMachine.Shift.Basic
import SigabaNeoStd.Machines.ComponentMachine.RingArithmetic.Rep

/-!
# Word facts and small blocks for fixed-tape programs

* `shiftIter`: shifting the bits of a register `x` into a register `d` while rotating `x`
  (`d := (d ++ [hd x]).tail`, `x := (x ++ [hd x]).tail`), `|x|` times, appends `x` to `d` and
  drops as many bits, and gives `x` back.
* `padP C X t`: a loop of `|X|` empty rounds (on the blank counter `C`), which leaves the store
  as it was (`run_padP`) and costs at least `|X| (2 |X| + 4)` (`padP_ge`): the lower bound of a
  machine whose time must be at least quadratic in a word length.
* Counters: `hd_rot_oneW` (the rotating one-hot register), `div_mod_succ`.
* Words of numbers: `bitsVal_sin_false`, `take_drop_flatMap_bitsBE`, `bitsBE_eq_bitsBE_iff`.
-/

namespace SigabaNeo.ComponentMachines.Shift

open SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines SigabaNeo.ComponentMachines.Words
open SigabaNeo.ComponentMachines.RingArithmetic

variable {k : ℕ}

/-! ### Shifting a register out -/

/-- One shift: the first bit of `x` into `d`, and `x` rotated. -/
def shiftPair (a : List Bool × List Bool) : List Bool × List Bool :=
  ((a.1 ++ [hd a.2]).tail, (a.2 ++ [hd a.2]).tail)

theorem shiftPair_iter (d x : List Bool) : ∀ n ≤ x.length,
    shiftPair^[n] (d, x) = ((d ++ x.take n).drop n, rot n x)
  | 0, _ => by simp [rot_zero]
  | n + 1, hn => by
    rw [Function.iterate_succ_apply', shiftPair_iter d x n (by omega)]
    simp only [shiftPair]
    rw [rot_succ (by omega), hd_rot (by omega), take_succ_hd (by omega), ← List.append_assoc,
      ← List.drop_append_of_le_length (by simp; omega), List.tail_drop]

/-- One more bit of `x` shifted into the register `d`. -/
theorem shift_take_succ (d x : List Bool) {j : ℕ} (h : j < x.length) :
    ((d ++ x.take j).drop j ++ [hd (x.drop j)]).tail = (d ++ x.take (j + 1)).drop (j + 1) := by
  rw [take_succ_hd h, ← List.append_assoc, ← List.drop_append_of_le_length (by simp; omega),
    List.tail_drop]

theorem shiftPair_iter_length (d x : List Bool) :
    shiftPair^[x.length] (d, x) = ((d ++ x).drop x.length, x) := by
  rw [shiftPair_iter d x _ le_rfl, List.take_length, rot_length]

/-! ### Empty rounds -/

/-- `|X|` empty rounds on the blank counter `C` (the body leaves tape `t` alone). -/
def padP (C X t : Fin k) : Prog k := .seq (.prim (.copy C X)) (.loop C (nop t))

theorem run_padP (C X t : Fin k) (s : Store k) (hC : s C = []) : run (padP C X t) s = s := by
  have h : ∀ n (w : List Bool), (fun u => run (nop t) (tailAt C u))^[n] (Function.update s C w) =
      Function.update s C (w.drop n) := by
    intro n
    induction n with
    | zero => intro w; simp
    | succ n ih =>
      intro w
      rw [Function.iterate_succ_apply', ih, run_nop, tailAt, Function.update_self,
        Function.update_idem, List.tail_drop]
  rw [padP, run_seq, run_copy, run_loop, Function.update_self, h, List.drop_length]
  funext i
  by_cases hi : i = C
  · subst hi; simp [hC]
  · simp [hi]

theorem padP_ge (C X t : Fin k) (hCX : C ≠ X) (htX : t ≠ X) (s : Store k) :
    (s X).length * (2 * (s X).length + 4) ≤ exactTime (padP C X t) s := by
  have h := loop_ge C (nop t) X ⟨hCX, by simp [nop, Prog.Preserves, Prim.writes, htX.symm]⟩ rfl
    (Function.update s C (s X))
  simp only [Function.update_self, Function.update_of_ne hCX.symm] at h
  rw [padP, exactTime_seq, run_copy]
  omega

theorem cnt_padP (M : ℕ) (C X t : Fin k) (s : Store k) :
    cnt M (padP C X t) s ≤ (2 * M + 3) + 2 + (s X).length * (4 * M + 7) := by
  have h := cnt_loop_le M C (nop t) (Function.update s C (s X)) (R := 2 * M + 3)
    fun _ _ => le_of_eq (by simp [nop, cnt, Prim.pad])
  simp only [padP, cnt, run_copy, Function.update_self] at h ⊢
  simp only [Prim.pad, Nat.add_zero]
  have : (s X).length * (2 * M + 4 + (2 * M + 3)) = (s X).length * (4 * M + 7) := by ring
  omega

/-! ### Counters -/

/-- The word `0…01` of `b` bits rotated by `p < b` starts with `1` exactly at `p = b - 1`. -/
theorem hd_rot_oneW {b p : ℕ} (hp : p < b) :
    hd (rot p (List.replicate b false ++ [true]).tail) = decide (p = b - 1) := by
  have hl : ((List.replicate b false ++ [true]).tail).length = b := by simp
  rw [hd_rot (by omega), List.drop_eq_getElem_cons (by omega)]
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  simp only [hd_cons, List.replicate_succ, List.cons_append, List.tail_cons]
  by_cases h : p = c
  · subst h; simp
  · rw [List.getElem_append_left (by simp; omega)]; simp [h]

/-- Division and remainder of a successor. -/
theorem div_mod_succ {j b : ℕ} (hb : 0 < b) :
    (j % b = b - 1 → (j + 1) / b = j / b + 1 ∧ (j + 1) % b = 0) ∧
      (j % b ≠ b - 1 → (j + 1) / b = j / b ∧ (j + 1) % b = j % b + 1) := by
  have h1 := Nat.div_add_mod j b
  have h2 := Nat.mod_lt j hb
  generalize j / b = q at *
  generalize j % b = r at *
  subst h1
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have e : b * q + r + 1 = b * (q + 1) + 0 := by rw [Nat.mul_add]; omega
    rw [e, Nat.mul_add_div hb, Nat.mul_add_mod]
    simp
  · have e : b * q + r + 1 = b * q + (r + 1) := by omega
    rw [e, Nat.mul_add_div hb, Nat.mul_add_mod, Nat.div_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    simp

/-! ### Words of numbers -/

/-- Shifting in `0` doubles, modulo `2^|a|`. -/
theorem bitsVal_sin_false (a : List Bool) :
    bitsVal (a ++ [false]).tail = 2 * bitsVal a % 2 ^ a.length := by
  cases a with
  | nil => rfl
  | cons x r =>
    simp only [List.cons_append, List.tail_cons, List.length_cons]
    rw [bitsVal_append_one, bitsVal]
    have := bitsVal_lt r
    cases x
    · simp [Nat.mod_eq_of_lt (by rw [pow_succ]; omega : 2 * bitsVal r < 2 ^ (r.length + 1))]
    · simp only [Bool.toNat_true, one_mul, Bool.toNat_false, Nat.add_zero]
      rw [show 2 * (2 ^ r.length + bitsVal r) = 2 * bitsVal r + 2 ^ (r.length + 1) by ring,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by rw [pow_succ]; omega)]

theorem take_drop_flatMap_bitsBE (w : ℕ) : ∀ (xs : List ℕ) (n : ℕ), n < xs.length →
    ((xs.flatMap (Circuit.Component.bitsBE w)).drop (n * w)).take w = Circuit.Component.bitsBE w (xs.getD n 0)
  | [], _, h => by simp at h
  | x :: xs, 0, _ => by
    simp [Circuit.Component.length_bitsBE]
  | x :: xs, n + 1, h => by
    rw [List.flatMap_cons, show (n + 1) * w = w + n * w by ring, ← List.drop_drop,
      List.drop_left' (Circuit.Component.length_bitsBE _ _),
      take_drop_flatMap_bitsBE w xs n (by simp at h; omega)]
    simp

theorem bitsBE_eq_bitsBE_iff {w a c : ℕ} (ha : a < 2 ^ w) (hc : c < 2 ^ w) :
    Circuit.Component.bitsBE w a = Circuit.Component.bitsBE w c ↔ a = c := by
  constructor
  · intro h
    have := congrArg bitsVal h
    rwa [bitsVal_bitsBE, bitsVal_bitsBE, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] at this
  · rintro rfl; rfl

/-! ### Counting the steps of loops -/

/-- The rounds of a loop leave alone a tape that the body leaves alone. -/
theorem roundStep_iter_preserves (i t : Fin k) (body : Prog k) (hc : body.CoinFree)
    (hp : body.Preserves t) (hit : i ≠ t) (s : Store k) :
    ∀ j, ((roundStep i body)^[j] s) t = s t
  | 0 => rfl
  | j + 1 => by
    rw [Function.iterate_succ_apply', roundStep, run_eq_of_preserves body hc hp, tailAt,
      Function.update_of_ne hit.symm, roundStep_iter_preserves i t body hc hp hit s j]

/-- A loop over a copy of the word `X`, with a body without loops. -/
theorem cnt_copyLoop (M : ℕ) (C X : Fin k) (body : Prog k) (hb : loopFreeB body = true)
    (s : Store k) :
    cnt M (.seq (.prim (.copy C X)) (.loop C body)) s ≤
      (2 * M + 3) + (2 + (s X).length * (2 * M + 4 + cntU M body)) := by
  have h := cnt_loop_le M C body (run (.prim (.copy C X)) s) (R := cntU M body)
    fun _ _ => cnt_le_cntU M body hb _
  have e : run (.prim (.copy C X)) s C = s X := by simp
  rw [e] at h
  have hp : cnt M (.prim (.copy C X)) s = 2 * M + 3 := by simp [cnt, Prim.pad]
  show cnt M (.prim (.copy C X)) s + cnt M (.loop C body) (run (.prim (.copy C X)) s) ≤ _
  omega

end SigabaNeo.ComponentMachines.Shift

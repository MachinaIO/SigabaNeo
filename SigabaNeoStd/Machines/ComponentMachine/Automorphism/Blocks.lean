import SigabaNeoStd.Machines.ComponentMachine.Automorphism.Words
import SigabaNeoStd.Machines.Prog.WordModBlocks

/-!
# Blocks of the automorphism program

Column blocks, parametric in their tapes:

* `mulModN r a b q c n`: `r := a b mod q`, the Horner multiplication `Prog.mulModB` with the
  doubling done by one shift (`sin`), so that the block never lengthens a word (`noGrow_mulModN`)
  and runs as `mulModB` (`run_mulModN`);
* `rotB C W x`: rotate `x` by `|W|` bits;
* `rotD C W V Dc D x Zd Cr`: multiply the ring word `x` by `X^{−d}`, `d = |D| ≤ |V|`, in `|V|`
  rounds, each a negacyclic rotation of `x` (`negRot`) or, once `d` rounds are done, the same
  number of steps on the zero word `Zd` (`run_rotD`, `cnt_rotD`);
* the masks built by one bitwise `or` (`carryOp_orA_rep`).
-/

namespace SigabaNeo.ComponentMachines.Automorphism

open SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines.RingArithmetic
open Cslib

variable {k : ℕ}

/-! ### Modular multiplication without growth -/

/-- One Horner round of `Prog.mulModB`, doubling by a shift. -/
def hornerN (r a b q c : Fin k) : Prog k :=
  seqs (sin false r) [condSub r q c, ifBit b (add r a) (prim (.carry keepOp r a)), prim (.tail b),
    condSub r q c]

/-- `r := a b mod q`, consuming `b` (as `Prog.mulModB`). -/
def mulModN (r a b q c n : Fin k) : Prog k :=
  seq (prim (.copy r a)) <| seq (sub r a) <| seq (prim (.copy n b)) (loop n (hornerN r a b q c))

theorem run_hornerN (r a b q c : Fin k) : run (hornerN r a b q c) = run (hornerBody r a b q c) := by
  funext s
  simp only [hornerN, hornerBody, seqs, run_seq, run_sin, run_prim, Prim.apply,
    Function.update_self, Function.update_idem]

theorem run_mulModN (r a b q c n : Fin k) : run (mulModN r a b q c n) = run (mulModB r a b q c n) := by
  funext s
  simp only [mulModN, mulModB, run_seq, run_loop, run_hornerN]

theorem noGrow_mulModN (r a b q c n : Fin k) : (mulModN r a b q c n).NoGrow := rfl

theorem obl_mulModN (r a b q c n : Fin k) : (mulModN r a b q c n).Obl := by
  simp only [mulModN, hornerN, seqs, condSub, sin, add, sub]
  repeat' first
    | exact Obl.prim _
    | apply Obl.seq
    | apply Obl.loop
    | exact Obl.ifBit _ (Obl.prim _) (Obl.prim _) rfl

theorem cnt_hornerN (M : ℕ) (r a b q c : Fin k) (t : Store k) :
    cnt M (hornerN r a b q c) t = 26 * M + 42 := by
  simp only [hornerN, seqs, condSub, sin, add, sub, cnt, Prim.pad, ite_self]
  ring

theorem cnt_mulModN (M : ℕ) {r a b q c n : Fin k} (hnb : n ≠ b) (hrb : r ≠ b) (s : Store k) :
    cnt M (mulModN r a b q c n) s =
      3 * (2 * M + 3) + 1 + (s b).length * (28 * M + 46) + (if s b = [] then 1 else 0) := by
  have e : cnt M (mulModN r a b q c n) s = 3 * (2 * M + 3) +
      cnt M (loop n (hornerN r a b q c))
        (run (prim (.copy n b)) (run (sub r a) (run (prim (.copy r a)) s))) := by
    simp only [mulModN, cnt, sub, Prim.pad, run_seq]; ring
  have hn : (run (prim (.copy n b)) (run (sub r a) (run (prim (.copy r a)) s))) n = s b := by
    simp [run_prim, Prim.apply, Function.update_of_ne hrb.symm]
  rw [e, cnt_loop_const M n _ _ (R := 26 * M + 42) fun j _ => cnt_hornerN M r a b q c _, hn]
  split_ifs with h
  · simp [h]
  · ring

/-! ### Rotations -/

/-- Rotate `x` by `|W|` bits. -/
def rotB (C W x : Fin k) : Prog k := cloop C W (push x x)

theorem run_rotB {C W x : Fin k} (hCx : C ≠ x) (s : Store k) (hC : s C = [])
    (hx : (s W).length ≤ (s x).length) :
    run (rotB C W x) s = Function.update s x (rot (s W).length (s x)) := by
  let G : ℕ → Store k := fun j => Function.update s x (rot j (s x))
  refine run_cloop C W _ G s (by simp [G, rot_zero]) (by simp [G, hCx, hC]) fun j hj w => ?_
  have e : (Function.update (G j) C w) x = rot j (s x) := by simp [G, hCx.symm]
  rw [run_push, e, rot_succ (by omega)]
  funext t
  simp only [G, Function.update_apply]
  split_ifs <;> simp_all

theorem noGrow_rotB {C W x : Fin k} : (rotB C W x).NoGrow := rfl

theorem cnt_rotB (M : ℕ) (C W x : Fin k) (s : Store k) (hw : 0 < (s W).length) :
    cnt M (rotB C W x) s = 2 * M + 4 + (s W).length * (4 * M + 8) := by
  rw [rotB, cnt_cloop_const M C W _ (2 * M + 4) (fun t => by
    simp only [push, sin, cnt, Prim.pad, ite_self]; ring) s hw]
  ring

theorem rot_replicate (j z : ℕ) (b : Bool) : rot j (List.replicate z b) = List.replicate z b := by
  rw [rot, List.drop_replicate, List.take_replicate, ← List.replicate_add]
  congr 1; omega

/-- The round of `rotD`. -/
def rotDBody (C W Dc x Zd : Fin k) : Prog k :=
  seq (ifBlank Dc (rotB C W Zd) (negRot C W x)) (prim (.tail Dc))

/-- `x := X^{−d} x` for `d = |D| ≤ |V|`, in `|V|` rounds. -/
def rotD (C W V Dc D x Zd Cr : Fin k) : Prog k :=
  seq (prim (.copy Dc D)) (cloop Cr V (rotDBody C W Dc x Zd))

section RotD

variable {C W V Dc D x Zd Cr : Fin k}

theorem run_rotD (hnd : [C, W, V, Dc, D, x, Zd, Cr].Nodup) (s : Store k) (hC : s C = [])
    (hCr : s Cr = []) {d z : ℕ} (hD : s D = List.replicate d true) (hd : d ≤ (s V).length)
    (hZ : s Zd = List.replicate z false) (hz : (s W).length ≤ z)
    (hx : (s W).length ≤ (s x).length) :
    run (rotD C W V Dc D x Zd Cr) s = Function.update (Function.update s
      x ((rotW (s W).length)^[d] (s x))) Dc [] := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hCW, hCV, hCDc, hCD, hCx, hCZ, hCCr⟩, ⟨hWV, hWDc, hWD, hWx, hWZ, hWCr⟩,
    ⟨hVDc, hVD, hVx, hVZ, hVCr⟩, ⟨hDcD, hDcx, hDcZ, hDcCr⟩, ⟨hDx, hDZ, hDCr⟩, ⟨hxZ, hxCr⟩,
    hZCr, -⟩ := hnd
  set K := (s W).length
  have hlen : ∀ j, ((rotW K)^[j] (s x)).length = (s x).length := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', length_rotW (by rw [ih]; exact hx), ih]
  let G : ℕ → Store k := fun j => Function.update (Function.update s
    x ((rotW K)^[min j d] (s x))) Dc (List.replicate (d - j) true)
  have h0 : run (prim (.copy Dc D)) s = G 0 := by
    simp [G, hD]
  have hfin : G (s V).length = Function.update (Function.update s
      x ((rotW K)^[d] (s x))) Dc [] := by
    simp only [G, Nat.min_eq_right hd, Nat.sub_eq_zero_of_le hd, List.replicate_zero]
  rw [rotD, run_seq, h0, ← hfin]
  have hV : (G 0) V = s V := by
    simp only [G, Function.update_apply]; split_ifs <;> simp_all
  rw [← hV]
  refine run_cloop Cr V _ G (G 0) rfl (by
    simp only [G, Function.update_apply]; split_ifs <;> simp_all) fun j hj w => ?_
  rw [hV] at hj
  have tW : (Function.update (G j) Cr w) W = s W := by
    simp only [G, Function.update_apply]; split_ifs <;> simp_all
  have tC : (Function.update (G j) Cr w) C = [] := by
    simp only [G, Function.update_apply]; split_ifs <;> simp_all
  have tDc : (Function.update (G j) Cr w) Dc = List.replicate (d - j) true := by
    simp only [G, Function.update_apply]; split_ifs <;> simp_all
  have tx : (Function.update (G j) Cr w) x = (rotW K)^[min j d] (s x) := by
    simp only [G, Function.update_apply]; split_ifs <;> simp_all
  have tZ : (Function.update (G j) Cr w) Zd = List.replicate z false := by
    simp only [G, Function.update_apply]; split_ifs <;> simp_all
  simp only [rotDBody, run_seq, run_ifBlank, tDc, run_tail]
  by_cases hjd : d ≤ j
  · rw [if_pos (by simp; omega), run_rotB hCZ _ tC (by rw [tW, tZ]; simp; omega), tZ, tW,
      rot_replicate]
    funext t
    simp only [G, Function.update_apply]
    have e1 : min (j + 1) d = min j d := by omega
    have e2 : d - (j + 1) = d - j := by omega
    split_ifs <;> simp_all
  · rw [if_neg (by simp; omega), run_negRot hCx _ tC (by rw [tW, tx, hlen]; exact hx), tW, tx]
    have e1 : min (j + 1) d = min j d + 1 := by omega
    have e3 : (List.replicate (d - j) true).tail = List.replicate (d - (j + 1)) true := by
      rw [List.tail_replicate]; congr 1
    funext t
    simp only [G, Function.update_apply]
    split_ifs <;> simp_all [Function.iterate_succ_apply', rotW] <;> rfl

theorem noGrow_rotD : (rotD C W V Dc D x Zd Cr).NoGrow := rfl

theorem cnt_rotD (M : ℕ) (hWDc : W ≠ Dc) (hWx : W ≠ x) (hWZ : W ≠ Zd) (hWC : W ≠ C)
    (hWCr : W ≠ Cr) (hVDc : V ≠ Dc) (s : Store k) (hw : 0 < (s W).length) (hv : 0 < (s V).length) :
    cnt M (rotD C W V Dc D x Zd Cr) s = 2 * M + 3 + (2 * M + 4 +
      (s V).length * (2 * M + 4 + (2 * M + 4 + (s W).length * (4 * M + 8) + (2 * M + 4)))) := by
  have hpres : ∀ t : Store k, (run (rotDBody C W Dc x Zd) t) W = t W := fun t =>
    run_eq_of_preserves (rotDBody C W Dc x Zd) rfl (preserves_of_preservesB (by
      simp [rotDBody, rotB, negRot, cloop, push, npush, sin, preservesB, Prim.writes, hWDc, hWx,
        hWZ, hWC, hWDc.symm, hWx.symm, hWZ.symm, hWC.symm])) t
  have e : cnt M (rotD C W V Dc D x Zd Cr) s = 2 * M + 3 +
      cnt M (cloop Cr V (rotDBody C W Dc x Zd)) (Function.update s Dc (s D)) := by
    simp [rotD, cnt, Prim.pad]
  have hV : (Function.update s Dc (s D)) V = s V := Function.update_of_ne hVDc _ _
  rw [e]
  rw [cnt_cloop_pos M Cr V _ (fun t => t W = s W)
    (2 * M + 4 + (s W).length * (4 * M + 8) + (2 * M + 4))
    (fun t ht => by rw [roundStep, hpres]; simp [Tape.tailAt, Function.update_apply, hWCr, ht])
    (fun t ht => by
      have htW : (tailAt Cr t) W = s W := by simp [Tape.tailAt, Function.update_apply, hWCr, ht]
      simp only [rotDBody, cnt, Prim.pad]
      split_ifs
      · rw [rotB, cnt_cloop_const M C W _ (2 * M + 4) (fun u => by
          simp only [push, sin, cnt, Prim.pad, ite_self]; ring) _ (by rw [htW]; exact hw), htW]
        ring
      · rw [cnt_negRot M C W x _ (by rw [htW]; exact hw), htW]
        ring)
    _ (by simp [Function.update_apply, hWCr, hWDc]) (by rw [hV]; exact hv), hV]

end RotD

/-! ### Masks -/

/-- The bitwise disjunction. -/
def orA : DigitOp := fun x y _ => (x || y, false)

theorem carryOp_orA_rep : ∀ (n m : ℕ),
    (carryOp orA (List.replicate n false) (List.replicate m true)).2 =
      List.replicate (min m n) true ++ List.replicate (n - m) false
  | 0, m => by simp
  | n + 1, 0 => by
    have h := carryOp_orA_rep n 0
    simp only [List.replicate_succ, carryOp, orA, List.replicate_zero, List.headD_nil,
      List.tail_nil, Bool.or_false, Nat.zero_min, Nat.sub_zero, List.nil_append] at h ⊢
    rw [h]
  | n + 1, m + 1 => by
    have h := carryOp_orA_rep n m
    simp only [List.replicate_succ, carryOp, orA, List.headD_cons, List.tail_cons,
      Bool.or_true, h, Nat.succ_sub_succ, Nat.succ_min_succ, List.cons_append]

end SigabaNeo.ComponentMachines.Automorphism

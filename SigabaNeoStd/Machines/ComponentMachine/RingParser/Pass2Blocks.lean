import SigabaNeoStd.Machines.ComponentMachine.RingParser.Pass2Spec
import SigabaNeoStd.Machines.ComponentMachine.RingParser.DimsLoop
import SigabaNeoStd.Machines.ComponentMachine.Words.F1

/-!
# The check pass: generic tools and the program

* `oblB`: a decidable sufficient condition for `Obl` (bit branches between programs of the same
  shape), `obl_of_oblB`.
* `run_forN_G`, `cnt_forN_pr`: the counter idiom `forN c t body` on a family of stores `G j`, and its
  charged time when the rounds cost the same on every store of an invariant family.
* Small blocks: `rotW` (rotate a word by `|s u|` bits), `outW` (shift a word into a register),
  `takeW` (a prefix of a word), with their semantics and time.
* **The program** `pass2 : Prog 35` (see the tape table below) and its syntactic properties.

## Tapes of `pass2`

`0` CL (cell word), `1` UR (`1^m`), `2` UN (`1^N`), `3` UK (`1^K`), `4` R0 (row-`0` registers,
rotated in place), `5` BV (values, rotated in place), `6` A, `7` B, `8` OK (outputs);
scratch: `9` C (cursor), `10` BAD, `11` `1^K`, `12` `1^|CL|`, `13`–`16` `1^2`, `1^4`, `1^8`, `1^16`,
`17` `[1]`, `18` `[0]`, `19` RB (row buffer), `20` MASK (`1^K 0^((N-1)K)`), `21` X (register),
`22` SO (`sufOr` of X), `23` XB, `24` GB (popped bits), `25` P (pattern), `26` Q (prefix),
`27` `28` flags, `29` Y (register to shift out), `30`–`33` counters, `34` TNK (a word of `N K` bits).
-/

namespace SigabaNeo.ComponentMachines.RingParser

namespace Pass2

open SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines SigabaNeo.ComponentMachines.Words
open scoped Prog

variable {k : ℕ}

/-! ### A decidable criterion for obliviousness -/

/-- Two primitives with the same skeleton. -/
def primShape : Prim k → Prim k → Bool
  | .clear i, .clear i' => i == i'
  | .copy i j, .copy i' j' => i == i' && j == j'
  | .carry _ i j, .carry _ i' j' => i == i' && j == j'
  | .tail i, .tail i' => i == i'
  | .pop i j, .pop i' j' => i == i' && j == j'
  | .eq i j f, .eq i' j' f' => i == i' && j == j' && f == f'
  | .cons i _, .cons i' _ => i == i'
  | .snoc i _, .snoc i' _ => i == i'
  | .consHead i j, .consHead i' j' => i == i' && j == j'
  | .snocHead i j, .snocHead i' j' => i == i' && j == j'
  | _, _ => false

theorem skel_of_primShape : ∀ {p q : Prim k}, primShape p q = true → p.skel = q.skel := by
  intro p q h
  cases p <;> cases q <;> simp_all [primShape, Prim.skel]

/-- Two programs with the same skeleton. -/
def sameShape : Prog k → Prog k → Bool
  | prim p, prim q => primShape p q
  | coin i, coin j => i == j
  | seq p q, seq p' q' => sameShape p p' && sameShape q q'
  | ifBlank i p q, ifBlank j p' q' => i == j && sameShape p p' && sameShape q q'
  | ifBit i p q, ifBit j p' q' => i == j && sameShape p p' && sameShape q q'
  | loop i b, loop j b' => i == j && sameShape b b'
  | _, _ => false

theorem skel_of_sameShape : ∀ {p q : Prog k}, sameShape p q = true → p.skel = q.skel
  | prim p, prim q, h => by simp only [skel, skel_of_primShape (p := p) (q := q) h]
  | coin i, coin j, h => by simp_all [sameShape, skel]
  | seq p q, seq p' q', h => by
    simp only [sameShape, Bool.and_eq_true] at h
    simp only [skel, skel_of_sameShape h.1, skel_of_sameShape h.2]
  | ifBlank i p q, ifBlank j p' q', h => by
    simp only [sameShape, Bool.and_eq_true, beq_iff_eq] at h
    simp only [skel, h.1.1, skel_of_sameShape h.1.2, skel_of_sameShape h.2]
  | ifBit i p q, ifBit j p' q', h => by
    simp only [sameShape, Bool.and_eq_true, beq_iff_eq] at h
    simp only [skel, h.1.1, skel_of_sameShape h.1.2, skel_of_sameShape h.2]
  | loop i b, loop j b', h => by
    simp only [sameShape, Bool.and_eq_true, beq_iff_eq] at h
    simp only [skel, h.1, skel_of_sameShape h.2]
  | prim _, coin _, h | prim _, seq _ _, h | prim _, ifBlank _ _ _, h | prim _, ifBit _ _ _, h
  | prim _, loop _ _, h | coin _, prim _, h | coin _, seq _ _, h | coin _, ifBlank _ _ _, h
  | coin _, ifBit _ _ _, h | coin _, loop _ _, h | seq _ _, prim _, h | seq _ _, coin _, h
  | seq _ _, ifBlank _ _ _, h | seq _ _, ifBit _ _ _, h | seq _ _, loop _ _, h
  | ifBlank _ _ _, prim _, h | ifBlank _ _ _, coin _, h | ifBlank _ _ _, seq _ _, h
  | ifBlank _ _ _, ifBit _ _ _, h | ifBlank _ _ _, loop _ _, h | ifBit _ _ _, prim _, h
  | ifBit _ _ _, coin _, h | ifBit _ _ _, seq _ _, h | ifBit _ _ _, ifBlank _ _ _, h
  | ifBit _ _ _, loop _ _, h | loop _ _, prim _, h | loop _ _, coin _, h | loop _ _, seq _ _, h
  | loop _ _, ifBlank _ _ _, h | loop _ _, ifBit _ _ _, h => by simp [sameShape] at h

/-- Every bit branch chooses between programs of the same shape. -/
def oblB : Prog k → Bool
  | prim _ | coin _ => true
  | seq p q => oblB p && oblB q
  | ifBlank _ p q => oblB p && oblB q
  | ifBit _ p q => oblB p && oblB q && sameShape p q
  | loop _ b => oblB b

theorem obl_of_oblB : ∀ {p : Prog k}, oblB p = true → p.Obl
  | prim p, _ => .prim p
  | coin i, _ => .coin i
  | seq p q, h => by
    simp only [oblB, Bool.and_eq_true] at h
    exact .seq (obl_of_oblB h.1) (obl_of_oblB h.2)
  | ifBlank i p q, h => by
    simp only [oblB, Bool.and_eq_true] at h
    exact .ifBlank i (obl_of_oblB h.1) (obl_of_oblB h.2)
  | ifBit i p q, h => by
    simp only [oblB, Bool.and_eq_true] at h
    exact .ifBit i (obl_of_oblB h.1.1) (obl_of_oblB h.1.2) (skel_of_sameShape h.2)
  | loop i b, h => .loop i (obl_of_oblB (p := b) h)

/-! ### Loops on families of stores -/

theorem tailAt_update_self (i : Fin k) (s : Store k) (w : List Bool) :
    tailAt i (Function.update s i w) = Function.update s i w.tail := by
  rw [tailAt, Function.update_self, Function.update_idem]

theorem iter_famG (c : Fin k) (body : Prog k) (G : ℕ → Store k) (X : List Bool)
    (hstep : ∀ j < X.length, ∀ w, run body (Function.update (G j) c w) =
      Function.update (G (j + 1)) c w) :
    ∀ j ≤ X.length, (roundStep c body)^[j] (Function.update (G 0) c X) =
      Function.update (G j) c (X.drop j) := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega), roundStep, tailAt_update_self, List.tail_drop]
    exact hstep j (by omega) _

/-- **The counter idiom on a family of stores.** -/
theorem run_forN_G (c t : Fin k) (body : Prog k) (G : ℕ → Store k) (s : Store k)
    (hs : Function.update s c (s t) = Function.update (G 0) c (s t))
    (hstep : ∀ j < (s t).length, ∀ w, run body (Function.update (G j) c w) =
      Function.update (G (j + 1)) c w) :
    run (forN c t body) s = Function.update (G (s t).length) c [] := by
  rw [forN, run_seq, run_copy, hs, run_loop_roundStep, Function.update_self,
    iter_famG c body G (s t) hstep _ le_rfl, List.drop_length]

/-- A loop whose rounds all cost `R` on an invariant family of stores. -/
theorem cnt_loop_pr (M : ℕ) (c : Fin k) (body : Prog k) (Pr : Store k → Prop)
    (hupd : ∀ s w, Pr s → Pr (Function.update s c w)) (hrun : ∀ s, Pr s → Pr (run body s))
    {R : ℕ} (hR : ∀ s, Pr s → cnt M body s = R) (s : Store k) (hs : Pr s) :
    cnt M (.loop c body) s = 1 + if s c = [] then 1 else (s c).length * (2 * M + 4 + R) := by
  have hiter : ∀ j, Pr ((roundStep c body)^[j] s) := by
    intro j
    induction j with
    | zero => exact hs
    | succ j ih =>
      rw [Function.iterate_succ_apply', roundStep]
      exact hrun _ (hupd _ _ ih)
  exact cnt_loop_const M c body s fun j _ => hR _ (hupd _ _ (hiter j))

theorem cnt_forN_pr (M : ℕ) (c t : Fin k) (body : Prog k) (Pr : Store k → Prop)
    (hupd : ∀ s w, Pr s → Pr (Function.update s c w)) (hrun : ∀ s, Pr s → Pr (run body s))
    {R : ℕ} (hR : ∀ s, Pr s → cnt M body s = R) (s : Store k) (hs : Pr s) :
    cnt M (forN c t body) s =
      2 * M + 3 + (1 + if s t = [] then 1 else (s t).length * (2 * M + 4 + R)) := by
  show 2 * (M + Prim.pad (.copy c t)) + 3 + cnt M (.loop c body) (run (cp c t) s) = _
  rw [show run (cp c t) s = Function.update s c (s t) from rfl, cnt_loop_pr M c body Pr hupd hrun hR _ (hupd _ _ hs)]
  simp [Prim.pad]

/-- A loop whose rounds all cost `R` on every store. -/
theorem cnt_forN_const (M : ℕ) (c t : Fin k) (body : Prog k) {R : ℕ}
    (hR : ∀ s, cnt M body s = R) (s : Store k) :
    cnt M (forN c t body) s =
      2 * M + 3 + (1 + if s t = [] then 1 else (s t).length * (2 * M + 4 + R)) :=
  cnt_forN_pr M c t body (fun _ => True) (fun _ _ _ => trivial) (fun _ _ => trivial)
    (fun s _ => hR s) s trivial

/-! ### Costs of small programs -/

theorem cnt_push (M : ℕ) (i f : Fin k) (s : Store k) : cnt M (push i f) s = 2 * M + 4 := by
  simp only [push, cnt, sin, Prim.pad]; split_ifs <;> ring

theorem cnt_condPush (M : ℕ) (g y b : Fin k) (s : Store k) :
    cnt M (condPush g y b) s = 2 * M + 5 := by
  simp only [condPush, cnt, push, sin, Prim.pad]; split_ifs <;> ring

theorem cnt_condCarry (M : ℕ) (f i j : Fin k) (op₁ op₂ : DigitOp) (s : Store k) :
    cnt M (condCarry f i j op₁ op₂) s = 2 * M + 4 := by
  simp only [condCarry, cnt, Prim.pad]; split_ifs <;> ring

theorem cnt_repP' (M : ℕ) (p : Prog k) {c : ℕ} (hc : ∀ s, cnt M p s = c) :
    ∀ n s, cnt M (repP p n) s = (n + 1) * c
  | 0, s => by simp [repP, hc s]
  | n + 1, s => by
    rw [repP, cnt, hc s, cnt_repP' M p hc n]; ring

/-! ### Rotations -/

theorem run_repP_condPush {g C : Fin k} (hgC : g ≠ C) :
    ∀ (n : ℕ) (s : Store k), run (repP (condPush g C C) n) s =
      Function.update s C (if hd (s g) = true then (s C).rotate (n + 1) else s C)
  | 0, s => by
    simp only [repP, run_condPush, tail_append_hd]
  | n + 1, s => by
    rw [repP, run_seq, run_condPush, run_repP_condPush hgC n, Function.update_self,
      Function.update_of_ne hgC, Function.update_idem, tail_append_hd]
    split_ifs <;> simp [List.rotate_rotate, Nat.add_comm 1]

/-- `rotW c u W`: rotate the word on `W` by `|s u|` bits, counting on `c`. -/
def rotW (c u W : Fin k) : Prog k := forN c u (push W W)

theorem run_rotW {c u W : Fin k} (hcu : c ≠ u) (hcW : c ≠ W) (huW : u ≠ W) (s : Store k)
    (hc : s c = []) :
    run (rotW c u W) s = Function.update s W ((s W).rotate (s u).length) := by
  rw [rotW, run_forN_G c u _ (fun j => Function.update s W ((s W).rotate j)) s (by simp)
    (fun j _ w => by
      rw [run_push, Function.update_of_ne hcW.symm, Function.update_self, tail_append_hd,
        List.rotate_rotate]
      funext t
      by_cases h1 : t = W
      · subst h1; simp [hcW.symm]
      · by_cases h2 : t = c
        · subst h2; simp [h1]
        · simp [h1, h2])]
  funext t
  by_cases htc : t = c
  · subst htc; simp [hcW, hc]
  · simp [htc, Function.update_apply]

theorem cnt_rotW (M : ℕ) (c u W : Fin k) (s : Store k) :
    cnt M (rotW c u W) s =
      2 * M + 3 + (1 + if s u = [] then 1 else (s u).length * (4 * M + 8)) := by
  rw [rotW, cnt_forN_const M c u _ (cnt_push M W W)]; ring_nf

/-- `outW c u d Y`: shift the `|s u|` bits of `Y` into the register `d`, consuming them. -/
def outW (c u d Y : Fin k) : Prog k := forN c u (push d Y ⨾ tl Y)

theorem run_outW {c u d Y : Fin k} (hcu : c ≠ u) (hcd : c ≠ d) (hcY : c ≠ Y) (hud : u ≠ d)
    (huY : u ≠ Y) (hdY : d ≠ Y) (s : Store k) (hc : s c = []) (hY : (s Y).length = (s u).length) :
    run (outW c u d Y) s = Function.update (Function.update s d (qd (s d) (s Y))) Y [] := by
  rw [outW, run_forN_G c u _ (fun j => Function.update (Function.update s d
      (qd (s d) ((s Y).take j))) Y ((s Y).drop j)) s (by simp [qd_nil])
    (fun j hj w => by
      have hj' : j < (s Y).length := by omega
      rw [run_seq, run_push, run_tail]
      simp only [Function.update_of_ne hcd.symm, Function.update_of_ne hcY.symm,
        Function.update_of_ne hdY.symm, Function.update_of_ne hdY, Function.update_self]
      rw [List.drop_eq_getElem_cons hj']
      simp only [hd_cons, List.tail_cons, ← qd_single, qd_append, List.take_concat_get']
      funext t
      by_cases ht1 : t = Y
      · subst ht1; simp [hcY.symm]
      · by_cases ht2 : t = d
        · subst ht2; simp [hcd.symm, hdY]
        · by_cases ht3 : t = c
          · subst ht3; simp [hcd, hcY]
          · simp [ht1, ht2, ht3])]
  rw [hY.symm, List.take_length, List.drop_length]
  funext t
  by_cases htc : t = c
  · subst htc; simp [hcd, hcY, hc]
  · simp [htc]

theorem cnt_outW (M : ℕ) (c u d Y : Fin k) (s : Store k) :
    cnt M (outW c u d Y) s =
      2 * M + 3 + (1 + if s u = [] then 1 else (s u).length * (6 * M + 11)) := by
  rw [outW, cnt_forN_const M c u _ (R := 4 * M + 7)
    (fun s => by simp only [cnt, cnt_push, Prim.pad]; ring)]
  ring_nf

/-- `takeW d o src`: `d := takeD |s o| (s src)`. -/
def takeW (d o src : Fin k) : Prog k := cp d o ⨾ prim (.carry takeOp' d src)

theorem run_takeW {d o src : Fin k} (hds : d ≠ src) (s : Store k) :
    run (takeW d o src) s = Function.update s d (takeD (s o).length (s src)) := by
  simp [takeW, run_prim, Prim.apply, Function.update_of_ne hds.symm, carryOp_takeOp']

theorem cnt_takeW (M : ℕ) (d o src : Fin k) (s : Store k) :
    cnt M (takeW d o src) s = 2 * (2 * M + 3) := by
  simp only [takeW, cnt, Prim.pad]; ring

end Pass2

end SigabaNeo.ComponentMachines.RingParser

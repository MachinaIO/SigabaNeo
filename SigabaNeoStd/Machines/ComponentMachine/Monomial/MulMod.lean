import SigabaNeoStd.Machines.ComponentMachine.Monomial.Basic
import SigabaNeoStd.Machines.Prog.WordModBlocks

/-!
# Modular multiplication without growth

`mulModX r a b q c n`: `r := a b mod q`, the Horner multiplication `Prog.mulModB` with the
doubling done by one shift (`sin`), so that the block never lengthens a word (`noGrow_mulModX`).
It runs as `mulModB` (`run_mulModX`), it is oblivious (`obl_mulModX`), and it is charged
`Θ(|b| M)` on words at most `M` long (`cnt_mulModX`).
-/

namespace SigabaNeo.ComponentMachines.Monomial

open SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines

variable {k : ℕ}

/-- One Horner round of `Prog.mulModB`, doubling by a shift. -/
def hornerX (r a b q c : Fin k) : Prog k :=
  seqs (sin false r) [condSub r q c, ifBit b (add r a) (prim (.carry keepOp r a)), prim (.tail b),
    condSub r q c]

/-- `r := a b mod q`, consuming `b` (as `Prog.mulModB`). -/
def mulModX (r a b q c n : Fin k) : Prog k :=
  seq (prim (.copy r a)) <| seq (sub r a) <| seq (prim (.copy n b)) (loop n (hornerX r a b q c))

theorem run_hornerX (r a b q c : Fin k) : run (hornerX r a b q c) = run (hornerBody r a b q c) := by
  funext s
  simp only [hornerX, hornerBody, seqs, run_seq, run_sin, run_prim, Prim.apply,
    Function.update_self, Function.update_idem]

theorem run_mulModX (r a b q c n : Fin k) : run (mulModX r a b q c n) = run (mulModB r a b q c n) := by
  funext s
  simp only [mulModX, mulModB, run_seq, run_loop, run_hornerX]

/-- **The run of the multiplication**, with the result as a word. -/
theorem run_mulModX_eq {r a b q c n : Fin k} (hra : r ≠ a) (hrb : r ≠ b) (hrq : r ≠ q)
    (hrc : r ≠ c) (hrn : r ≠ n) (hab : a ≠ b) (hac : a ≠ c) (han : a ≠ n) (hbq : b ≠ q)
    (hbc : b ≠ c) (hbn : b ≠ n) (hqc : q ≠ c) (hqn : q ≠ n) (hcn : c ≠ n)
    (s : Store k) {m : ℕ} (hla : (s a).length = m + 1) (hlq : (s q).length = m + 1)
    (hq : bitsVal (s q) < 2 ^ m) (ha : bitsVal (s a) < bitsVal (s q)) (hc : s c = [])
    (hn : s n = []) :
    run (mulModX r a b q c n) s = Function.update (Function.update s r
      (Circuit.Component.bitsBE (m + 1) (bitsVal (s a) * bitsVal (s b) % bitsVal (s q)))) b [] := by
  obtain ⟨R, hRl, hRv, h⟩ := run_mulModB hra hrb hrq hrc hrn hab hac han hbq hbc hbn hqc hqn hcn
    s hla hlq hq ha hc hn
  rw [run_mulModX, h, eq_bitsBE hRl hRv]

theorem noGrow_mulModX (r a b q c n : Fin k) : (mulModX r a b q c n).NoGrow := rfl

theorem coinFree_mulModX (r a b q c n : Fin k) : (mulModX r a b q c n).CoinFree := rfl

theorem obl_mulModX (r a b q c n : Fin k) : (mulModX r a b q c n).Obl := by
  simp only [mulModX, hornerX, seqs, condSub, sin, add, sub]
  repeat' first
    | exact Obl.prim _
    | apply Obl.seq
    | apply Obl.loop
    | exact Obl.ifBit _ (Obl.prim _) (Obl.prim _) rfl

theorem wf_mulModX {r a b q c n : Fin k} (hnr : n ≠ r) (hnb : n ≠ b) (hnc : n ≠ c) :
    (mulModX r a b q c n).WF := by
  refine ⟨trivial, trivial, trivial, ?_, ?_⟩
  · simp [hornerX, seqs, condSub, sin, add, Prog.WF]
  · simp [hornerX, seqs, condSub, sin, add, Preserves, Prim.writes, hnr, hnb, hnc]

theorem preserves_mulModX {r a b q c n i : Fin k} (hir : i ≠ r) (hib : i ≠ b) (hic : i ≠ c)
    (hin : i ≠ n) : (mulModX r a b q c n).Preserves i := by
  simp [mulModX, hornerX, seqs, condSub, sin, add, sub, Preserves, Prim.writes, hir, hib, hic,
    hin, Ne.symm hin]

theorem cnt_hornerX (M : ℕ) (r a b q c : Fin k) (t : Store k) :
    cnt M (hornerX r a b q c) t = 26 * M + 42 := by
  simp only [hornerX, seqs, condSub, sin, add, sub, cnt, Prim.pad, ite_self]
  ring

/-- **The charged time of the multiplication.** -/
theorem cnt_mulModX (M : ℕ) {r a b q c n : Fin k} (hrb : r ≠ b) (s : Store k) :
    cnt M (mulModX r a b q c n) s =
      3 * (2 * M + 3) + 1 + (s b).length * (28 * M + 46) + (if s b = [] then 1 else 0) := by
  have e : cnt M (mulModX r a b q c n) s = 3 * (2 * M + 3) +
      cnt M (loop n (hornerX r a b q c))
        (run (prim (.copy n b)) (run (sub r a) (run (prim (.copy r a)) s))) := by
    simp only [mulModX, cnt, sub, Prim.pad]; ring
  have hn : (run (prim (.copy n b)) (run (sub r a) (run (prim (.copy r a)) s))) n = s b := by
    simp [run_prim, Prim.apply, Function.update_of_ne hrb.symm]
  rw [e, cnt_loop_const M n _ _ (R := 26 * M + 42) fun j _ => cnt_hornerX M r a b q c _, hn]
  split_ifs with h
  · simp [h]
  · ring

end SigabaNeo.ComponentMachines.Monomial

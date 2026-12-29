import SigabaNeoStd.Machines.ComponentMachine.Unary
import SigabaNeoStd.Machines.Prog.Macros

/-!
# Loops on abstract store families, and unary arithmetic blocks

Generic tools for the prephase of the `ParseInst` machine:

* `iter_roundG`, `run_loopG`, `maxLe_loopG`, `cnt_loopG`: a loop whose body maps the store
  `G a` (with any word on the counter) to `G (a + 1)`; its iterates, result, length bound and
  charged time.
* `repP p n`: `p` run `n + 1` times, with `run_repP`, `maxLe_repP`, `cnt_repP`.
* `addU a d c`: append `|s a|` ones to tape `d` (counter `c`).
* `mulU a b d c t`: append `|s a| * |s b|` ones to tape `d` (counters `c`, `t`).
* `powU e d c t`: tape `d` (blank) becomes `1^(2^|s e|)`.

Every block is coin-free and well formed; their time is given in the style of
`SigabaNeo.ComponentMachines.cnt`.
-/

namespace SigabaNeo.ComponentMachines.ExpLUTParse

open SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines

variable {k : ℕ}

/-! ### Loops on store families -/

section Loop

variable (i : Fin k) (body : Prog k) (G : ℕ → Store k) (w : List Bool)

theorem iter_roundG
    (hstep : ∀ a v, a < w.length →
      run body (Function.update (G a) i v) = Function.update (G (a + 1)) i v) :
    ∀ j ≤ w.length, (roundStep i body)^[j] (Function.update (G 0) i w) =
      Function.update (G j) i (w.drop j) := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega), roundStep, tailAt, Function.update_self,
      Function.update_idem, List.tail_drop]
    exact hstep j _ (by omega)

theorem run_loopG
    (hstep : ∀ a v, a < w.length →
      run body (Function.update (G a) i v) = Function.update (G (a + 1)) i v) :
    run (.loop i body) (Function.update (G 0) i w) = Function.update (G w.length) i [] := by
  rw [run_loop_roundStep, Function.update_self, iter_roundG i body G w hstep _ le_rfl,
    List.drop_length]

theorem maxLe_loopG
    (hstep : ∀ a v, a < w.length →
      run body (Function.update (G a) i v) = Function.update (G (a + 1)) i v) {M : ℕ}
    (h : ∀ j < w.length, maxLen (Function.update (G j) i (w.drop j)) ≤ M ∧
      MaxLe M body (Function.update (G j) i (w.drop (j + 1)))) :
    MaxLe M (.loop i body) (Function.update (G 0) i w) := by
  intro j hj
  rw [Function.update_self] at hj
  rw [iter_roundG i body G w hstep j hj.le, tailAt, Function.update_self, Function.update_idem,
    List.tail_drop]
  exact h j hj

theorem cnt_loopG
    (hstep : ∀ a v, a < w.length →
      run body (Function.update (G a) i v) = Function.update (G (a + 1)) i v) (M : ℕ) :
    cnt M (.loop i body) (Function.update (G 0) i w) = 1 +
      if w = [] then 1 else ∑ j ∈ Finset.range w.length,
        ((2 * M + 3 + cnt M body (Function.update (G j) i (w.drop (j + 1)))) + 1) := by
  simp only [cnt, Function.update_self]
  split_ifs
  · rfl
  · congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [iter_roundG i body G w hstep j (Finset.mem_range.mp hj).le, tailAt, Function.update_self,
      Function.update_idem, List.tail_drop]

/-- A loop whose rounds all cost `R`. -/
theorem cnt_loopG_const
    (hstep : ∀ a v, a < w.length →
      run body (Function.update (G a) i v) = Function.update (G (a + 1)) i v) (M : ℕ) {R : ℕ}
    (hR : ∀ j < w.length, cnt M body (Function.update (G j) i (w.drop (j + 1))) = R) :
    cnt M (.loop i body) (Function.update (G 0) i w) =
      1 + if w = [] then 1 else w.length * (2 * M + 4 + R) := by
  rw [cnt_loopG i body G w hstep M]
  split_ifs
  · rfl
  · rw [Finset.sum_congr rfl fun j hj => by rw [hR j (Finset.mem_range.mp hj)],
      Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring

/-- A loop whose rounds cost at most `R j`. -/
theorem cnt_loopG_le
    (hstep : ∀ a v, a < w.length →
      run body (Function.update (G a) i v) = Function.update (G (a + 1)) i v) (M : ℕ)
    {R : ℕ → ℕ} (hR : ∀ j < w.length, cnt M body (Function.update (G j) i (w.drop (j + 1))) ≤ R j) :
    cnt M (.loop i body) (Function.update (G 0) i w) ≤
      2 + ∑ j ∈ Finset.range w.length, (2 * M + 4 + R j) := by
  rw [cnt_loopG i body G w hstep M]
  split_ifs
  · omega
  · have := Finset.sum_le_sum fun j (hj : j ∈ Finset.range w.length) =>
      (show 2 * M + 3 + cnt M body (Function.update (G j) i (w.drop (j + 1))) + 1 ≤
        2 * M + 4 + R j by have := hR j (Finset.mem_range.mp hj); omega)
    omega

end Loop

/-! ### Repetition -/

/-- `p` run `n + 1` times. -/
def repP (p : Prog k) : ℕ → Prog k
  | 0 => p
  | n + 1 => .seq p (repP p n)

theorem wf_repP {p : Prog k} (hp : p.WF) : ∀ n, (repP p n).WF
  | 0 => hp
  | n + 1 => ⟨hp, wf_repP hp n⟩

theorem coinFree_repP {p : Prog k} (hp : p.CoinFree) : ∀ n, (repP p n).CoinFree
  | 0 => hp
  | n + 1 => by
    show (p.coinFreeB && (repP p n).coinFreeB) = true
    rw [show p.coinFreeB = true from hp, show (repP p n).coinFreeB = true from coinFree_repP hp n]
    rfl

theorem obl_repP {p : Prog k} (hp : p.Obl) : ∀ n, (repP p n).Obl
  | 0 => hp
  | n + 1 => .seq hp (obl_repP hp n)

theorem preserves_repP {p : Prog k} {t : Fin k} (hp : p.Preserves t) : ∀ n, (repP p n).Preserves t
  | 0 => hp
  | n + 1 => ⟨hp, preserves_repP hp n⟩

section Rep

variable (p : Prog k) (F : ℕ → Store k)

theorem run_repP (h : ∀ a, run p (F a) = F (a + 1)) :
    ∀ n a, run (repP p n) (F a) = F (a + n + 1)
  | 0, a => h a
  | n + 1, a => by
    rw [repP, run_seq, h a, run_repP h n (a + 1)]
    congr 1; omega

theorem maxLe_repP (h : ∀ a, run p (F a) = F (a + 1)) {M : ℕ} :
    ∀ n a, (∀ b ≤ n, MaxLe M p (F (a + b))) → MaxLe M (repP p n) (F a)
  | 0, a, hb => by simpa [repP] using hb 0 le_rfl
  | n + 1, a, hb => by
    refine ⟨by simpa using hb 0 (by omega), ?_⟩
    rw [h a]
    exact maxLe_repP h n (a + 1) fun b hbn => by
      rw [show a + 1 + b = a + (b + 1) by omega]; exact hb (b + 1) (by omega)

theorem cnt_repP (h : ∀ a, run p (F a) = F (a + 1)) (M : ℕ) {c : ℕ}
    (hc : ∀ a, cnt M p (F a) = c) : ∀ n a, cnt M (repP p n) (F a) = (n + 1) * c
  | 0, a => by simp [repP, hc a]
  | n + 1, a => by
    rw [repP, cnt, hc a, h a, cnt_repP h M hc n (a + 1)]
    ring

theorem cnt_repP_le (h : ∀ a, run p (F a) = F (a + 1)) (M : ℕ) {c : ℕ}
    (hc : ∀ a, cnt M p (F a) ≤ c) : ∀ n a, cnt M (repP p n) (F a) ≤ (n + 1) * c
  | 0, a => by simpa [repP] using hc a
  | n + 1, a => by
    rw [repP, cnt, h a]
    have := cnt_repP_le h M hc n (a + 1)
    have := hc a
    nlinarith

end Rep

/-! ### Store bounds and unfolding -/

theorem cnt_seq (M : ℕ) (p q : Prog k) (s : Store k) :
    cnt M (.seq p q) s = cnt M p s + cnt M q (run p s) := rfl

theorem cnt_prim (M : ℕ) (p : Prim k) (s : Store k) : cnt M (.prim p) s = 2 * (M + p.pad) + 3 :=
  rfl

/-- A loop-free program keeps every word at most `maxLen s + pcount p` long. -/
theorem maxLe_of_loopFree : ∀ (p : Prog k), p.LoopFree → p.CoinFree → ∀ (s : Store k) {M : ℕ},
    maxLen s + pcount p ≤ M → MaxLe M p s
  | prim _, _, _, s, M, h => by show maxLen s ≤ M; simp only [pcount] at h; omega
  | coin _, _, hc, _, _, _ => absurd hc (by simp [CoinFree, coinFreeB])
  | seq p q, hl, hc, s, M, h => by
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at hc
    simp only [pcount] at h
    refine ⟨maxLe_of_loopFree p hl.1 hc.1 s (by omega), maxLe_of_loopFree q hl.2 hc.2 _ ?_⟩
    have h1 := maxLen_run_le p hc.1 (le_refl (maxLen s))
    have h2 := lenBound_le_pcount p hl.1 (maxLen s)
    omega
  | ifBlank i p q, hl, hc, s, M, h => by
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at hc
    simp only [pcount] at h
    show if _ then _ else _
    split_ifs
    · exact maxLe_of_loopFree p hl.1 hc.1 s (by omega)
    · exact maxLe_of_loopFree q hl.2 hc.2 s (by omega)
  | ifBit i p q, hl, hc, s, M, h => by
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at hc
    simp only [pcount] at h
    show if _ then _ else _
    split_ifs
    · exact maxLe_of_loopFree p hl.1 hc.1 s (by omega)
    · exact maxLe_of_loopFree q hl.2 hc.2 s (by omega)
  | loop _ _, hl, _, _, _, _ => hl.elim

theorem maxLen_le_of {s : Store k} {M : ℕ} (h : ∀ i, (s i).length ≤ M) : maxLen s ≤ M :=
  (maxLen_le_iff s M).mpr h

/-! ### Appending ones -/

/-- Append `|s a|` ones to tape `d`, counting on tape `c`. -/
def addU (a d c : Fin k) : Prog k := .seq (.prim (.copy c a)) (.loop c (.prim (.snoc d true)))

section AddU

variable {a d c : Fin k}

theorem wf_addU (hcd : c ≠ d) : (addU a d c).WF := by
  simp [addU, Prog.WF, Prog.Preserves, Prim.writes, hcd]

theorem coinFree_addU : (addU a d c).CoinFree := rfl

theorem obl_addU : (addU a d c).Obl := .seq (.prim _) (.loop _ (.prim _))

theorem preserves_addU {t : Fin k} (htc : t ≠ c) (htd : t ≠ d) : (addU a d c).Preserves t := by
  simp [addU, Prog.Preserves, Prim.writes, htc, htd, htc.symm, htd.symm]

/-- The stores of the rounds of `addU`. -/
def addG (s : Store k) (d : Fin k) (j : ℕ) : Store k :=
  Function.update s d (s d ++ List.replicate j true)

theorem addG_zero (s : Store k) (d : Fin k) : addG s d 0 = s := by simp [addG]

theorem step_addG (hcd : c ≠ d) (s : Store k) :
    ∀ j v, run (.prim (.snoc d true)) (Function.update (addG s d j) c v) =
      Function.update (addG s d (j + 1)) c v := by
  intro j v
  funext t
  simp only [run_prim, Prim.apply, addG, Function.update_of_ne hcd.symm, Function.update_self]
  by_cases htd : t = d
  · subst htd; simp [hcd.symm, List.replicate_succ']
  · by_cases htc : t = c
    · subst htc; simp [htd]
    · simp [htd, htc]

theorem run_addU (hca : c ≠ a) (hcd : c ≠ d) (s : Store k) :
    run (addU a d c) s =
      Function.update (Function.update s d (s d ++ List.replicate (s a).length true)) c [] := by
  have e : run (.prim (.copy c a)) s = Function.update (addG s d 0) c (s a) := by
    rw [addG_zero]; rfl
  rw [addU, run_seq, e, run_loopG c _ (addG s d) (s a) (fun j v _ => step_addG hcd s j v)]
  rfl

theorem run_addU' (hca : c ≠ a) (hcd : c ≠ d) (s : Store k) (hc : s c = []) :
    run (addU a d c) s = Function.update s d (s d ++ List.replicate (s a).length true) := by
  rw [run_addU hca hcd]
  funext t
  by_cases htc : t = c
  · subst htc; simp [hcd, hc]
  · simp [htc]

theorem maxLe_addU (hca : c ≠ a) (hcd : c ≠ d) (s : Store k) {M : ℕ} (hs : maxLen s ≤ M)
    (hd : (s d).length + (s a).length ≤ M) : MaxLe M (addU a d c) s := by
  have e : run (.prim (.copy c a)) s = Function.update (addG s d 0) c (s a) := by
    rw [addG_zero]; rfl
  have hG : ∀ j ≤ (s a).length, maxLen (addG s d j) ≤ M := fun j hj =>
    maxLen_update_le _ _ _ hs (by simp; omega)
  have ha : (s a).length ≤ M := (length_le_maxLen s a).trans hs
  refine ⟨hs, ?_⟩
  show MaxLe M (.loop c _) (run (.prim (.copy c a)) s)
  rw [e]
  refine maxLe_loopG c _ (addG s d) (s a) (fun j v _ => step_addG hcd s j v) fun j hj => ⟨?_, ?_⟩
  · exact maxLen_update_le _ _ _ (hG j hj.le) (by simp; omega)
  · exact maxLen_update_le _ _ _ (hG j hj.le) (by simp; omega)

theorem cnt_addU (hca : c ≠ a) (hcd : c ≠ d) (s : Store k) (M : ℕ) :
    cnt M (addU a d c) s = 2 * M + 3 + (1 + if s a = [] then 1 else
      (s a).length * (4 * M + 9)) := by
  have e : run (.prim (.copy c a)) s = Function.update (addG s d 0) c (s a) := by
    rw [addG_zero]; rfl
  rw [addU, cnt_seq, cnt_prim, e, cnt_loopG_const c _ (addG s d) (s a)
    (fun j v _ => step_addG hcd s j v) M (R := 2 * M + 5) fun j _ => by simp [cnt, Prim.pad]; ring]
  simp only [Prim.pad]
  split_ifs <;> ring

theorem cnt_addU_le (hca : c ≠ a) (hcd : c ≠ d) (s : Store k) (M : ℕ) :
    cnt M (addU a d c) s ≤ 9 * (M + 1) * ((s a).length + 1) := by
  rw [cnt_addU hca hcd]
  split_ifs <;> nlinarith

end AddU

/-! ### Products -/

/-- Append `|s a| * |s b|` ones to tape `d`, counting on tapes `c` and `t`. -/
def mulU (a b d c t : Fin k) : Prog k := .seq (.prim (.copy c a)) (.loop c (addU b d t))

section MulU

variable {a b d c t : Fin k}

theorem wf_mulU (hcd : c ≠ d) (hct : c ≠ t) (htd : t ≠ d) : (mulU a b d c t).WF := by
  simp [mulU, addU, Prog.WF, Prog.Preserves, Prim.writes, hcd, hct, htd, hcd.symm, hct.symm, htd.symm]

theorem coinFree_mulU : (mulU a b d c t).CoinFree := rfl

theorem obl_mulU : (mulU a b d c t).Obl := .seq (.prim _) (.loop _ obl_addU)

theorem preserves_mulU {x : Fin k} (hxc : x ≠ c) (hxd : x ≠ d) (hxt : x ≠ t) :
    (mulU a b d c t).Preserves x := by
  simp [mulU, addU, Prog.Preserves, Prim.writes, hxc, hxd, hxt, hxc.symm, hxd.symm, hxt.symm]

/-- The stores of the rounds of `mulU`. -/
def mulG (s : Store k) (b d : Fin k) (j : ℕ) : Store k :=
  Function.update s d (s d ++ List.replicate (j * (s b).length) true)

theorem mulG_zero (s : Store k) (b d : Fin k) : mulG s b d 0 = s := by simp [mulG]

section

variable (hca : c ≠ a) (hcb : c ≠ b) (hcd : c ≠ d) (hct : c ≠ t) (htb : t ≠ b) (htd : t ≠ d)
  (hbd : b ≠ d)
include hca hcb hcd hct htb htd hbd

theorem step_mulG (s : Store k) (ht : s t = []) :
    ∀ j v, run (addU b d t) (Function.update (mulG s b d j) c v) =
      Function.update (mulG s b d (j + 1)) c v := by
  intro j v
  rw [run_addU' htb htd _ (by simp [mulG, hct.symm, htd, ht])]
  funext x
  simp only [mulG, Function.update_of_ne hcb.symm, Function.update_of_ne hbd,
    Function.update_of_ne hcd.symm, Function.update_self]
  by_cases hxd : x = d
  · subst hxd; simp [hcd.symm, Nat.succ_mul, ← List.replicate_add]
  · by_cases hxc : x = c
    · subst hxc; simp [hxd]
    · simp [hxd, hxc]

theorem run_mulU (s : Store k) (ht : s t = []) :
    run (mulU a b d c t) s = Function.update (Function.update s d
      (s d ++ List.replicate ((s a).length * (s b).length) true)) c [] := by
  have e : run (.prim (.copy c a)) s = Function.update (mulG s b d 0) c (s a) := by
    rw [mulG_zero]; rfl
  rw [mulU, run_seq, e, run_loopG c _ (mulG s b d) (s a)
    (fun j v _ => step_mulG hca hcb hcd hct htb htd hbd s ht j v)]
  rfl

theorem run_mulU' (s : Store k) (ht : s t = []) (hc : s c = []) :
    run (mulU a b d c t) s =
      Function.update s d (s d ++ List.replicate ((s a).length * (s b).length) true) := by
  rw [run_mulU hca hcb hcd hct htb htd hbd s ht]
  funext x
  by_cases hxc : x = c
  · subst hxc; simp [hcd, hc]
  · simp [hxc]

theorem maxLe_mulU (s : Store k) (ht : s t = []) {M : ℕ} (hs : maxLen s ≤ M)
    (hd : (s d).length + (s a).length * (s b).length ≤ M) : MaxLe M (mulU a b d c t) s := by
  have e : run (.prim (.copy c a)) s = Function.update (mulG s b d 0) c (s a) := by
    rw [mulG_zero]; rfl
  have ha : (s a).length ≤ M := (length_le_maxLen s a).trans hs
  have hG : ∀ j ≤ (s a).length, maxLen (mulG s b d j) ≤ M := fun j hj =>
    maxLen_update_le _ _ _ hs (by
      have := Nat.mul_le_mul_right (s b).length hj
      simp; omega)
  refine ⟨hs, ?_⟩
  show MaxLe M (.loop c _) (run (.prim (.copy c a)) s)
  rw [e]
  refine maxLe_loopG c _ (mulG s b d) (s a)
    (fun j v _ => step_mulG hca hcb hcd hct htb htd hbd s ht j v) fun j hj => ⟨?_, ?_⟩
  · exact maxLen_update_le _ _ _ (hG j hj.le) (by simp; omega)
  · refine maxLe_addU htb htd _ (maxLen_update_le _ _ _ (hG j hj.le) (by simp; omega)) ?_
    have := Nat.mul_le_mul_right (s b).length (show j + 1 ≤ (s a).length by omega)
    simp [mulG, hcd.symm, hcb.symm, hbd, Function.update_of_ne hbd.symm]
    rw [Nat.succ_mul] at this
    omega

theorem cnt_mulU_le (s : Store k) (ht : s t = []) (M : ℕ) :
    cnt M (mulU a b d c t) s ≤
      9 * (M + 1) * ((s a).length * (s b).length + (s a).length + 1) := by
  have e : run (.prim (.copy c a)) s = Function.update (mulG s b d 0) c (s a) := by
    rw [mulG_zero]; rfl
  rw [mulU, cnt_seq, cnt_prim, e]
  have hb : ∀ j, (Function.update (mulG s b d j) c ((s a).drop (j + 1))) b = s b := by
    intro j; simp [mulG, hcb.symm, hbd]
  rw [cnt_loopG_const c _ (mulG s b d) (s a)
    (fun j v _ => step_mulG hca hcb hcd hct htb htd hbd s ht j v) M
    (R := 2 * M + 3 + (1 + if s b = [] then 1 else (s b).length * (4 * M + 9)))
    fun j _ => by rw [cnt_addU htb htd, hb]]
  simp only [Prim.pad]
  have h1 := Nat.zero_le ((s a).length * (s b).length * M)
  have h2 := Nat.zero_le ((s a).length * M)
  split_ifs <;> nlinarith

end

end MulU

/-! ### Powers of two -/

/-- Tape `d` (blank) becomes `1^(2^|s e|)`: one bit, doubled once per bit of `e`. -/
def powU (e d c t : Fin k) : Prog k :=
  .seq (.prim (.snoc d true)) (.seq (.prim (.copy c e)) (.loop c (addU d d t)))

section PowU

variable {e d c t : Fin k}

theorem wf_powU (hcd : c ≠ d) (hct : c ≠ t) (htd : t ≠ d) : (powU e d c t).WF := by
  simp [powU, addU, Prog.WF, Prog.Preserves, Prim.writes, hcd, hct, htd, hcd.symm, hct.symm, htd.symm]

theorem coinFree_powU : (powU e d c t).CoinFree := rfl

theorem obl_powU : (powU e d c t).Obl :=
  .seq (.prim _) (.seq (.prim _) (.loop _ obl_addU))

theorem preserves_powU {x : Fin k} (hxc : x ≠ c) (hxd : x ≠ d) (hxt : x ≠ t) :
    (powU e d c t).Preserves x := by
  simp [powU, addU, Prog.Preserves, Prim.writes, hxc, hxd, hxt, hxc.symm, hxd.symm, hxt.symm]

/-- The stores of the rounds of `powU`. -/
def powG (s : Store k) (d : Fin k) (j : ℕ) : Store k :=
  Function.update s d (List.replicate (2 ^ j) true)

section

variable (hce : c ≠ e) (hcd : c ≠ d) (hct : c ≠ t) (htd : t ≠ d) (hde : d ≠ e)
include hce hcd hct htd hde

theorem step_powG (s : Store k) (ht : s t = []) :
    ∀ j v, run (addU d d t) (Function.update (powG s d j) c v) =
      Function.update (powG s d (j + 1)) c v := by
  intro j v
  rw [run_addU' htd htd _ (by simp [powG, hct.symm, htd, ht])]
  funext x
  simp only [powG, Function.update_of_ne hcd.symm, Function.update_self]
  by_cases hxd : x = d
  · subst hxd; simp [hcd.symm, pow_succ, Nat.mul_two, ← List.replicate_add]
  · by_cases hxc : x = c
    · subst hxc; simp [hxd]
    · simp [hxd, hxc]

theorem powU_start (s : Store k) (hd : s d = []) :
    run (.seq (.prim (.snoc d true)) (.prim (.copy c e))) s =
      Function.update (powG s d 0) c (s e) := by
  funext x
  simp only [run_seq, run_prim, Prim.apply, powG, Function.update_of_ne hde.symm, hd]
  by_cases hxc : x = c
  · subst hxc; simp [hcd, hce.symm, hde.symm, Function.update_of_ne hce]
  · simp [hxc]

theorem run_powU (s : Store k) (ht : s t = []) (hd : s d = []) (hc : s c = []) :
    run (powU e d c t) s = Function.update s d (List.replicate (2 ^ (s e).length) true) := by
  have e1 := powU_start hce hcd hct htd hde s hd
  have : run (powU e d c t) s =
      run (.loop c (addU d d t)) (run (.seq (.prim (.snoc d true)) (.prim (.copy c e))) s) := rfl
  rw [this, e1, run_loopG c _ (powG s d) (s e)
    (fun j v _ => step_powG hce hcd hct htd hde s ht j v)]
  funext x
  by_cases hxc : x = c
  · subst hxc; simp [powG, hcd, hc]
  · simp [hxc, powG]

theorem maxLe_powU (s : Store k) (ht : s t = []) (hd : s d = []) {M : ℕ} (hs : maxLen s ≤ M)
    (hM : 2 ^ (s e).length ≤ M) : MaxLe M (powU e d c t) s := by
  have e1 := powU_start hce hcd hct htd hde s hd
  have he : (s e).length ≤ M := (length_le_maxLen s e).trans hs
  have hpow : ∀ j ≤ (s e).length, 2 ^ j ≤ M := fun j hj =>
    (Nat.pow_le_pow_right (by norm_num) hj).trans hM
  have hG : ∀ j ≤ (s e).length, maxLen (powG s d j) ≤ M := fun j hj =>
    maxLen_update_le _ _ _ hs (by simpa using hpow j hj)
  have h1 : 1 ≤ M := (Nat.one_le_two_pow).trans hM
  refine ⟨hs, ?_, ?_⟩
  · exact maxLen_update_le _ _ _ hs (by simp [hd]; omega)
  · show MaxLe M (.loop c _) (run (.seq (.prim (.snoc d true)) (.prim (.copy c e))) s)
    rw [e1]
    refine maxLe_loopG c _ (powG s d) (s e)
      (fun j v _ => step_powG hce hcd hct htd hde s ht j v) fun j hj => ⟨?_, ?_⟩
    · exact maxLen_update_le _ _ _ (hG j hj.le) (by simp; omega)
    · refine maxLe_addU htd htd _ (maxLen_update_le _ _ _ (hG j hj.le) (by simp; omega)) ?_
      have := hpow (j + 1) hj
      simp [powG, hcd.symm]
      rw [pow_succ] at this
      omega

theorem cnt_powU_le (s : Store k) (ht : s t = []) (hd : s d = []) (M : ℕ) :
    cnt M (powU e d c t) s ≤ 18 * (M + 1) * ((s e).length + 2 ^ (s e).length + 1) := by
  have e1 := powU_start hce hcd hct htd hde s hd
  have : cnt M (powU e d c t) s = (2 * M + 5) + (2 * M + 3) +
      cnt M (.loop c (addU d d t)) (run (.seq (.prim (.snoc d true)) (.prim (.copy c e))) s) := by
    rw [powU, cnt_seq, cnt_seq, cnt_prim, cnt_prim]; simp only [Prim.pad, run_seq]; ring
  rw [this, e1]
  have hl := cnt_loopG_le c _ (powG s d) (s e)
    (fun j v _ => step_powG hce hcd hct htd hde s ht j v) M (R := fun j => 9 * (M + 1) * (2 ^ j + 1))
    fun j _ => by
      have := cnt_addU_le htd htd (Function.update (powG s d j) c ((s e).drop (j + 1))) M
      simpa [powG, hcd.symm] using this
  have hsum : ∑ j ∈ Finset.range (s e).length, (2 * M + 4 + 9 * (M + 1) * (2 ^ j + 1)) =
      (s e).length * (11 * M + 13) + 9 * (M + 1) * ∑ j ∈ Finset.range (s e).length, 2 ^ j := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring
  have hgeom : ∀ n, ∑ j ∈ Finset.range n, 2 ^ j ≤ 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega
  have h3 := Nat.mul_le_mul_left (9 * (M + 1)) (hgeom (s e).length)
  rw [hsum] at hl
  generalize cnt M (.loop c (addU d d t)) (Function.update (powG s d 0) c (s e)) = X at hl ⊢
  generalize ∑ j ∈ Finset.range (s e).length, 2 ^ j = Y at hl h3
  generalize 2 ^ (s e).length = P at h3 ⊢
  generalize (s e).length = n at hl ⊢
  have h4 := Nat.zero_le (n * M)
  have h5 := Nat.zero_le (P * M)
  nlinarith

end

end PowU

/-! ### Sequencing with a known intermediate store -/

theorem maxLe_seq_of {M : ℕ} {p q : Prog k} {s t : Store k} (hrun : run p s = t)
    (hp : MaxLe M p s) (hq : MaxLe M q t) : MaxLe M (.seq p q) s := ⟨hp, hrun ▸ hq⟩

theorem cnt_seq_of (M : ℕ) {p q : Prog k} {s t : Store k} (hrun : run p s = t) :
    cnt M (.seq p q) s = cnt M p s + cnt M q t := by rw [cnt_seq, hrun]

/-! ### Repeated appends -/

section RepAppend

variable {a b d c t : Fin k}

/-- The stores of repeated appends of `m` ones. -/
def appG (s : Store k) (d : Fin k) (m j : ℕ) : Store k :=
  Function.update s d (s d ++ List.replicate (j * m) true)

theorem appG_zero (s : Store k) (d : Fin k) (m : ℕ) : appG s d m 0 = s := by simp [appG]

theorem appG_succ (s : Store k) (d : Fin k) (m j : ℕ) :
    Function.update (appG s d m j) d (appG s d m j d ++ List.replicate m true) =
      appG s d m (j + 1) := by
  simp [appG, Nat.succ_mul, ← List.replicate_add]

theorem run_repP_snoc (s : Store k) (n : ℕ) :
    run (repP (.prim (.snoc d true)) n) s =
      Function.update s d (s d ++ List.replicate (n + 1) true) := by
  have h : ∀ j, run (.prim (.snoc d true)) (appG s d 1 j) = appG s d 1 (j + 1) := fun j => by
    rw [← appG_succ]; rfl
  have := run_repP _ (appG s d 1) h n 0
  rw [appG_zero] at this
  rw [this]; simp [appG]

theorem maxLe_repP_snoc (s : Store k) (n : ℕ) {M : ℕ} (hs : maxLen s ≤ M)
    (hd : (s d).length + (n + 1) ≤ M) : MaxLe M (repP (.prim (.snoc d true)) n) s := by
  have h : ∀ j, run (.prim (.snoc d true)) (appG s d 1 j) = appG s d 1 (j + 1) := fun j => by
    rw [← appG_succ]; rfl
  have := maxLe_repP _ (appG s d 1) h n 0 fun j hj => by
    show maxLen _ ≤ M
    exact maxLen_update_le _ _ _ hs (by simp; omega)
  rwa [appG_zero] at this

theorem cnt_repP_snoc (s : Store k) (n M : ℕ) :
    cnt M (repP (.prim (.snoc d true)) n) s = (n + 1) * (2 * M + 5) := by
  have h : ∀ j, run (.prim (.snoc d true)) (appG s d 1 j) = appG s d 1 (j + 1) := fun j => by
    rw [← appG_succ]; rfl
  have := cnt_repP _ (appG s d 1) h M (c := 2 * M + 5) (fun j => by simp [cnt, Prim.pad]; ring) n 0
  rwa [appG_zero] at this

section
variable (hca : c ≠ a) (hcd : c ≠ d) (had : a ≠ d)
include hca hcd had

theorem step_appG_addU (s : Store k) (hc : s c = []) (j : ℕ) :
    run (addU a d c) (appG s d (s a).length j) = appG s d (s a).length (j + 1) := by
  rw [run_addU' hca hcd _ (by simp [appG, hcd, hc]), ← appG_succ]
  simp [appG, had]

theorem run_repP_addU (s : Store k) (hc : s c = []) (n : ℕ) :
    run (repP (addU a d c) n) s =
      Function.update s d (s d ++ List.replicate ((n + 1) * (s a).length) true) := by
  have := run_repP _ _ (step_appG_addU hca hcd had s hc) n 0
  rw [appG_zero] at this
  rw [this]; simp [appG]

theorem maxLe_repP_addU (s : Store k) (hc : s c = []) (n : ℕ) {M : ℕ} (hs : maxLen s ≤ M)
    (hd : (s d).length + (n + 1) * (s a).length ≤ M) : MaxLe M (repP (addU a d c) n) s := by
  have := maxLe_repP _ _ (step_appG_addU hca hcd had s hc) n 0 fun j hj => by
    have h1 := Nat.mul_le_mul_right (s a).length (show j + 1 ≤ n + 1 by omega)
    rw [Nat.succ_mul] at h1
    refine maxLe_addU hca hcd _ (maxLen_update_le _ _ _ hs (by simp; nlinarith)) ?_
    simp [appG, had]; omega
  rwa [appG_zero] at this

theorem cnt_repP_addU_le (s : Store k) (hc : s c = []) (n M : ℕ) :
    cnt M (repP (addU a d c) n) s ≤ (n + 1) * (9 * (M + 1) * ((s a).length + 1)) := by
  have := cnt_repP _ _ (step_appG_addU hca hcd had s hc) M
    (c := cnt M (addU a d c) s) (fun j => by
      rw [cnt_addU hca hcd, cnt_addU hca hcd]; simp [appG, had]) n 0
  rw [appG_zero] at this
  rw [this]
  exact Nat.mul_le_mul_left _ (cnt_addU_le hca hcd s M)

end

section
variable (hca : c ≠ a) (hcb : c ≠ b) (hcd : c ≠ d) (hct : c ≠ t) (htb : t ≠ b) (htd : t ≠ d)
  (hbd : b ≠ d) (had : a ≠ d)
include hca hcb hcd hct htb htd hbd had

theorem step_appG_mulU (s : Store k) (hc : s c = []) (ht : s t = []) (j : ℕ) :
    run (mulU a b d c t) (appG s d ((s a).length * (s b).length) j) =
      appG s d ((s a).length * (s b).length) (j + 1) := by
  rw [run_mulU' hca hcb hcd hct htb htd hbd _ (by simp [appG, htd, ht])
    (by simp [appG, hcd, hc]), ← appG_succ]
  simp [appG, had, hbd]

theorem run_repP_mulU (s : Store k) (hc : s c = []) (ht : s t = []) (n : ℕ) :
    run (repP (mulU a b d c t) n) s = Function.update s d
      (s d ++ List.replicate ((n + 1) * ((s a).length * (s b).length)) true) := by
  have := run_repP _ _ (step_appG_mulU hca hcb hcd hct htb htd hbd had s hc ht) n 0
  rw [appG_zero] at this
  rw [this]; simp [appG]

theorem maxLe_repP_mulU (s : Store k) (hc : s c = []) (ht : s t = []) (n : ℕ) {M : ℕ}
    (hs : maxLen s ≤ M) (hd : (s d).length + (n + 1) * ((s a).length * (s b).length) ≤ M) :
    MaxLe M (repP (mulU a b d c t) n) s := by
  have := maxLe_repP _ _ (step_appG_mulU hca hcb hcd hct htb htd hbd had s hc ht) n 0
    fun j hj => by
      have h1 := Nat.mul_le_mul_right ((s a).length * (s b).length) (show j + 1 ≤ n + 1 by omega)
      rw [Nat.succ_mul] at h1
      refine maxLe_mulU hca hcb hcd hct htb htd hbd _ (by simp [appG, htd, ht])
        (maxLen_update_le _ _ _ hs (by simp; nlinarith)) ?_
      simp [appG, had, hbd]; omega
  rwa [appG_zero] at this

theorem cnt_repP_mulU_le (s : Store k) (hc : s c = []) (ht : s t = []) (n M : ℕ) :
    cnt M (repP (mulU a b d c t) n) s ≤
      (n + 1) * (9 * (M + 1) * ((s a).length * (s b).length + (s a).length + 1)) := by
  have := cnt_repP_le _ _ (step_appG_mulU hca hcb hcd hct htb htd hbd had s hc ht) M
    (c := 9 * (M + 1) * ((s a).length * (s b).length + (s a).length + 1)) (fun j => by
      have := cnt_mulU_le hca hcb hcd hct htb htd hbd (appG s d ((s a).length * (s b).length) j)
        (by simp [appG, htd, ht]) M
      simpa [appG, had, hbd] using this) n 0
  rwa [appG_zero] at this

end

end RepAppend

end SigabaNeo.ComponentMachines.ExpLUTParse

import PE.Impl.ExpLUT.Asymptotic.EncTailClock

/-! Clock of the nested digit loops, retaining both initialized template lengths. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog
open SigabaNeo.Lattices.Algo.NegaG AdvancedEncryption.ExpLUT.Prog.EncW

def counted (M count body : ℕ) : ℕ :=
  2*M+3 + (count*(2*M+3+body+1)+2)

/-- A read-only tape keeps its separate bound during every iteration. -/
private theorem counted_preserved {k} (p : Tape.Prog k) (c t j : Fin k)
    (hp : p.NoGrow) (hj : p.Preserves j) (hc : j ≠ c) (M s b v : ℕ)
    (body : ∀ l : Fin k → ℕ, (∀ i, l i ≤ M) → l j ≤ s → timeBoundT p l ≤ b)
    (l : Fin k → ℕ) (hl : ∀ i, l i ≤ M) (hs : l j ≤ s) (ht : l t ≤ v) :
    timeBoundT (forN c t p) l ≤ counted M v b := by
  let a := lenBoundT (cp c t) l
  let inv : Fin k → ℕ := Function.update (fun _ => M) j (min M s)
  have cap : ∀ i, inv i ≤ M := fun i => by by_cases h : i = j <;> simp [inv,h]
  have small : inv j ≤ s := by simp [inv]
  have pre : ∀ i, a i ≤ M := Sym.lenBoundT_le_const _ (by rfl) hl
  have ac : a c = l t := by simp [a,lenBoundT,Prim.lenT]
  have start : a ≤ inv := by
    intro i
    by_cases h : i = j
    · subst i; simpa [inv,a,lenBoundT,Prim.lenT,Function.update_of_ne hc] using le_min (hl j) hs
    · simpa [loopStepT,inv,Function.update_of_ne h] using pre i
  have step : loopStepT c p inv ≤ inv := by
    intro i
    by_cases h : i = j
    · subst i
      rw [loopStepT,lenBoundT_of_preserves j p hj]
      exact tailB_le c inv j
    · simpa [loopStepT,inv,Function.update_of_ne h] using
        Sym.lenBoundT_le_const p hp (fun i => (tailB_le c inv i).trans (cap i)) i
  have round := roundTimeT_le p c inv
  have clock := body inv cap small
  have peak := Sym.supB_le_const cap
  have rc : roundTimeT (timeBoundT p) c inv ≤ 2*M+3+b := by omega
  have loopCost := timeBoundT_loop_le_of_inv c p start step
  rw [ac] at loopCost
  have cpCost : timeBoundT (cp c t) l ≤ 2*M+3 := by
    have := Sym.supB_le_const hl
    simp only [timeBoundT,Prim.pad]; omega
  exact Nat.add_le_add cpCost (loopCost.trans
    (Nat.add_le_add_right (Nat.mul_le_mul ht (Nat.add_le_add_right rc 1)) 2))

def entryTime (M K : ℕ) :=
  (2*(M+1)+3) + (mvP.tbC*(M+1)^mvP.tbD + ((2*(M+1)+3) +
    (counted M K (deBody.tbC*(M+1)^deBody.tbD) + ((2*(M+1)+3)+(2*(M+1)+3)))))

private theorem entry_clock {k} (u : Fin 74 → Fin k) (hu : Function.Injective u) (M K : ℕ)
    (l : Fin k → ℕ) (hl : ∀ i, l i ≤ M) (hk : l (u 5) ≤ K) :
    timeBoundT (map u deEntry) l ≤ entryTime M K := by
  let pre := cp (u 15) (u 7) ⨾ map (u ∘ dMv) mvP ⨾ cp (u 19) (u 1)
  let mid := forN (u 18) (u 5) (map u deBody)
  let post := clr (u 15) ⨾ clr (u 19)
  have atom (p : Prim k) (h : p.grow = 0) : UBP (.prim p) M (2*(M+1)+3) M := by
    exact ubp_prim0 p h M
  have mv : UBP (map (u ∘ dMv) mvP) M (mvP.tbC*(M+1)^mvP.tbD) M := by
    intro z hz
    have clock := time_noGrow_le (map (u ∘ dMv) mvP) ((show mvP.NoGrow from rfl).map _) hz
    rw [tbC_map,tbD_map] at clock
    exact ⟨clock,Sym.lenBoundT_le_const _ ((show mvP.NoGrow from rfl).map _) hz⟩
  have a := (atom (.copy (u 15) (u 7)) rfl).seq (mv.seq (atom (.copy (u 19) (u 1)) rfl))
  have keep : pre.Preserves (u 5) := by
    change (map u (cp 15 7 ⨾ map dMv mvP ⨾ cp 19 1)).Preserves (u 5)
    exact (preserves_map hu _ _).mpr (preserves_of_preservesB (by decide +kernel))
  let z := lenBoundT pre l
  have zm : ∀ i, z i ≤ M := (a l hl).2
  have zk : z (u 5) ≤ K := by simpa only [z,lenBoundT_of_preserves _ _ keep] using hk
  have m := time_forN_noGrow (map u deBody) ((show deBody.NoGrow from rfl).map u) (u 18) (u 5) zm zk
  rw [tbC_map,tbD_map] at m
  have endSpace := Sym.lenBoundT_le_const mid ((show (forN 18 5 deBody).NoGrow from rfl).map u) zm
  have last := ((atom (.clear (u 15)) rfl).seq (atom (.clear (u 19)) rfl) _ endSpace).1
  have total := Nat.add_le_add (a l hl).1 (Nat.add_le_add m last)
  change timeBoundT ((cp (u 15) (u 7)) ⨾ map (u ∘ dMv) mvP ⨾ cp (u 19) (u 1) ⨾ mid ⨾ post) l ≤ _
  change timeBoundT pre l + (timeBoundT mid z + timeBoundT post (lenBoundT mid z)) ≤ _ at total
  simpa only [entryTime,counted,pre,z,timeBoundT_seq,lenBoundT_seq_enc,Nat.add_assoc] using total

/-- In the public layout the digit counter and entry counter have lengths K and 4K. -/
theorem digit_clock {k} (u : Fin 74 → Fin k) (hu : Function.Injective u) (M K : ℕ)
    (l : Fin k → ℕ) (hl : ∀ i, l i ≤ M) (hk : l (u 5) ≤ K) (he : l (u 14) ≤ 4*K) :
    timeBoundT (map u deP) l ≤ counted M (4*K) (entryTime M K) := by
  apply counted_preserved (map u deEntry) (u 17) (u 14) (u 5) ((show deEntry.NoGrow from rfl).map u)
    ((preserves_map hu _ _).mpr (preserves_of_preservesB (by decide +kernel))) (fun h => by have := hu h; contradiction)
    M K _ _ (entry_clock u hu M K) l hl hk he

/-- On degree-six tape space, each of the two digit counters contributes one degree. -/
theorem digit_clock_degree {m k : ℕ → ℕ} (hm : PolyCost m 6) (hk : PolyCost k 1) :
    PolyCost (fun n => counted (m n) (4*k n) (entryTime (m n) (k n))) 38 := by
  have cap := hm.add (PolyCost.const 1)
  have atom := ((PolyCost.const 2).mul cap).add (PolyCost.const 3)
  have overhead := ((PolyCost.const 2).mul hm).add (PolyCost.const 3)
  have step := (PolyCost.const deBody.tbC).mul (cap.pow 6)
  have move := (PolyCost.const mvP.tbC).mul (cap.pow 2)
  have inner := overhead.add ((hk.mul (((overhead.add step).add (.const 1)))).add (.const 2))
  have entry := atom.add (move.add (atom.add (inner.add (atom.add atom))))
  have total := overhead.add ((((PolyCost.const 4).mul hk).mul ((overhead.add entry).add (.const 1))).add (.const 2))
  have rounded := total.weaken (show _ ≤ 38 by decide)
  simpa only [counted,entryTime,show deBody.tbD = 6 from rfl,show mvP.tbD = 2 from rfl] using rounded

end AdvancedEncryption.ExpLUT.Asymptotic

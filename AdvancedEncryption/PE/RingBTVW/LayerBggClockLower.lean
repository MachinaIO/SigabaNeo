import PE.RingBTVW.LayerGateLower

namespace AdvancedEncryption.RingBTVW.LayerProgram.BggClockLower

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Tape.ValVM FirstRound

private abbrev bank := DecLayout.bggPort
private abbrev port (j : Fin 132) := bank (tS j)
private abbrev physical (c : Code) := map bank (compileA cipherTopCert c).toX.flat
private abbrev D := State 796

private structure Bound (p : Tape.Prog 796) where
  eval : D → ℕ × D
  sound {n} (hn : 1 ≤ n) (s : D) (l : Fin 796 → ℕ) (fits : ∀ i, value n (s i) ≤ l i) :
    value n (eval s).1 ≤ p.timeBoundT l ∧ ∀ i, value n ((eval s).2 i) ≤ p.lenBoundT l i

private theorem monotone_value {n} (hn : 1 ≤ n) : Monotone (value n) := by
  intro a b h
  cases a with
  | zero => exact Nat.zero_le _
  | succ a => cases b with
              | zero => omega
              | succ b => exact Nat.pow_le_pow_right hn (by omega)

private def raw (p : Tape.Prog 796) : Bound p := ⟨analyzeAt 0 p,fun hn => soundAt 0 hn p⟩

private def seqB {p q} (a : Bound p) (b : Bound q) : Bound (p.seq q) where
  eval s := let x := a.eval s; let y := b.eval x.2; (max x.1 y.1, y.2)
  sound hn s l fits := by
    obtain ⟨ta,sa⟩ := a.sound hn s l fits
    obtain ⟨tb,sb⟩ := b.sound hn _ _ sa
    refine ⟨?_,sb⟩
    rw [(monotone_value hn).map_max]; change _ ≤ _ + _; omega

private def ifB (i) {p q} (a : Bound p) (b : Bound q) : Bound (.ifBit i p q) where
  eval s := let x := a.eval s; let y := b.eval s; (max x.1 y.1, x.2)
  sound hn s l fits := by
    obtain ⟨ta,sa⟩ := a.sound hn s l fits
    have tb := (b.sound hn s l fits).1
    refine ⟨?_,fun j => (sa j).trans (Nat.le_max_left ..)⟩
    rw [(monotone_value hn).map_max]
    exact (max_le_max ta tb).trans (Nat.le_succ _)

private def loopB (i) {p} (b : Bound p) : Bound (.loop i p) where
  eval s := (product (s i) (b.eval (Function.update s i 0)).1,s)
  sound hn s l fits := by
    rename_i n
    have tail (j) : value n ((Function.update s i 0) j) ≤ tailB i l j := by
      by_cases h : j = i
      · subst j; simp [value,tailB]
      · simpa [tailB,Function.update_of_ne h] using fits j
    have bt := (b.sound hn _ _ tail).1
    refine ⟨?_,fun j => (fits j).trans (le_iterSupT _ (Nat.zero_le _) l j)⟩
    apply LE.le.trans _ (loop_entry_lower i p l)
    have prod (a b : ℕ) : value n (product a b) = value n a * value n b := by
      cases a <;> cases b <;> simp [product,value,pow_add]
    rw [prod]
    exact Nat.mul_le_mul (fits i) (bt.trans (Nat.le_add_left ..))

private def staticIndex (i : Fin 796) := i = port 3 ∨ i = port 4 ∨ i = port 6 ∨ i = port 7 ∨ i = port 8
private instance (i) : Decidable (staticIndex i) := by unfold staticIndex; infer_instance
private def marked (s : D) := 18 ≤ s 0 ∧ 5 ≤ s (port 4) ∧ 3 ≤ s (port 3) ∧
  1 ≤ s (port 6) ∧ 3 ≤ s (port 7) ∧ 3 ≤ s (port 8)
private instance (s) : Decidable (marked s) := by unfold marked; infer_instance

/-- Summarize the entire arithmetic machine once, preserving its immutable templates
and the separate physical tapes used by the surrounding register code. -/
private def arithmetic : Bound (map port (simStepP ginvTopP)) where
  eval s := (if marked s then 34 else 0, fun i =>
    if i.val < 284 ∨ 416 ≤ i.val ∨ staticIndex i then s i else 0)
  sound hn s l fits := by
    constructor
    · dsimp only
      split
      · rename_i ok
        obtain ⟨a,b,c,d,e,f⟩ := ok
        apply GateLower.step_floor
        all_goals first | exact ((monotone_value hn a).trans (fits _)) | exact ((monotone_value hn b).trans (fits _))
                        | exact ((monotone_value hn c).trans (fits _)) | exact ((monotone_value hn d).trans (fits _))
                        | exact ((monotone_value hn e).trans (fits _)) | exact ((monotone_value hn f).trans (fits _))
      · exact Nat.zero_le _
    · intro i
      dsimp only
      split
      · rename_i h
        apply (fits i).trans_eq
        symm
        apply lenBoundT_of_preserves
        have inj : Function.Injective port := fun a b eq => Fin.ext (by
          have h := congrArg Fin.val eq; change 256+(28+a.val) = 256+(28+b.val) at h; omega)
        rcases h with low | high | keep
        · apply preserves_map_of_not_mem; intro j eq; have v := congrArg Fin.val eq
          change 256+(28+j.val) = i.val at v; omega
        · apply preserves_map_of_not_mem; intro j eq; have v := congrArg Fin.val eq
          change 256+(28+j.val) = i.val at v; omega
        · rcases keep with rfl | rfl | rfl | rfl | rfl
          all_goals apply (preserves_map inj _ _).2; apply preserves_of_preservesB; decide +kernel
      · exact Nat.zero_le _

private def analyze : (c : Code) → Bound (physical c)
  | .gate d a b => seqB (raw (map (bank ∘ fIn 1 a) inP)) (seqB (raw (map (bank ∘ fIn 2 b) inP))
      (seqB arithmetic (raw (map (bank ∘ fOut d) outP))))
  | .seq p q => seqB (analyze p) (analyze q)
  | .ifb i p q => ifB (bank (tWd i)) (analyze p) (analyze q)
  | .rep i p => loopB (bank (tWd i)) (analyze p)
  | c => raw (physical c)

private abbrev program := rloopC nandC
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
private theorem score : 49 ≤ ((analyze program).eval GateLower.inputDegrees).1 := by decide +kernel

/-- The charged BGG interpreter on the actual loader output includes all
compiler gates and the nested coefficient and adder loops inside each NAND. -/
theorem loaded_floor (S n : ℕ) (hS : 0 < S) : n^48 ≤ FieldCost.loadedClock S hS n := by
  by_cases h : n = 0
  · simp [h]
  have hn : 1 ≤ n := by omega
  exact ((monotone_value hn score).trans ((analyze program).sound hn _ _ (GateLower.input_floor S n hS)).1)

end AdvancedEncryption.RingBTVW.LayerProgram.BggClockLower

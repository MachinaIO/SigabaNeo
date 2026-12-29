import PE.ExpLUT.Impl.Parse.DimsLoop

/-!
# A unary measure of the length of a binary parameter word

The degree exponent needs the bit length of the number of bits in the parameter.
Counting the word once suffices. After reading `i` bits, tape 15 holds a power of
two `p`, the smallest power strictly greater than `i`. Tape 11 counts down from
`p - (i+1)` and tape 14 holds the exponent. Only a public parameter controls this
loop. The bounds below include the work of doubling the power.
-/

namespace SigabaNeo.ComponentMachines.ExpLUTParse

open SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines SigabaNeo.Circuit

namespace DimsTM

/-- The stores of the block. -/
abbrev St := SigabaNeo.Tape.Store 16

/-- `1^n`. -/
abbrev r (n : ℕ) : List Bool := List.replicate n true

theorem update_ofList16 (l : List (List Bool)) (i : Fin 16) (v : List Bool) (h : l.length = 16) :
    Function.update (ofList l : St) i v = ofList (l.set i.val v) :=
  update_ofList l i v (by omega)

theorem maxLen_ofList16_le {l : List (List Bool)} {M : ℕ}
    (h : ∀ x ∈ l, x.length ≤ M) : maxLen (ofList l : St) ≤ M := maxLen_ofList_le h

/-- The stores at the phase boundaries. -/
def base (Sw kw Kpw oN oK oR oMK o2b oKp A U : List Bool) : St :=
  ofList [Sw, kw, Kpw, oN, oK, oR, oMK, o2b, oKp, [], [], [], A, U, [], []]

namespace LengthBits

/-- Number of bits needed for a nonnegative length. -/
def bits (i : ℕ) : ℕ := Nat.clog 2 (i + 1)

private theorem bits_mono {i j : ℕ} (h : i ≤ j) : bits i ≤ bits j :=
  Nat.clog_mono_right 2 (by omega)

private theorem bits_le (i : ℕ) : bits i ≤ i :=
  Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := i))

private theorem threshold (i : ℕ) : i + 1 ≤ 2 ^ bits i :=
  Nat.le_pow_clog (by decide) _

private theorem bump {i : ℕ} (h : 2 ^ bits i = i + 1) :
    bits (i + 1) = bits i + 1 := by
  have h0 : ¬ bits (i + 1) ≤ bits i := by
    intro h'
    have := (threshold (i + 1)).trans (Nat.pow_le_pow_right (by decide : 0 < 2) h')
    omega
  have h1 : bits (i + 1) ≤ bits i + 1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ, h]; omega
  omega

private theorem stay {i : ℕ} (h : i + 1 < 2 ^ bits i) :
    bits (i + 1) = bits i :=
  Nat.le_antisymm (Nat.clog_le_of_le_pow h) (bits_mono (by omega))

def step : Prog 16 := .ifBlank 11
  (seqs (.prim (.copy 11 15)) [.prim (.tail 11), .prim (.snoc 14 true), addU 15 15 10])
  (.prim (.tail 11))

/-- Returns `bits kw.length` ones on tape 14 and restores all scratch tapes. -/
def count : Prog 16 := seqs (.prim (.snoc 15 true)) [.prim (.copy 9 1),
  .loop 9 step, .prim (.clear 11), .prim (.clear 15)]

theorem wf : count.WF := by
  simp [count, step, seqs, addU, Prog.WF, Prog.Preserves, Prim.writes]

theorem coinFree : count.CoinFree := rfl

variable (Sw kw Kpw A : List Bool)

private def state (i : ℕ) : St :=
  ofList [Sw, kw, Kpw, [], [], [], [], [], [], [], [], r (2 ^ bits i - (i + 1)), A, [],
    r (bits i), r (2 ^ bits i)]

def result : St :=
  ofList [Sw, kw, Kpw, [], [], [], [], [], [], [], [], [], A, [], r (bits kw.length), []]

private theorem tail_r (n : ℕ) : (r n).tail = r (n - 1) := by
  cases n <;> simp [r, List.replicate_succ]

private theorem step_ok (i : ℕ) (v : List Bool) (_ : i < kw.length) :
    run step (Function.update (state Sw kw Kpw A i) 9 v) =
      Function.update (state Sw kw Kpw A (i + 1)) 9 v := by
  rcases (threshold i).eq_or_lt with hi | hi
  · have he := bump hi.symm
    have hzero : 2 ^ bits i - (i + 1) = 0 := by omega
    simp [step, seqs, run_ifBlank, run_prim, Prim.apply, state, update_ofList16,
      run_addU (k := 16) (a := 15) (d := 15) (c := 10) (by decide) (by decide),
      hzero, he, pow_succ, List.replicate_succ', mul_two]
    rw [show 2 ^ bits i + 2 ^ bits i - (i + 1 + 1) = 2 ^ bits i - 1 by omega]
  · have he := stay hi
    have hn : r (2 ^ bits i - (i + 1)) ≠ [] := by
      intro h
      have := congrArg List.length h
      simp at this
      omega
    have ht : (r (2 ^ bits i - (i + 1))).tail = r (2 ^ bits i - (i + 1 + 1)) := by
      rw [tail_r, Nat.sub_sub]
    simp [step, run_ifBlank, run_prim, Prim.apply, state, update_ofList16, he, hn, ht]

private theorem init :
    run (.prim (.copy 9 1)) (run (.prim (.snoc 15 true))
      (base Sw kw Kpw [] [] [] [] [] [] A [])) =
      Function.update (state Sw kw Kpw A 0) 9 kw := by
  simp [state, bits, base, run_prim, Prim.apply, update_ofList16]

theorem run_count :
    run count (base Sw kw Kpw [] [] [] [] [] [] A []) = result Sw kw Kpw A := by
  simp only [count, seqs, run_seq, init, run_loopG 9 step (state Sw kw Kpw A) kw
    (step_ok Sw kw Kpw A)]
  simp [run_prim, Prim.apply, result, state, update_ofList16]

private theorem step_bound (M i : ℕ) (hi : i < kw.length) (v : List Bool)
    (hs : Sw.length ≤ M) (hk : kw.length ≤ M) (hp : Kpw.length ≤ M) (ha : A.length ≤ M)
    (hv : v.length ≤ M) (hb : 2 ^ bits kw.length ≤ M) :
    MaxLe M step (Function.update (state Sw kw Kpw A i) 9 v) := by
  have hiM := bits_le i
  have hpow := (Nat.pow_le_pow_right (by decide : 0 < 2) (bits_mono hi.le)).trans hb
  have hrem : 2 ^ bits i - (i + 1) ≤ M := by omega
  rw [step, MaxLe]
  split_ifs with h
  · have hz := congrArg List.length h
    simp [state] at hz
    have hh := bump (i := i) (by have := threshold i; omega)
    have hpow' := (Nat.pow_le_pow_right (by decide : 0 < 2)
      (bits_mono (show i + 1 ≤ kw.length from hi))).trans hb
    rw [hh, pow_succ] at hpow'
    simp only [seqs]
    refine ⟨?_, ?_, ?_, maxLe_addU (by decide) (by decide) _ ?_ ?_⟩
    all_goals
      simp [state, update_ofList16, run_prim, Prim.apply, MaxLe]
      first | (apply maxLen_ofList16_le; simp; omega) | omega
  · show maxLen _ ≤ M
    simp [state, update_ofList16]
    apply maxLen_ofList16_le
    simp; omega

theorem maxLe_count {M : ℕ} (hs : Sw.length ≤ M) (hk : kw.length ≤ M) (hp : Kpw.length ≤ M)
    (ha : A.length ≤ M) (hb : 2 ^ bits kw.length ≤ M) :
    MaxLe M count (base Sw kw Kpw [] [] [] [] [] [] A []) := by
  have h1 : 0 < 2 ^ bits kw.length := by positivity
  have hbits := (bits_le kw.length).trans hk
  simp only [count, seqs]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show maxLen _ ≤ M
    apply maxLen_ofList16_le
    simp; omega
  · show maxLen _ ≤ M
    simp [base, run_prim, Prim.apply, update_ofList16]
    apply maxLen_ofList16_le
    simp; omega
  · rw [init]
    refine maxLe_loopG 9 step (state Sw kw Kpw A) kw (step_ok Sw kw Kpw A) ?_
    intro j hj
    have hpow := (Nat.pow_le_pow_right (by decide : 0 < 2) (bits_mono hj.le)).trans hb
    have hjb := (bits_mono hj.le).trans hbits
    refine ⟨?_, step_bound Sw kw Kpw A M j hj _ hs hk hp ha (by simp; omega) hb⟩
    simp [state, update_ofList16]
    apply maxLen_ofList16_le
    simp; omega
  all_goals
    show maxLen _ ≤ M
    rw [init, run_loopG 9 step (state Sw kw Kpw A) kw (step_ok Sw kw Kpw A)]
    simp [state, update_ofList16, run_prim, Prim.apply]
    apply maxLen_ofList16_le
    simp; omega

private theorem step_charge (M i : ℕ) (hi : i < kw.length) (v : List Bool) :
    cnt M step (Function.update (state Sw kw Kpw A i) 9 v) ≤
      24 * (M + 1) * (2 ^ bits kw.length + 1) := by
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (bits_mono hi.le)
  rw [step, cnt]
  split_ifs
  · simp only [seqs, cnt_seq, cnt_prim, Prim.pad]
    apply Nat.le_trans
    · exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
        (Nat.add_le_add_left (cnt_addU_le (by decide) (by decide) _ _) _) _) _) _
    simp [state, update_ofList16, run_prim, Prim.apply]
    have hmp := Nat.mul_le_mul_left (M + 1) hpow
    generalize 2 ^ bits i = p at hmp hpow ⊢
    generalize 2 ^ bits kw.length = q at hmp hpow ⊢
    nlinarith
  · simp only [cnt_prim, Prim.pad]
    exact le_trans (show _ ≤ 24 * (M + 1) by omega)
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem cnt_count (M : ℕ) :
    cnt M count (base Sw kw Kpw [] [] [] [] [] [] A []) ≤
      100 * (M + 1) * (kw.length + 1) * 2 ^ bits kw.length := by
  have h := cnt_loopG_le 9 step (state Sw kw Kpw A) kw (step_ok Sw kw Kpw A) M
    (R := fun _ => 24 * (M + 1) * (2 ^ bits kw.length + 1))
    (fun j hj => step_charge Sw kw Kpw A M j hj _)
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h
  simp only [count, seqs, cnt_seq, cnt_prim, Prim.pad, init]
  have hp : 1 ≤ 2 ^ bits kw.length := Nat.one_le_pow _ _ (by decide)
  have ha := Nat.mul_le_mul_left ((M + 1) * (kw.length + 1)) hp
  nlinarith

end LengthBits

end DimsTM
end SigabaNeo.ComponentMachines.ExpLUTParse

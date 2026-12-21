import ExpLUT.HelperExtract

/-! The instruction issuing source read 15 sits between the first and the
remaining additions of coefficient 14. The values of both are retained. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace Helper
open Switch (Tower unroll Gives)

private theorem peek {s : S} {d x y : Nat} (ne : y ≠ d) :
    (s.set d x).regs y = s.regs y := by simp [TState.set,ne]
private theorem nextReg (s : S) (d : Nat) : s.adv.regs d = s.regs d := rfl
private theorem atReg (s : S) (d x : Nat) : (s.set d x).regs d = some x := by simp [TState.set]


end Helper
open Helper

private theorem centerDelayed {x q : Nat} (hx : x < q) (hq : q < 2^31) :
    AluOp.apply (.sub 64) [x,AluOp.apply .selp [q,0,
      AluOp.apply (.setp .gt 64 true) [x,AluOp.apply (.shr 64 false) [q,1]]]] =
      ofInt 64 (centered x q) := by
  simp [AluOp.apply,Nat.shiftRight_eq_div_pow,Cmp.on,Cmp.test,toInt,ofInt,centered]
  split_ifs <;> omega

theorem helper_delayed {s : S} {e : E} {tail tr cut} {p : Lane} {k : Nat}
    (ok : p.Ready) (hk : k < 6*p.L) (st : p.Setup k s)
    (parts : p.Parts k 14 (roundReg p.L 14) false s)
    (cont : ∀ t : S, (∀ r < roundReg p.L 14, t.regs r = s.regs r) →
      (∀ j < p.L, t.regs (Helper.slot p.L j 14) = some (p.digit k j 14)) →
      t.regs (lastX p.L) = some (ofInt 64 (p.input k 15)) → Cert e cut t tail tr) :
    Cert e cut s (delayed p.L ++ tail) (p.sourceAt k 15 :: tr) := by
  obtain ⟨word,moduli⟩ := parts
  have val (j) := helper_word (j := j) ok hk (by decide : 14 < 16)
  have room := ok.mat _ hk
  have eq := centerDelayed (ok.canonical _ hk 15 (by decide)) (ok.modulus _ (helper_sizes ok hk).2.2.1).2
  unfold B at room
  obtain ⟨_,src,primeQ,half,_,_⟩ := st
  unfold Lane.sourceAt
  rcases ok.shape with h|h
  · rw [h] at word moduli val src primeQ half cont ⊢
    have m0 := moduli 0 (by decide)
    have m1 := moduli 1 (by decide)
    have m2 := moduli 2 (by decide)
    have m3 := moduli 3 (by decide)
    clear moduli
    simp [roundReg,modReg,countReg] at word src primeQ half m0 m1 m2 m3
    simp [delayed,Helper.plus,Helper.center,countReg,roundReg,result,position,modReg,lastX,Helper.order]
    lowerALU
    apply Cert.load
    · simp (disch := omega) only [TState.val,nextReg,peek,src]
      simp [ofInt]; omega
    iterate 3 lowerALU
    rw [eq]
    iterate 3 lowerALU
    refine cont _ ?_ ?_ ?_
    · intro r hr
      simp [roundReg] at hr
      simp (disch := omega) only [nextReg,peek]
    · intro j hj
      have js : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases js with rfl|rfl|rfl|rfl
      all_goals (simp [Helper.slot,roundReg,result,position]; simp (disch := omega) only [nextReg,peek,atReg])
      · exact congrArg some (val 0 (by decide))
      · exact congrArg some (val 1 (by decide))
      · exact congrArg some (val 2 (by decide))
      · exact congrArg some (val 3 (by decide))
    · simp [lastX]
      simp (disch := omega) only [nextReg,peek,atReg]
      rfl
  · rw [h] at word moduli val src primeQ half cont ⊢
    have m0 := moduli 0 (by decide)
    have m1 := moduli 1 (by decide)
    have m2 := moduli 2 (by decide)
    have m3 := moduli 3 (by decide)
    have m4 := moduli 4 (by decide)
    have m5 := moduli 5 (by decide)
    have m6 := moduli 6 (by decide)
    clear moduli
    simp [roundReg,modReg,countReg] at word src primeQ half m0 m1 m2 m3 m4 m5 m6
    simp [delayed,Helper.plus,Helper.center,countReg,roundReg,result,position,modReg,lastX,Helper.order]
    lowerALU
    apply Cert.load
    · simp (disch := omega) only [TState.val,nextReg,peek,src]
      simp [ofInt]; omega
    iterate 3 lowerALU
    rw [eq]
    iterate 6 lowerALU
    refine cont _ ?_ ?_ ?_
    · intro r hr
      simp [roundReg] at hr
      simp (disch := omega) only [nextReg,peek]
    · intro j hj
      have js : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
      rcases js with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals (simp [Helper.slot,roundReg,result,position]; simp (disch := omega) only [nextReg,peek,atReg])
      · exact congrArg some (val 0 (by decide))
      · exact congrArg some (val 1 (by decide))
      · exact congrArg some (val 2 (by decide))
      · exact congrArg some (val 3 (by decide))
      · exact congrArg some (val 4 (by decide))
      · exact congrArg some (val 5 (by decide))
      · exact congrArg some (val 6 (by decide))
    · simp [lastX]
      simp (disch := omega) only [nextReg,peek,atReg]
      rfl

#print axioms helper_delayed
end ExpLUT

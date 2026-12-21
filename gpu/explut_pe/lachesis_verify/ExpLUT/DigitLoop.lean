import ExpLUT.DigitCopy
import ExpLUT.DigitCoeff

/-! Tower induction and final store addresses for peDigits. The output
matrix is indexed by the same quotient and remainder as the input digit. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
namespace Digit
open Switch (Tower unroll Gives)

private theorem peek {s : S} {d x y : Nat} (ne : y ≠ d) :
    (s.set d x).regs y = s.regs y := by simp [TState.set,ne]
private theorem nextReg (s : S) (d : Nat) : s.adv.regs d = s.regs d := rfl
private theorem atReg (s : S) (d x : Nat) : (s.set d x).regs d = some x := by simp [TState.set]


private theorem towerStep {p : Lane} {s : S} {e : E} {j mark tr}
    (ok : p.Ready) (tgt : Targets p.L mark e.code) (hj : j < p.L)
    (atJ : p.AtTower j s)
    (again : ∀ t, j+1 < p.L → p.AtTower (j+1) t → Cert e (fun _ => False) t (loop p.L ++ finish p.L) tr)
    (done : ∀ t, j+1 = p.L → p.Thread t → Cert e (fun _ => False) t (finish p.L) tr) :
    Cert e (fun _ => False) s (loop p.L ++ finish p.L) (p.roundAt j ++ tr) := by
  obtain ⟨thread,idx,bases⟩ := atJ
  have big : 339 ≤ first p.L := by
    unfold first copyReg words Switch.words
    rcases ok.shape with h|h <;> rw [h] <;> decide
  rw [loop,List.append_assoc,Lane.roundAt]
  apply digit_ntt ok.shape (digit_good ok hj) bases
  intro t _ keep _
  have low : p.Thread t := by
    unfold Lane.Thread
    simp (disch := omega) only [keep]
    exact thread
  have seven := (keep 7 (by omega)).trans (bases 7 (.inl rfl))
  have nine := (keep 9 (by omega)).trans (bases 9 (.inr (.inl rfl)))
  have sixteen := (keep 16 (by omega)).trans (bases 16 (.inr (.inr (.inl rfl))))
  have primes := (keep (first p.L-1) (by omega)).trans (bases _ (.inr (.inr (.inr rfl))))
  have count := (keep (first p.L-3) (by omega)).trans idx
  clear keep bases
  have limit := ok.ring
  unfold B at limit
  simp only [advance,List.cons_append,List.nil_append]
  iterate 5 lowerALU
  rw [show AluOp.apply (.add 32) [j,1] = j+1 by
    change (j+1)%2^32 = _
    rcases ok.shape with h|h <;> omega]
  lowerALU
  by_cases more : j+1 < p.L
  · apply Cert.take
    · simp only [nextReg,atReg]
      simp [AluOp.apply,Cmp.on,Cmp.test]
      rcases ok.shape with h|h <;> omega
    rw [tgt.loop]
    apply again _ more
    refine ⟨?_,?_,?_⟩
    · unfold Lane.Thread
      simp (disch := omega) only [nextReg,peek]
      exact low
    · simp (disch := omega) only [nextReg,peek,atReg]
    · intro r hr
      rcases hr with rfl|rfl|rfl|rfl
      all_goals
        simp (disch := omega) only [nextReg,peek,atReg]
        simp [Lane.ptr,AluOp.apply,depot,Switch.depot,bytes,Switch.bytes,
          show first p.L-1 ≠ 7 by omega,show first p.L-1 ≠ 9 by omega,show first p.L-1 ≠ 16 by omega]
        rcases ok.shape with h|h <;> omega
  · apply Cert.skip
    · simp only [nextReg,atReg]
      simp [AluOp.apply,Cmp.on,Cmp.test]
      rcases ok.shape with h|h <;> omega
    apply done _ (by omega)
    unfold Lane.Thread
    simp (disch := omega) only [nextReg,peek]
    exact low

private theorem towers {p : Lane} {s : S} {e : E} {j mark n}
    (ok : p.Ready) (tgt : Targets p.L mark e.code) (len : j+n+1 = p.L)
    (atJ : p.AtTower j s)
    (cont : ∀ t, p.Thread t → Cert e (fun _ => False) t (finish p.L) p.final) :
    Cert e (fun _ => False) s (loop p.L ++ finish p.L) (unroll p.roundAt j (n+1) ++ p.final) := by
  induction n generalizing j s with
  | zero =>
    rw [unroll,unroll,List.append_nil]
    exact towerStep ok tgt (by omega) atJ (fun _ h => by omega) (fun _ _ h => cont _ h)
  | succ n ih =>
    rw [unroll,List.append_assoc]
    exact towerStep ok tgt (by omega) atJ (fun _ _ h => ih (by omega) h) (fun _ h => by omega)

private theorem again {p : Lane} {s : S} {e : E} {tail tr} {d : Nat}
    (ok : p.Ready) (thread : p.Thread s) (big : 3 < d)
    (cont : ∀ t : S, (∀ i : Nat, i < d → t.regs i = s.regs i) →
      t.regs (d+3) = some p.i → t.regs (d+7) = some p.d →
      Cert e (fun _ => False) t tail tr) :
    Cert e (fun _ => False) s (indexAgain p.L d ++ tail) tr := by
  obtain ⟨h0,h1,h2,_⟩ := thread
  have bound : p.i < 882 := Nat.lt_of_lt_of_le ok.active (digit_sizes ok).1
  have dv := (digit_div bound ok.shape).1
  change divideValue _ _ _ = p.d at dv
  simp only [divideValue] at dv
  simp only [indexAgain,divide,List.cons_append,List.nil_append]
  iterate 4 lowerALU
  simp only [show ∀ x, AluOp.apply .mov [x] = x from fun _ => rfl]
  rw [show AluOp.apply (.madLo 32) [p.i/32,32,p.i%32] = p.i by
    change (p.i/32*32+p.i%32)%2^32 = _
    omega]
  iterate 4 lowerALU
  rw [dv]
  apply cont
  · intro i hi; simp (disch := omega) only [nextReg,peek]
  · simp (disch := omega) only [nextReg,peek,atReg]
  · simp only [nextReg,atReg]

private theorem smallOut {p : Lane} (ok : p.Ready) (i : Nat) : p.output i < B := by
  unfold Lane.output
  split
  next hi =>
    have good := digit_good ok (by omega : i/16 < p.L)
    exact ((switch_bounds good).2.1 false 4 (i%16)).trans (by have := good.2.1; omega)
  next => decide

private theorem stores {p : Lane} {s : S} {e : E} {i n : Nat}
    (ok : p.Ready) (len : i+n = words p.L)
    (base : s.regs (outputBase p.L) = some (p.dst+p.offset))
    (loaded : ∀ j < words p.L, s.regs (outputReg p.L+j) = some (p.output j)) :
    Cert e (fun _ => False) s (unroll (store p.L) i n ++ [(none,.exit),(none,.exit)])
      (unroll p.storeAt i n) := by
  induction n generalizing i s with
  | zero => exact Cert.stop rfl
  | succ n ih =>
    rw [unroll,unroll]
    simp only [store,Lane.storeAt,List.cons_append,List.nil_append]
    rw [show Access.write (p.dst+p.offset+8*i) (p.output i) =
      .write (p.dst+p.offset+8*i) (p.output i % B) by rw [Nat.mod_eq_of_lt (smallOut ok i)]]
    apply Cert.store (p.output i)
    · have dst := ok.dst
      unfold words Switch.words at len
      unfold bytes Switch.bytes B at dst
      simp [TState.val,base,ofInt]
      omega
    · exact loaded i (by omega)
    · exact ih (by omega) base loaded

private theorem addressEq {p : Lane} (ok : p.Ready) :
    AluOp.apply (.add 64) [AluOp.apply (.add 64)
      [p.dst,AluOp.apply (.mulWide 32 true) [p.d,6*p.L*bytes p.L]],
      AluOp.apply (.mulWide 32 true) [p.k,bytes p.L]] = p.dst+p.offset := by
  have h := ok.dst
  obtain ⟨_,hk,_,_,_,hd,_⟩ := digit_sizes ok
  have split : p.d*(6*p.L) + p.k = p.i := by
    unfold Lane.d Lane.k
    rw [Nat.mul_comm, Nat.div_add_mod]
  have a : AluOp.apply (.mulWide 32 true) [p.d,6*p.L*bytes p.L] = p.d*(6*p.L)*bytes p.L := by
    rcases ok.shape with hl|hl <;> rw [hl] at hd ⊢
    · change ofInt 64 (toInt 32 p.d * 24576) = p.d*24*1024
      have cast : toInt 32 p.d = (p.d : Int) := by unfold toInt; split <;> omega
      rw [cast]
      unfold ofInt
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    · change ofInt 64 (toInt 32 p.d * 75264) = p.d*42*1792
      have cast : toInt 32 p.d = (p.d : Int) := by unfold toInt; split <;> omega
      rw [cast]
      unfold ofInt
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      omega
  have b : AluOp.apply (.mulWide 32 true) [p.k,bytes p.L] = p.k*bytes p.L := by
    rcases ok.shape with hl|hl <;> rw [hl] at hk ⊢
    · change ofInt 64 (toInt 32 p.k * 1024) = p.k*1024
      have cast : toInt 32 p.k = (p.k : Int) := by unfold toInt; split <;> omega
      rw [cast]
      unfold ofInt
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    · change ofInt 64 (toInt 32 p.k * 1792) = p.k*1792
      have cast : toInt 32 p.k = (p.k : Int) := by unfold toInt; split <;> omega
      rw [cast]
      unfold ofInt
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      omega
  rw [a,b]
  have eq : p.d*(6*p.L)*bytes p.L + p.k*bytes p.L = p.offset := by
    rw [← Nat.add_mul,split,Lane.offset]
  have pos : 0 < bytes p.L := by unfold bytes Switch.bytes; rcases ok.shape with hl|hl <;> omega
  change ((p.dst + p.d*(6*p.L)*bytes p.L)%B + p.k*bytes p.L)%B = _
  rw [Nat.mod_eq_of_lt (show p.dst + p.d*(6*p.L)*bytes p.L < B by omega),
    Nat.add_assoc,eq,Nat.mod_eq_of_lt (by omega)]

private theorem finishCert {p : Lane} {s : S} {e : E}
    (ok : p.Ready) (thread : p.Thread s) :
    Cert e (fun _ => False) s (finish p.L) p.final := by
  have size := (digit_sizes ok).1
  have hi := ok.active
  have n : 0 < words p.L ∧ words p.L ≤ 224 := by
    unfold words Switch.words
    rcases ok.shape with h|h <;> omega
  simp only [finish,Lane.final,List.append_assoc,List.cons_append,List.nil_append]
  refine again ok thread (by omega) ?_
  intro t keep idx d
  have saved : p.Thread t := by
    unfold Lane.Thread
    simp (disch := omega) only [keep]
    exact thread
  clear keep
  iterate 2 lowerALU
  rw [show AluOp.apply (.sub 32) [p.i,AluOp.apply (.mulLo 32) [p.d,6*p.L]] = p.k by
    simp [AluOp.apply,ofInt,Lane.d,Lane.k]
    rcases ok.shape with h|h <;> rw [h] <;> omega]
  apply Cert.load rfl
  lowerALU
  refine again ok ?_ (by omega) ?_
  · unfold Lane.Thread
    simp (disch := omega) only [nextReg,peek]
    exact saved
  intro u keep _ row
  have k : u.regs (first p.L+674+9) = some p.k := by
    rw [keep _ (by omega)]
    simp (disch := omega) only [nextReg,peek,atReg]
  have dst : u.regs (first p.L+674+11) = some p.dst := by
    rw [keep _ (by omega)]
    simp only [nextReg,atReg]; rfl
  have depotReg : u.regs 3 = some depot := by
    rw [keep 3 (by omega)]
    simp (disch := omega) only [nextReg,peek]
    exact saved.2.2.2
  clear keep
  lowerALU
  refine digit_loads p.output ?_ ?_ (by omega) ?_
  · simp only [nextReg,atReg]; rfl
  · unfold outputReg; omega
  intro v save all
  have dk : v.regs (first p.L+674+9) = some p.k := by
    rw [save _ (by unfold outputReg; omega)]
    simp (disch := omega) only [nextReg,peek,k]
  have dd : v.regs (first p.L+674+11) = some p.dst := by
    rw [save _ (by unfold outputReg; omega)]
    simp (disch := omega) only [nextReg,peek,dst]
  have dr : v.regs (first p.L+674+19) = some p.d := by
    rw [save _ (by unfold outputReg; omega)]
    simp (disch := omega) only [nextReg,peek]
    exact row
  clear save
  have big : first p.L+674+19 < outputReg p.L+words p.L := by unfold outputReg; omega
  iterate 4 lowerALU
  apply stores ok (by omega)
  · unfold outputBase
    simp only [nextReg,atReg]
    exact congrArg some (addressEq ok)
  · intro j hj
    simp (disch := omega) only [nextReg,peek]
    exact all j (by omega) (by omega)

end Digit
open Digit

theorem digit_active {p : Lane} {e : E} {mark} (ok : p.Ready) (hc : e.code = program p.L mark)
    (h0 : e.initial 0 = some 32) (h1 : e.initial 1 = some (p.i/32)) (h2 : e.initial 2 = some (p.i%32)) :
    Cert e (fun _ => False) e.start (program p.L mark) p.trace := by
  have tgt : Targets p.L mark e.code := by rw [hc]; exact digit_targets ok.shape _
  simp only [Lane.trace,List.append_assoc,List.cons_append,List.nil_append]
  apply digit_entry ok hc h0 h1 h2
  intro s st
  refine digit_coefficients (k := 15) ok tgt rfl st ?_
  intro t fixed
  refine digit_copy ok tgt fixed ?_
  intro u start
  have h : 0 + (p.L-1) + 1 = p.L := by rcases ok.shape with h|h <;> omega
  have go := Digit.towers ok tgt h start (fun _ r => finishCert (e := e) ok r)
  rw [show p.L - 1 + 1 = p.L by omega] at go
  exact go

#print axioms digit_active
end ExpLUT

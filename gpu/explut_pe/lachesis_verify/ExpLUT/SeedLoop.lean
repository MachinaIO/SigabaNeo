import ExpLUT.SeedCode

/-! The zero loop at PC 39 and all 64 register loads from the private polynomial. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace Projection
open MulStage (MulUpdate)
open Mac (Row)
open Switch (Tower unroll Gives words bytes depot)

private theorem peek {s : S} {d x y : Nat} (ne : y ≠ d) :
    (s.set d x).regs y = s.regs y := by simp [TState.set,ne]
private theorem nextReg (s : S) (d : Nat) : s.adv.regs d = s.regs d := rfl
private theorem atReg (s : S) (d x : Nat) : (s.set d x).regs d = some x := by simp [TState.set]


variable {p : Column} {s t : S} {e : E} {cut tr tail} {i n : Nat}

private theorem preserve (st : p.Split s) (keep : ∀ z : Nat, z < 39 → t.regs z=s.regs z) :
    p.Split t := by
  cases st
  constructor <;> rw [keep _ (by decide)] <;> assumption

private theorem loads (len : i+n=64) (base : s.regs 11 = some (depot+1024))
    (cont : ∀ t : S, (∀ z : Nat, z < 42+i → t.regs z = s.regs z) →
      (∀ z, i ≤ z → z < 64 → t.regs (42+z) = some 0) → Cert e cut t tail tr) :
    Cert e cut s (unroll getZero i n ++ tail) (unroll getWord i n ++ tr) := by
  induction n generalizing s i with
  | zero => exact cont _ (fun _ _ => rfl) (by intro z lo hi; omega)
  | succ n ih =>
    rw [unroll,unroll]
    simp only [getZero,getWord,List.cons_append,List.nil_append]
    apply Cert.load
    · simp [TState.val,base,depot,ofInt]; omega
    refine ih (i := i+1) (by omega) ?_ ?_
    · simp (disch := omega) only [nextReg,peek,base]
    intro t keep all
    apply cont
    · intro z hz; rw [keep _ (by omega)]; simp (disch := omega) only [nextReg,peek]
    · intro z hz hz'
      by_cases same : z=i
      · subst z; rw [keep _ (by omega)]; simp only [nextReg,atReg]
      exact all z (by omega) hz'

private theorem one (dest : e.code.drop 39 = initialise ++ tail) (hi : i<128)
    (st : p.Split s) (ptr : s.regs 39 = some (depot+1024+8*i)) (cnt : s.regs 40 = some i)
    (again : ∀ t : S, i+1<128 → p.Split t → t.regs 39 = some (depot+1024+8*(i+1)) →
      t.regs 40 = some (i+1) → Cert e cut t (initialise ++ tail) tr)
    (done : ∀ t : S, i+1=128 → p.Split t → Cert e cut t tail tr) :
    Cert e cut s (initialise ++ tail) (clearWord i ++ tr) := by
  simp only [initialise,clearWord,List.cons_append,List.nil_append]
  apply Cert.localPair 0 0
  · simp [TState.val,ptr,depot,ofInt]; omega
  · exact st.zero
  · exact st.zero
  lowerALU
  lowerALU
  rw [show AluOp.apply (.add 32) [i,1] = i+1 by change (i+1)%2^32 = _; omega]
  lowerALU
  by_cases more : i+1<128
  · apply Cert.take
    · simp only [nextReg,atReg]; simp [AluOp.apply,Cmp.on,Cmp.test]; omega
    rw [dest]
    refine again _ more (preserve st ?_) ?_ ?_
    · intro z hz; simp (disch := omega) only [nextReg,peek]
    · simp (disch := omega) only [nextReg,peek,atReg]; simp [depot,AluOp.apply]; omega
    · simp (disch := omega) only [nextReg,peek,atReg]
  · apply Cert.skip
    · simp only [nextReg,atReg]; simp [AluOp.apply,Cmp.on,Cmp.test]; omega
    refine done _ (by omega) (preserve st ?_)
    intro z hz; simp (disch := omega) only [nextReg,peek]

private theorem many (dest : e.code.drop 39 = initialise ++ tail) (len : i+n+1=128)
    (st : p.Split s) (ptr : s.regs 39 = some (depot+1024+8*i)) (cnt : s.regs 40 = some i)
    (cont : ∀ t : S, p.Split t → Cert e cut t tail tr) :
    Cert e cut s (initialise ++ tail) (unroll clearWord i (n+1) ++ tr) := by
  induction n generalizing i s with
  | zero =>
    rw [unroll,unroll,List.append_nil]
    exact one dest (by omega) st ptr cnt (fun _ a => by omega) (fun _ _ => cont _)
  | succ n ih =>
    rw [unroll,List.append_assoc]
    exact one dest (by omega) st ptr cnt (fun _ _ h a b => ih (by omega) h a b) (fun _ a => by omega)

end Projection
open Projection

theorem seed_zero {p : Column} {s : S} {e : E} {cut tr} (dest : e.code.drop 39=start4)
    (st : p.Entry s)
    (cont : ∀ t : S, p.Split t → (∀ z : Nat, z < 64 → t.regs (42+z) = some 0) →
      Cert e cut t (addressing ++ reduction) ([Projection.load p.ring (p.q 0)] ++ tr)) :
    Cert e cut s (e.code.drop 39) (p.seed ++ tr) := by
  rw [dest,start4,Column.seed,List.append_assoc,List.append_assoc]
  refine Projection.many (i := 0) (n := 127) dest rfl st.1 st.2.1 st.2.2 ?_
  intro t split
  apply Projection.loads (i := 0) (n := 64) rfl split.src
  intro u keep zero
  exact cont _ (Projection.preserve split (fun z hz => keep z (by omega))) (fun z => zero z (by omega))

#print axioms seed_zero
end ExpLUT

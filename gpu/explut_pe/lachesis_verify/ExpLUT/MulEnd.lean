import ExpLUT.MulColumn

/-! Final private loads and global stores. Recover the contiguous scratch.partial[row][col][digit] slice from the three coordinates. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace MulTail
open ProductNTT
open Switch (Tower unroll Gives)

private theorem peek {s : S} {d x y : Nat} (ne : y ≠ d) :
    (s.set d x).regs y = s.regs y := by simp [TState.set,ne]
private theorem nextReg (s : S) (d : Nat) : s.adv.regs d = s.regs d := rfl
private theorem atReg (s : S) (d x : Nat) : (s.set d x).regs d = some x := by simp [TState.set]


open Switch (depot words bytes)
variable {s : S} {p : Lane} {e : E} {i n : Nat} {cut tr tail}

def digitOp (L : Nat) := if L=4 then AluOp.shl 64 else .mulLo 64
def power (L : Nat) := if L=4 then 10 else bytes L

private theorem wide {x y : Nat} (hx : x < 2^31) (hy : y < 2^31) :
    AluOp.apply (.mulWide 32 true) [x,y] = x*y := by
  change ofInt 64 (toInt 32 x * toInt 32 y) = _
  rw [show toInt 32 x = ↑x by unfold toInt; split <;> omega,
    show toInt 32 y = ↑y by unfold toInt; split <;> omega,← Nat.cast_mul]
  have size := Nat.mul_le_mul hx.le hy.le
  have limit : x*y < 2^64 := lt_of_le_of_lt size (by decide)
  unfold ofInt
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast limit),Int.toNat_natCast]

private theorem compute (ok : p.Ready) :
    add (add (add p.scratch (lo p.row (span p.L)))
      (AluOp.apply (.mulWide 32 true) [p.col,3*p.L*bytes p.L]))
      (AluOp.apply (digitOp p.L) [p.digit,power p.L]) = p.scratch+p.offset := by
  have room := ok.room
  have lt : p.col < 2^31 := by
    have sz : 0 < 6*p.L ∧ 6*p.L < 2^31 := by rcases ok.shape with h|h <;> rw [h] <;> decide
    exact (Nat.mod_lt _ sz.1).trans sz.2
  have prod := wide lt (show 3*p.L*bytes p.L < 2^31 by rcases ok.shape with h|h <;> rw [h] <;> decide)
  have digit : AluOp.apply (digitOp p.L) [p.digit,power p.L] = p.digit*bytes p.L % B := by
    rcases ok.shape with h|h
    · rw [h]
      simp [AluOp.apply,digitOp,power,bytes,Nat.shiftLeft_eq,B]
    · rw [h]; rfl
  have flat : p.scratch + p.row*span p.L + p.col*(3*p.L*bytes p.L) + p.digit*bytes p.L =
      p.scratch + p.offset := by
    have eq : (3*p.L)*((6*p.L)*p.row+p.col)+p.digit = p.i := by
      unfold Lane.row Lane.col Lane.digit
      rw [Nat.div_add_mod,Nat.div_add_mod]
    unfold Lane.offset span
    conv => rhs; rw [← eq]
    ring
  rw [prod,digit]
  change (((p.scratch + p.row*span p.L%B)%B + p.col*(3*p.L*bytes p.L))%B + p.digit*bytes p.L%B)%B = _
  simp only [Nat.add_mod_mod,Nat.mod_add_mod,flat]
  have bs : 0 < bytes p.L := by rcases ok.shape with h|h <;> rw [h] <;> decide
  unfold Lane.dst at room
  exact Nat.mod_eq_of_lt (by omega)

def Loaded (p : Lane) (s : S) := ∀ z < words p.L, s.regs (loadR p.L+z) = some (p.output z)

private theorem loads (ok : p.Ready) (len : i+n = words p.L)
    (base : s.regs (localBase p.L) = some depot)
    (cont : ∀ t : S, (∀ r : Nat, r < loadR p.L+i → t.regs r = s.regs r) →
      (∀ z, i ≤ z → z < words p.L → t.regs (loadR p.L+z) = some (p.output z)) →
        Cert e cut t tail tr) :
    Cert e cut s (unroll (grab p.L) i n ++ tail) (unroll p.grabAt i n ++ tr) := by
  induction n generalizing s i with
  | zero => exact cont s (fun _ _ => rfl) (by intro z lo hi; omega)
  | succ n ih =>
    have less : localBase p.L < loadR p.L := by unfold localBase loadR; split <;> decide
    rw [unroll,unroll]
    simp only [grab,Lane.grabAt,List.cons_append,List.nil_append]
    apply Cert.load
    · unfold Switch.words at len
      simp [TState.val,base,ofInt,depot]
      rcases ok.shape with h|h <;> omega
    refine ih (i := i+1) (by omega) ?_ ?_
    · simp (disch := omega) only [nextReg,peek,base]
    intro t keep all
    apply cont
    · intro r hr
      rw [keep r (by omega)]
      simp (disch := omega) only [nextReg,peek]
    · intro z hz hz'
      by_cases eq : z = i
      · subst z
        rw [keep _ (by omega)]
        simp only [nextReg,atReg]
      exact all z (by omega) hz'

private theorem addressDst (ok : p.Ready) (fixed : p.Fixed s) (col : s.regs (loadR p.L-1) = some p.col)
    (loaded : Loaded p s) (cont : ∀ t : S, Loaded p t → t.regs (dest p.L) = some (p.scratch+p.offset) →
      Cert e cut t tail tr) :
    Cert e cut s (target p.L ++ tail) tr := by
  let r := dest p.L-5
  have line : target p.L =
    [(none,.alu (.mulLo 64) r [.reg (rowR p.L),.imm (span p.L)]),
     (none,.alu (.add 64) (r+1) [.reg (work p.L),.reg r]),
     (none,.alu (.mulWide 32 true) (r+2) [.reg (loadR p.L-1),.imm (3*p.L*bytes p.L)]),
     (none,.alu (.add 64) (r+3) [.reg (r+1),.reg (r+2)]),
     (none,.alu (digitOp p.L) (r+4) [.reg (digitR p.L),.imm (power p.L)]),
     (none,.alu (.add 64) (r+5) [.reg (r+3),.reg (r+4)])] := by
    unfold r; rcases ok.shape with h|h <;> rw [h] <;> rfl
  have sz : loadR p.L+words p.L ≤ r ∧ 111 < loadR p.L ∧ digitR p.L < 111 ∧ work p.L < 111 :=
    by unfold r; rcases ok.shape with h|h <;> rw [h] <;> decide
  have row := fixed.row
  have w := fixed.work
  have digit := fixed.digit
  simp only [line,List.cons_append,List.nil_append]
  clear line
  iterate 4 lowerALU
  apply Cert.alu [p.digit,power p.L]
  · simp (disch := omega) only [TState.val,List.mapM_cons,List.mapM_nil,nextReg,peek,digit]
    rfl
  · unfold digitOp; split <;> rfl
  · unfold digitOp; split <;> rfl
  lowerALU
  apply cont
  · intro z hz
    simp (disch := omega) only [peek,nextReg,loaded z hz]
  · rw [show dest p.L = r+5 by unfold r at *; omega]
    simp only [nextReg,atReg]
    exact congrArg some (compute ok)

private theorem writeAll (ok : p.Ready) (len : i+n = words p.L) (loaded : Loaded p s)
    (base : s.regs (dest p.L) = some (p.scratch+p.offset)) :
    Cert e (fun _ => False) s (unroll (put p.L) i n ++ [(none,.exit),(none,.exit)])
      (unroll p.storeAt i n) := by
  induction n generalizing i s with
  | zero => exact Cert.stop rfl
  | succ n ih =>
    rw [unroll,unroll]
    simp only [put,Lane.storeAt,List.cons_append,List.nil_append]
    have room := ok.room
    have fit : p.dst+p.offset+8*i < B := by unfold Switch.words at len; unfold bytes at room; omega
    rw [← Nat.mod_eq_of_lt (mul_bound ok i).2]
    apply Cert.store
    · unfold B Lane.dst at fit; simp [TState.val,base,ofInt,Lane.dst]; omega
    · exact loaded i (by omega)
    · exact ih (by omega) loaded base

end MulTail
open MulTail
open Switch (words unroll)

theorem mul_finish {p : Lane} {s : S} {e : E} (ok : p.Ready) (fixed : p.Fixed s) :
    Cert e (fun _ => False) s (finish p.L)
      (unroll p.grabAt 0 (words p.L) ++ unroll p.storeAt 0 (words p.L)) := by
  apply mul_column ok fixed
  intro t low base col
  refine MulTail.loads ok (by omega) base ?_
  intro u keep loaded
  have sz : 111 < loadR p.L := by rcases ok.shape with h|h <;> rw [h] <;> decide
  refine MulTail.addressDst ok (mul_frame low (fun i hi _ _ => keep i (by omega)))
    ((keep _ (by omega)).trans col) (fun z hz => loaded _ (by omega) hz) ?_
  exact fun _ a b => MulTail.writeAll ok (by omega) a b

#print axioms mul_finish
end ExpLUT
import ExpLUT.HelperClear
import ExpLUT.HelperReduce

/-! Complete helper lane arithmetic, conditional in-place addition, and final stores. -/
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


private theorem address {p : Lane} {s : S} {e : E} {tr cut}
    (ok : p.Ready) (tgt : Targets p.L e.code) (st : p.Frame s) (loaded : p.Loaded (6*p.L) s)
    (off : ∀ t, p.online = false → p.EndRegs t → Cert e cut t (stores p.L) tr)
    (onl : ∀ t, p.online = true → p.EndRegs t → Cert e cut t (online p.L ++ stores p.L) tr) :
    Cert e cut s (finish p.L) (.read (.sp .param) 8 262168 p.dst :: tr) := by
  let d := destReg p.L
  have code : addressDst p.L =
    [(none,.ld .weak (.sp .param) 8 [d-8] (.imm 262168)),
     (none,.alu .mov (d-7) [.reg (d-8)]),
     (none,.alu .mov (d-6) [.reg 2]),
     (none,.alu .mov (d-5) [.reg 0]),
     (none,.alu .mov (d-4) [.reg 1]),
     (none,.alu (.madLo 32) (d-3) [.reg (d-4),.reg (d-5),.reg (d-6)]),
     (none,.alu (.setp .eq 16 true) (d-2) [.reg (if p.L = 4 then 8 else 4),.imm 0]),
     (none,.alu (.mulWide 32 true) (d-1) [.reg (d-3),.imm (bytes p.L)]),
     (none,.alu (.add 64) d [.reg (d-7),.reg (d-1)]),
     (some (d-2,true),.bra (storesPC p.L))] := by
    unfold d; rcases ok.shape with h|h <;> rw [h] <;> rfl
  have reg : 50 < d ∧ ringReg p.L < 40 ∧ loadReg p.L+words p.L ≤ d-8 ∧
      (if p.L = 4 then 8 else 4) < 40 := by
    unfold d; rcases ok.shape with h|h <;> rw [h] <;> decide
  obtain ⟨a,b,c,_,flag,ring,_⟩ := st
  have hi := (helper_sizes ok (k := 0) (by rcases ok.shape with h|h <;> omega)).1
  have shift : AluOp.apply (.mulWide 32 true) [p.i,bytes p.L] = p.offset := by
    change ofInt 64 (toInt 32 p.i * toInt 32 (bytes p.L)) = _
    have lt : toInt 32 p.i = ↑p.i := by unfold toInt; split <;> omega
    rw [lt]
    rcases ok.shape with h|h <;> simp [Lane.offset,h,bytes,Switch.bytes,ofInt,toInt] <;> omega
  have plus : AluOp.apply (.add 64) [p.dst,p.offset] = p.dst+p.offset :=
    Nat.mod_eq_of_lt (by have sd := ok.dst; unfold B bytes Switch.bytes at sd; rcases ok.shape with h|h <;> omega)
  have test : AluOp.apply (.setp .eq 16 true) [p.online.toNat,0] =
      (if p.online then 0 else 1) := by cases p.online <;> rfl
  simp only [finish,code,List.cons_append,List.nil_append]
  clear code
  apply Cert.load rfl
  iterate 5 lowerALU
  simp only [show ∀ x, AluOp.apply .mov [x] = x from fun _ => rfl]
  rw [mad (by omega : p.i < 2^31)]
  lowerALU
  rw [test]
  lowerALU
  rw [shift]
  lowerALU
  rw [plus]
  have post (t : S) (dst : t.regs d = some (p.dst+p.offset))
      (keep : ∀ i : Nat, i < d-8 → t.regs i = s.regs i) : p.EndRegs t := by
    refine ⟨dst,(keep _ (by omega)).trans ring,?_⟩
    intro i hi
    have := (helper_perm hi).1
    exact (keep _ (by omega)).trans (loaded i hi)
  split
  next h =>
    apply Cert.skip
    · simp (disch := omega) only [nextReg,peek,atReg]
    apply onl _ h
    apply post
    · simp only [nextReg,atReg]
    · intro i hi; simp (disch := omega) only [nextReg,peek]
  next h =>
    apply Cert.take
    · simp (disch := omega) only [nextReg,peek,atReg]
    rw [tgt.stores]
    apply off _ (Bool.eq_false_iff.mpr h)
    apply post
    · simp only [nextReg,atReg]
    · intro i hi; simp (disch := omega) only [nextReg,peek]

end Helper
open Helper
open Switch (unroll)

theorem helper_output_bound {p : Lane} (ok : p.Ready) (i : Nat) : p.output i < B := by
  unfold Lane.output
  split
  next h =>
    have q := ok.modulus (i/16) (by omega)
    have := Nat.mod_lt (p.total (6*p.L) (i/16) (i%16)+p.old (i/16) (i%16)) (show 0 < p.q (i/16) by omega)
    unfold B; omega
  next => exact helper_bound ok _ _

namespace Helper
private theorem writeAll {p : Lane} {s : S} {e : E} {i n : Nat}
    (ok : p.Ready) (len : i+n = words p.L) (st : p.Written (words p.L) s) :
    Cert e (fun _ => False) s (unroll (storeAt p.L) i n ++ [(none,.exit),(none,.exit)])
      (unroll p.storeAt i n) := by
  induction n generalizing i s with
  | zero => exact Cert.stop rfl
  | succ n ih =>
    rw [unroll,unroll]
    simp only [storeAt,Lane.storeAt,List.cons_append,List.nil_append]
    have dst := st.1
    have room := ok.dst
    have fit : p.dst+p.offset+8*i < B := by unfold words Switch.words at len; unfold bytes Switch.bytes at room; omega
    rw [← Nat.mod_eq_of_lt (helper_output_bound ok i)]
    apply Cert.store
    · unfold B at fit; simp [TState.val,dst,ofInt]; omega
    · exact st.2 i (by omega)
    · exact ih (by omega) st
end Helper

theorem helper_active {p : Lane} {s : S} {e : E} (ok : p.Ready)
    (tgt : Targets p.L e.code) (start : p.Start s) :
    Cert e (fun _ => False) s (e.code.drop (entry p.L)) p.trace := by
  refine helper_prepare ok tgt start ?_
  intro t fixed loaded
  rw [Lane.final]
  refine Helper.address ok tgt fixed loaded ?_ ?_
  · intro u off regs
    rw [Lane.extra,ite_eq_right (by simp [off]),List.nil_append]
    refine Helper.writeAll ok (by omega) ⟨regs.1,?_⟩
    intro i hi
    simpa [Lane.output,off] using regs.2.2 i hi
  · intro u onl regs
    exact helper_online ok onl regs (fun _ h => Helper.writeAll ok (by omega) h)

#print axioms helper_output_bound
#print axioms helper_active
end ExpLUT

import ExpLUT.HelperBase
import ExpLUT.HelperAdd

/-! Exact integer high-multiplier division for every production reduction
index. The polynomial and modulus base addresses are arbitrary. -/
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


def counts4 (k : Nat) :=
  let r38 := AluOp.apply (.and 16) [k, 255]
  let r39 := AluOp.apply (.mulWide 16 false) [r38, 43691]
  let r40 := AluOp.apply (.shr 32 false) [r39, 19]
  let r41 := AluOp.apply (.cvt 16 32 false) [r40]
  let r42 := AluOp.apply (.mulLo 16) [r41, 12]
  let r43 := AluOp.apply (.sub 16) [r38, r42]
  let r44 := AluOp.apply (.mulWide 16 false) [r43, 43691]
  let r45 := AluOp.apply (.shr 32 false) [r44, 17]
  let r46 := AluOp.apply (.cvt 16 32 false) [r45]
  let r47 := AluOp.apply (.add 16) [r43, r46]
  let r48 := AluOp.apply (.cvt 16 32 false) [k]
  let r49 := AluOp.apply (.and 16) [r48, 255]
  let r50 := AluOp.apply (.mulWide 16 false) [r49, 43691]
  let r51 := AluOp.apply (.shr 32 false) [r50, 19]
  let r52 := AluOp.apply (.cvt 16 32 false) [r51]
  let r53 := AluOp.apply (.mulWide 32 false) [r51, 24]
  let r54 := AluOp.apply (.mulLo 16) [r52, 12]
  let r55 := AluOp.apply (.sub 16) [r48, r54]
  let r56 := AluOp.apply (.and 16) [r55, 255]
  let r57 := AluOp.apply (.mulWide 16 false) [r56, 43691]
  let r59 := AluOp.apply (.shr 32 false) [r57, 17]
  let r68 := AluOp.apply (.add 16) [r47, 1]
  let r69 := AluOp.apply (.and 16) [r68, 3]
  (r69,r53,r59)
private theorem bits4 (k : Nat) (hk : k < 24) : counts4 k = (k%12%3+1,k/12*24,k%12/3) := by
  have all : ∀ i : Fin 24, counts4 i.val = (i.val%12%3+1,i.val/12*24,i.val%12/3) := by decide +kernel
  exact all ⟨k,hk⟩

def counts7 (k : Nat) :=
  let r37 := AluOp.apply (.and 16) [k, 255]
  let r38 := AluOp.apply (.mulWide 16 false) [r37, 34329]
  let r39 := AluOp.apply (.shr 32 false) [r38, 16]
  let r40 := AluOp.apply (.cvt 16 32 false) [r39]
  let r41 := AluOp.apply (.sub 16) [r37, r40]
  let r42 := AluOp.apply (.shr 16 false) [r41, 1]
  let r43 := AluOp.apply (.add 16) [r42, r40]
  let r44 := AluOp.apply (.shr 16 false) [r43, 4]
  let r45 := AluOp.apply (.mulLo 16) [r44, 21]
  let r46 := AluOp.apply (.sub 16) [r37, r45]
  let r47 := AluOp.apply (.mulWide 16 false) [r46, 43691]
  let r48 := AluOp.apply (.shr 32 false) [r47, 17]
  let r49 := AluOp.apply (.cvt 16 32 false) [r48]
  let r50 := AluOp.apply (.add 16) [r46, r49]
  let r51 := AluOp.apply (.cvt 16 32 false) [k]
  let r52 := AluOp.apply (.and 16) [r51, 255]
  let r53 := AluOp.apply (.mulWide 16 false) [r52, 34329]
  let r54 := AluOp.apply (.shr 32 false) [r53, 16]
  let r55 := AluOp.apply (.cvt 16 32 false) [r54]
  let r56 := AluOp.apply (.sub 16) [r52, r55]
  let r57 := AluOp.apply (.shr 16 false) [r56, 1]
  let r58 := AluOp.apply (.add 16) [r57, r55]
  let r59 := AluOp.apply (.shr 16 false) [r58, 4]
  let r60 := AluOp.apply (.cvt 32 16 false) [r59]
  let r61 := AluOp.apply (.mulWide 32 false) [r60, 42]
  let r62 := AluOp.apply (.mulLo 16) [r59, 21]
  let r63 := AluOp.apply (.sub 16) [r51, r62]
  let r64 := AluOp.apply (.and 16) [r63, 255]
  let r65 := AluOp.apply (.mulWide 16 false) [r64, 43691]
  let r67 := AluOp.apply (.shr 32 false) [r65, 17]
  let r76 := AluOp.apply (.add 16) [r50, 1]
  let r77 := AluOp.apply (.and 16) [r76, 3]
  (r77,r61,r67)
private theorem bits7 (k : Nat) (hk : k < 42) : counts7 k = (k%21%3+1,k/21*42,k%21/3) := by
  have all : ∀ i : Fin 42, counts7 i.val = (i.val%21%3+1,i.val/21*42,i.val%21/3) := by decide +kernel
  exact all ⟨k,hk⟩


variable {p : Lane} {s : S} {k : Nat} {e : E} {cut : S → Prop} {tail : Code} {tr : List Access}

private theorem control {j : Nat} (hj : j < 3) :
    AluOp.apply (.setp .eq 16 true) [j+1,0] = 0 := by
  simp [AluOp.apply,Cmp.on,Cmp.test,toInt]
  split_ifs <;> omega

private theorem schedule4 (ok : p.Ready) (hk : k < 6*p.L) (shape : p.L = 4)
    (st : p.Indexed k s)
    (cont : ∀ t : S, p.Indexed k t → p.Setup k t → Cert e cut t tail tr) :
    Cert e cut s (index4 ++ tail) (p.mod (p.limb k) :: tr) := by
  have small : k < 24 := by omega
  have counts := bits4 k small
  have n : (counts4 k).1 = p.n k+1 := by
    rw [counts]; unfold Lane.n Lane.which; rw [shape]
  have offset := congrArg (fun x => x.2.1) counts
  have limb : (counts4 k).2.2 = p.limb k := by
    rw [counts]; unfold Lane.limb Lane.which; rw [shape]
  simp only [counts4] at n offset limb
  have nr := (helper_sizes ok hk).2.2.2.1
  have size := (helper_sizes ok hk).2.2.1
  have col := (helper_sizes ok hk).2.1
  have addr := ok.mat k hk
  have bound := ok.ring
  unfold Lane.fromMatrix bytes Switch.bytes at addr
  unfold B at addr bound
  rw [shape] at addr size col
  obtain ⟨_,_,_,_,_,ring,product,_,_,which,_,_⟩ := st.1
  have ka := st.2.1
  have kb := st.2.2
  simp [shape,ringReg,kReg] at ring product which ka kb
  simp only [index4,Lane.mod,List.cons_append,List.nil_append]
  iterate 17 lowerALU
  rw [offset]
  iterate 6 lowerALU
  rw [limb]
  have wide : AluOp.apply (.mulWide 32 false) [p.limb k,8] = 8*p.limb k := by
    simp [AluOp.apply,Lachesis.product,ofInt]; omega
  have wide' : AluOp.apply (.mulWide 32 false) [p.limb k,128] = 128*p.limb k := by
    simp [AluOp.apply,Lachesis.product,ofInt]; omega
  iterate 5 lowerALU
  apply Cert.load
  · simp (disch := omega) only [TState.val,nextReg,peek,atReg,wide]
    simp [AluOp.apply,ofInt]
    omega
  iterate 3 lowerALU
  rw [n]
  lowerALU
  rw [control nr]
  apply cont
  · refine ⟨?_,?_,?_⟩
    · unfold Lane.Frame
      have frame := st.1
      simp [Lane.Frame,shape,ringReg] at frame ⊢
      simp (disch := omega) only [nextReg,peek]
      exact frame
    · rw [shape]; simp (disch := omega) only [kReg,ite_true,nextReg,peek,ka]
    · simp [shape,kReg]
      simp (disch := omega) only [nextReg,peek,kb]
  · unfold Lane.Setup
    simp [countReg,shape,ringReg]
    simp (disch := omega) only [nextReg,peek,atReg,ring,wide']
    simp [Lane.fromMatrix,shape,bytes,Switch.bytes,AluOp.apply,Nat.shiftLeft_eq]
    omega

private theorem schedule7 (ok : p.Ready) (hk : k < 6*p.L) (shape : p.L = 7)
    (st : p.Indexed k s)
    (cont : ∀ t : S, p.Indexed k t → p.Setup k t → Cert e cut t tail tr) :
    Cert e cut s (index7 ++ tail) (p.mod (p.limb k) :: tr) := by
  have small : k < 42 := by omega
  have counts := bits7 k small
  have n : (counts7 k).1 = p.n k+1 := by
    rw [counts]; unfold Lane.n Lane.which; rw [shape]
  have offset := congrArg (fun x => x.2.1) counts
  have limb : (counts7 k).2.2 = p.limb k := by
    rw [counts]; unfold Lane.limb Lane.which; rw [shape]
  simp only [counts7] at n offset limb
  have nr := (helper_sizes ok hk).2.2.2.1
  have size := (helper_sizes ok hk).2.2.1
  have col := (helper_sizes ok hk).2.1
  have addr := ok.mat k hk
  have bound := ok.ring
  unfold Lane.fromMatrix bytes Switch.bytes at addr
  unfold B at addr bound
  rw [shape] at addr size col
  obtain ⟨_,_,_,_,_,ring,product,_,_,which,_,_⟩ := st.1
  have ka := st.2.1
  have kb := st.2.2
  simp [shape,ringReg,kReg] at ring product which ka kb
  simp only [index7,Lane.mod,List.cons_append,List.nil_append]
  iterate 26 lowerALU
  rw [offset]
  iterate 6 lowerALU
  rw [limb]
  have wide : AluOp.apply (.mulWide 32 false) [p.limb k,8] = 8*p.limb k := by
    simp [AluOp.apply,Lachesis.product,ofInt]; omega
  have wide' : AluOp.apply (.mulWide 32 false) [p.limb k,128] = 128*p.limb k := by
    simp [AluOp.apply,Lachesis.product,ofInt]; omega
  iterate 5 lowerALU
  apply Cert.load
  · simp (disch := omega) only [TState.val,nextReg,peek,atReg,wide]
    simp [AluOp.apply,ofInt]
    omega
  iterate 3 lowerALU
  rw [n]
  lowerALU
  rw [control nr]
  apply cont
  · refine ⟨?_,?_,?_⟩
    · unfold Lane.Frame
      have frame := st.1
      simp [Lane.Frame,shape,ringReg] at frame ⊢
      simp (disch := omega) only [nextReg,peek]
      exact frame
    · rw [shape]; simp (disch := omega) only [kReg,ite_false,show ¬(7:Nat) = 4 by decide,nextReg,peek,ka]
    · simp [shape,kReg]
      simp (disch := omega) only [nextReg,peek,kb]
  · unfold Lane.Setup
    simp [countReg,shape,ringReg]
    simp (disch := omega) only [nextReg,peek,atReg,ring,wide']
    simp [Lane.fromMatrix,shape,bytes,Switch.bytes,AluOp.apply]
    omega

end Helper
open Helper

theorem helper_index {p : Lane} {s : S} {k : Nat} {e : E} {cut tail tr}
    (ok : p.Ready) (hk : k < 6*p.L) (st : p.Indexed k s)
    (cont : ∀ t : S, p.Indexed k t → p.Setup k t → Cert e cut t tail tr) :
    Cert e cut s (Helper.index p.L ++ tail) (p.mod (p.limb k) :: tr) := by
  rcases ok.shape with h|h
  · rw [h]; exact schedule4 ok hk h st cont
  · rw [h]; exact schedule7 ok hk h st cont

#print axioms helper_index
end ExpLUT

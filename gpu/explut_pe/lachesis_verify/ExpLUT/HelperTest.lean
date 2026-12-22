import ExpLUT.HelperCopy

/-! The two online add schedules, including the late modulus load for every nonzero tower. -/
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


def front (L j z : Nat) := destReg L+1+65*j+4*z+(if z=0 then 0 else 1)
def subtract (L j z : Nat) := destReg L+1+65*j+4*z+4

def Lane.sum (p : Lane) (j z : Nat) := p.total (6*p.L) j z + p.old j z
def Lane.adjust (p : Lane) (j z : Nat) := if p.sum j z < p.q j then 0 else p.q j

def Lane.EndRegs (p : Lane) (s : S) :=
  s.regs (destReg p.L) = some (p.dst+p.offset) ∧ s.regs (ringReg p.L) = some p.ring ∧
  p.Loaded (6*p.L) s

def Lane.Pending (p : Lane) (j z : Nat) (s : S) :=
  s.regs (plusReg p.L j z) = some (p.sum j z) ∧ s.regs (subtract p.L j z) = some (p.adjust j z)

def Lane.Tested (p : Lane) (j z : Nat) (s : S) :=
  p.EndRegs s ∧ (z ≠ 0 → s.regs (prime p.L j) = some (p.q j)) ∧
  ∀ a b, b < 16 → 16*a+b < 16*j+z → p.Pending a b s

private theorem selectQ {x q : Nat} (hx : x < 2^64) (hq : q < 2^31) :
    AluOp.apply .selp [0,q,AluOp.apply (.setp .lt 64 false) [x,q]] =
      if x < q then 0 else q := by
  simp [AluOp.apply,Cmp.on,Cmp.test]; split_ifs <;> omega

end Helper
open Helper

theorem helper_test {p : Lane} {s : S} {e : E} {tail cut tr} {j z}
    (ok : p.Ready) (onl : p.online) (hj : j < p.L) (hz : z < 16) (st : p.Tested j z s)
    (cont : ∀ t, (∀ r : Nat, r < front p.L j z → t.regs r = s.regs r) →
      t.regs (prime p.L j) = some (p.q j) → p.Pending j z t → Cert e cut t tail tr) :
    Cert e cut s (testSum p.L j z ++ tail) (p.update j z ++ tr) := by
  have lb : loadReg p.L + Helper.words p.L ≤ destReg p.L ∧ ringReg p.L ≤ destReg p.L ∧ p.L ≤ 7 := by
    rcases ok.shape with h|h <;> rw [h] <;> decide
  have idx : 16*j+z < 16*p.L := by omega
  have high : 16*j+z < Helper.words p.L := by unfold Helper.words Switch.words; omega
  have sum := st.1.2.2 _ high
  have a : (16*j+z)/16 = j := by omega
  have b : (16*j+z)%16 = z := by omega
  simp [perm,Lane.word,idx,a,b] at sum
  have dst := st.1.1
  have ring := st.1.2.1
  have q := (ok.modulus _ hj).2
  have old := ok.old onl _ hj _ hz
  have tot := helper_total ok (6*p.L) hj z
  have small : p.sum j z < 2^64 := by unfold Lane.sum; omega
  have add : AluOp.apply (.add 64) [p.total (6*p.L) j z,p.old j z] = p.sum j z :=
    Nat.mod_eq_of_lt small
  have adj : AluOp.apply .selp [0,p.q j,AluOp.apply (.setp .lt 64 false) [p.sum j z,p.q j]] =
      p.adjust j z := selectQ small q
  have sr := ok.ring
  have sd := ok.dst
  unfold bytes Switch.bytes B at sd
  unfold B at sr
  have read : s.val e (.disp (destReg p.L) 64 (8*(16*j+z))) = some (p.dst+p.offset+8*(16*j+z)) := by
    simp [TState.val,dst,ofInt]; omega
  have mod : s.val e (.disp (ringReg p.L) 64 (8*j)) = some (p.ring+8*j) := by
    simp [TState.val,ring,ofInt]; omega
  have guard : prime p.L j < front p.L j z ∨ z = 0 := by
    unfold prime front; split_ifs <;> omega
  have range : front p.L j z ≤ plusReg p.L j z - 1 ∧ destReg p.L < front p.L j z ∧
      plusReg p.L j z < destReg p.L+1+65*j+4*z+3 := by
    unfold front plusReg; split_ifs <;> omega
  have noAlias : prime p.L j ≠ plusReg p.L j z ∧ prime p.L j < destReg p.L+1+65*j+4*z+3 := by
    unfold prime plusReg; split_ifs <;> omega
  by_cases nz : z = 0
  · by_cases first : j = 0
    · have pr : prime p.L j = front p.L j z ∧ prime p.L j < plusReg p.L j z - 1 := by
        simp [prime,plusReg,front,first,nz]
      simp only [testSum,loadQ,Lane.update,Lane.readOld,Lane.mod,ite_eq_left (And.intro first nz),
        ite_eq_right (show ¬(j ≠ 0 ∧ z = 0) by omega),List.cons_append,List.nil_append]
      apply Cert.load mod
      apply Cert.load
      · simp (disch := omega) [TState.val,nextReg,peek,dst,ofInt]; omega
      have pLess := pr.2
      have pEq := pr.1.ge
      clear first nz pr
      lowerALU
      rw [add]
      lowerALU
      lowerALU
      rw [adj]
      apply cont
      · intro r hr; simp (disch := omega) only [nextReg,peek]
      · simp (disch := omega) only [nextReg,peek,atReg]
      · unfold Lane.Pending subtract
        simp (disch := omega) only [nextReg,peek,atReg,and_self]
    · have pr : prime p.L j ≥ front p.L j z := by simp [prime,front,first,nz]
      simp only [testSum,loadQ,Lane.update,Lane.readOld,Lane.mod,ite_eq_left (And.intro first nz),
        ite_eq_right (show ¬(j = 0 ∧ z = 0) by omega),List.cons_append,List.nil_append]
      apply Cert.load read
      clear nz
      lowerALU
      rw [add]
      apply Cert.load
      · simp (disch := omega) only [TState.val,nextReg,peek,ring]
        simpa only [TState.val,ring] using mod
      lowerALU
      lowerALU
      rw [adj]
      apply cont
      · intro r hr; simp (disch := omega) only [nextReg,peek]
      · simp (disch := omega) only [nextReg,peek,atReg]
      · unfold Lane.Pending subtract
        simp (disch := omega) only [nextReg,peek,atReg,and_self]
  · have pr := st.2.1 nz
    simp only [testSum,Lane.update,Lane.readOld,ite_eq_right (show ¬(j ≠ 0 ∧ z = 0) by omega),
      ite_eq_right (show ¬(j = 0 ∧ z = 0) by omega),List.cons_append,List.nil_append]
    apply Cert.load read
    lowerALU
    rw [add]
    lowerALU
    lowerALU
    rw [adj]
    apply cont
    · intro r hr; simp (disch := omega) only [nextReg,peek]
    · simp (disch := omega) only [nextReg,peek,pr]
    · unfold Lane.Pending subtract
      simp (disch := omega) only [nextReg,peek,atReg,and_self]

#print axioms helper_test
end ExpLUT

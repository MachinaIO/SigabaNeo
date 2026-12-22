import ExpLUT.DigitEntry

/-! Two private polynomial arrays. The compiler stages a full row through
registers before clearing the first array for transform output. -/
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


def Lane.Wiping (p : Lane) (i : Nat) (s : S) :=
  p.Fixed s ∧ s.regs (first p.L-4) = some (depot+8*i) ∧ s.regs (copyReg p.L+1) = some i

def Lane.Thread (p : Lane) (s : S) :=
  s.regs 0 = some 32 ∧ s.regs 1 = some (p.i/32) ∧ s.regs 2 = some (p.i%32) ∧
  s.regs 3 = some depot

def Lane.AtTower (p : Lane) (j : Nat) (s : S) :=
  p.Thread s ∧ s.regs (first p.L-3) = some j ∧
    Pointers p.L (p.ptr j) s

def copySlot (L i : Nat) := if i = 0 then copyReg L else copyReg L+1+i

end Digit
open Digit
open Switch (unroll)

theorem digit_loads {s : S} {e : E} {d b i n : Nat} {tail tr} (v : Nat → Nat)
    (base : s.regs b = some depot) (low : b < d+i) (bound : i+n ≤ 224)
    (cont : ∀ t : S, (∀ r : Nat, r < d+i → t.regs r = s.regs r) →
      (∀ z, i ≤ z → z < i+n → t.regs (d+z) = some (v z)) → Cert e (fun _ => False) t tail tr) :
    Cert e (fun _ => False) s (unroll (load d b) i n ++ tail)
      (unroll (fun z => [Access.read (.sp .local) 8 (depot+8*z) (v z)]) i n ++ tr) := by
  induction n generalizing s i with
  | zero => exact cont s (fun _ _ => rfl) (by intro z lo hi; omega)
  | succ n ih =>
    rw [unroll,unroll]
    simp only [load,List.cons_append,List.nil_append]
    apply Cert.load
    · simp [TState.val,base,ofInt,depot,Switch.depot]
      omega
    refine ih ?_ (by omega) (by omega) ?_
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
      · exact all _ (by omega) (by omega)

#print axioms digit_loads
namespace Digit

private theorem saves {p : Lane} {s : S} {e : E} {tail tr i n}
    (ok : p.Ready) (len : i+n = words p.L) (fixed : p.Fixed s)
    (zero : s.regs (copyReg p.L+1) = some 0)
    (stored : ∀ z < words p.L, s.regs (copySlot p.L z) = some (p.reduced z))
    (cont : ∀ t, p.Wiping 0 t → Cert e (fun _ => False) t tail tr) :
    Cert e (fun _ => False) s (unroll (save p.L) i n ++
      ((none,.alu .mov (first p.L-4) [.reg 7])::tail)) (unroll p.moveOut i n ++ tr) := by
  induction n generalizing s i with
  | zero =>
    have h7 := fixed.2.2.2.2.1
    have lo : 17 ≤ first p.L-4 ∧ copyReg p.L+1 < first p.L-4 := by
      unfold first copyReg words Switch.words
      rcases ok.shape with h|h <;> rw [h] <;> decide
    simp only [unroll,List.nil_append]
    lowerALU
    apply cont
    refine ⟨?_,?_,?_⟩
    · unfold Lane.Fixed
      simp (disch := omega) only [nextReg,peek]
      exact fixed
    · simp only [nextReg,atReg]; rfl
    · simp (disch := omega) only [nextReg,peek,zero]
  | succ n ih =>
    have small : p.reduced i < B := by
      unfold Lane.reduced
      split
      next hi =>
        have good := digit_good ok (by omega : i/16 < p.L)
        exact (good.2.2.2.2 (i%16) (by omega)).trans (by have := good.2.1; omega)
      next => decide
    rw [unroll,unroll]
    simp only [save,Lane.moveOut,List.cons_append,List.nil_append]
    rw [show Access.localWord (depot+8*(words p.L+i)) (p.reduced i) =
      .localWord (depot+8*(words p.L+i)) (p.reduced i % B) by rw [Nat.mod_eq_of_lt small]]
    refine Cert.localWord _ ?_ (stored i (by omega)) (ih (s := s.adv) (i := i+1) (by omega) fixed zero stored)
    have addr := fixed.2.2.2.2.2.2.1
    simp [TState.val,addr,ofInt,depot,Switch.depot,words,Switch.words,bytes,Switch.bytes]
    unfold words Switch.words at len
    rcases ok.shape with h|h <;> omega

private theorem copyCert {p : Lane} {s : S} {e : E} {tail tr} (ok : p.Ready)
    (fixed : p.Fixed s)
    (cont : ∀ t, p.Wiping 0 t → Cert e (fun _ => False) t tail tr) :
    Cert e (fun _ => False) s (copy p.L ++ tail)
      (unroll p.moveIn 0 (words p.L) ++ (unroll p.moveOut 0 (words p.L) ++ tr)) := by
  have lo : 206 ≤ copyReg p.L := by unfold copyReg; split <;> decide
  have size : 0 < words p.L ∧ words p.L ≤ 224 := by
    unfold words Switch.words
    rcases ok.shape with h|h <;> omega
  have h8 := fixed.2.2.2.2.2.1
  have cut : unroll p.moveIn 0 (words p.L) = p.moveIn 0 ++ unroll p.moveIn 1 (words p.L-1) := by
    conv => lhs; rw [show words p.L = words p.L-1+1 by omega,unroll]
  rw [cut]
  simp only [copy,load,Lane.moveIn,List.append_assoc,List.cons_append,List.nil_append]
  apply Cert.load
  · simp [TState.val,h8,ofInt,depot,Switch.depot]
  lowerALU
  refine digit_loads p.reduced ?_ (by omega) (by omega) ?_
  · simp (disch := omega) only [nextReg,peek,h8]
  intro t keep all
  refine saves ok (by omega) ?_ ?_ ?_ cont
  · unfold Lane.Fixed
    simp (disch := omega) only [keep,nextReg,peek]
    exact fixed
  · rw [keep _ (by omega)]
    simp only [nextReg,atReg]; rfl
  · intro z hz
    rw [copySlot]
    split
    next h =>
      subst z
      rw [keep _ (by omega)]
      simp (disch := omega) only [nextReg,peek,atReg,Nat.add_zero]
    next h => exact all z (by omega) (by omega)


private theorem wipeAll {p : Lane} {s : S} {e : E} {i n mark tr}
    (ok : p.Ready) (tgt : Targets p.L mark e.code) (len : i+n+1 = words p.L)
    (state : p.Wiping i s)
    (cont : ∀ t, p.AtTower 0 t → Cert e (fun _ => False) t (loop p.L ++ finish p.L) tr) :
    Cert e (fun _ => False) s (wipe p.L ++ (loop p.L ++ finish p.L))
      (unroll Switch.clearAt i (n+1) ++ tr) := by
  have low : 206 ≤ copyReg p.L ∧ copyReg p.L+1 < first p.L-4 ∧ words p.L ≤ 224 := by
    unfold first copyReg words Switch.words
    rcases ok.shape with h|h <;> rw [h] <;> decide
  induction n generalizing i s with
  | _ =>
    obtain ⟨fixed,base,idx⟩ := state
    have ring := fixed.2.2.2.2.2.2.2
    rw [unroll]
    simp only [wipe,Switch.clearAt,List.cons_append,List.nil_append]
    lowerALU
    apply Cert.localPair 0 0
    · simp (disch := omega) only [TState.val,nextReg,peek,base]
      simp [ofInt,depot,Switch.depot]
      omega
    · simp only [TState.val,nextReg,atReg]; rfl
    · simp only [TState.val,nextReg,atReg]; rfl
    lowerALU
    rw [show AluOp.apply (.add 64) [depot+8*i,8] = depot+8*(i+1) by
      change (depot+8*i+8)%B = _
      unfold depot Switch.depot B
      omega]
    lowerALU
    rw [show AluOp.apply (.add 64) [i,1] = i+1 by
      change (i+1)%2^64 = _
      omega]
    lowerALU
    first
    | apply Cert.skip
      · simp (disch := omega) only [nextReg,atReg]
        simp [AluOp.apply,Cmp.on,Cmp.test]
      · simp only [unroll,List.nil_append]
        lowerALU
        apply cont
        refine ⟨?_,?_,?_⟩
        · unfold Lane.Thread
          simp (disch := omega) only [nextReg,peek]
          exact ⟨fixed.1,fixed.2.1,fixed.2.2.1,fixed.2.2.2.1⟩
        · simp (disch := omega) only [nextReg,peek,atReg]; rfl
        · intro r hr
          rcases hr with rfl|rfl|rfl|rfl
          · simp (disch := omega) only [nextReg,peek]
            exact fixed.2.2.2.2.1
          · simp (disch := omega) only [nextReg,peek]
            exact fixed.2.2.2.2.2.2.1
          · simp (disch := omega) only [nextReg,peek]
            exact ring
          · simp (disch := omega) only [nextReg,atReg]
            simp [Lane.ptr,AluOp.apply,show first p.L-1 ≠ 7 by omega,show first p.L-1 ≠ 9 by omega,
              show first p.L-1 ≠ 16 by omega]
    | apply Cert.take
      · simp only [nextReg,atReg]
        simp [AluOp.apply,Cmp.on,Cmp.test]
        omega
      · rw [tgt.wipe]
        rename_i n ih
        refine ih (i := i+1) (by omega) ⟨?_,?_,?_⟩
        · unfold Lane.Fixed
          simp (disch := omega) only [nextReg,peek]
          exact fixed
        · simp (disch := omega) only [nextReg,peek,atReg]
        · simp (disch := omega) only [nextReg,peek,atReg]

end Digit
open Digit

theorem digit_copy {p : Lane} {s : S} {e : E} {mark tr}
    (ok : p.Ready) (tgt : Targets p.L mark e.code) (fixed : p.Fixed s)
    (cont : ∀ t, p.AtTower 0 t → Cert e (fun _ => False) t (loop p.L ++ finish p.L) tr) :
    Cert e (fun _ => False) s (Digit.rest p.L)
      (Switch.unroll p.moveIn 0 (Digit.words p.L) ++ (Switch.unroll p.moveOut 0 (Digit.words p.L) ++
        (Switch.unroll Switch.clearAt 0 (Digit.words p.L) ++ tr))) := by
  apply copyCert ok fixed
  intro t st
  have pos : Digit.words p.L = Digit.words p.L - 1 + 1 := by
    unfold Digit.words Switch.words
    rcases ok.shape with h|h <;> omega
  rw [pos]
  exact wipeAll ok tgt (by omega) st cont

#print axioms digit_copy
end ExpLUT

import ExpLUT.DigitOrder

/-! Column-major progress through the balanced-digit stores. The copy to the
second half of the depot precedes a second clear of the first half. -/
namespace ExpLUT
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000
namespace Digit
open Switch (unroll clearAt)


variable {p : Lane} {h : Heap} {m : Bytes} {u : ByteMemory} {i j k z : Nat}

def Written (p : Lane) (m : Bytes) (z j : Nat) :=
  ∀ i < words p.L, Holds p m i
    (if i < 16*p.L ∧ (i%16 < z ∨ i%16 = z ∧ i/16 < j) then p.val (i/16) (i%16) else 0)

def CopiedWords (p : Lane) (m : Bytes) (n : Nat) :=
  ∀ i < n, Holds p m (words p.L+i) (p.reduced i)

private theorem clearAll {b : Nat} (st : Stable h u m) (len : i+k = words p.L)
    (zeros : ∀ t < i, Holds p m t 0) (old : CopiedWords p m b) :
    ∃ n, Runs p h m (unroll clearAt i k) n ∧ Stable h u n ∧
      (∀ t < words p.L, Holds p n t 0) ∧ CopiedWords p n b := by
  induction k generalizing i m with
  | zero => exact ⟨m,Runs.nil _ _ _,st,fun t ht => zeros t (by omega),old⟩
  | succ k ih =>
    obtain ⟨r,run,next,put⟩ := digit_clear (p := p) (i := i) st (by omega)
    have step : ∀ t < i+1, Holds p r t 0 := by
      intro t ht
      by_cases he : i = t
      · subst t; exact put.1
      exact put.2 _ _ he (zeros t (by omega))
    obtain ⟨n,tail,last,row⟩ := ih next (by omega) step (fun t ht => put.2 _ _ (by omega) (old t ht))
    exact ⟨n,run.append tail,last,row⟩

private theorem readMod (ok : p.Ready) (data : Resident p u) (st : Stable h u m) (hj : j < p.L) :
    Runs p h m [.read (.sp .global) 8 (p.ring+8*j) (p.q j)] m := by
  have a := digit_fetch ok data st hj .q rfl
  have big : 339 ≤ first p.L := by
    unfold first copyReg words Switch.words
    rcases ok.shape with hl|hl <;> rw [hl] <;> decide
  have ring := ok.ring
  unfold B at ring
  have eq : address (p.ptr j (first p.L-1)) 0 = p.ring+8*j := by
    simp [Lane.ptr,address,ofInt,show first p.L-1 ≠ 7 by omega,show first p.L-1 ≠ 9 by omega,
      show first p.L-1 ≠ 16 by omega]; omega
  simp only [Lane.readAtInput,base,disp,Switch.Input.off,eq] at a
  exact a

private theorem writeCol (ok : p.Ready) (data : Resident p u) (st : Stable h u m)
    (hz : z < 16) (len : j+k = p.L) (before : Written p m z j) :
    ∃ n, Runs p h m (unroll (p.writeDigit z) j k) n ∧ Stable h u n ∧ Written p n (z+1) 0 := by
  induction k generalizing j m with
  | zero =>
    refine ⟨m,Runs.nil _ _ _,st,?_⟩
    intro i hi
    have old := before i hi
    simp only [show (i < 16*p.L ∧ (i%16 < z ∨ i%16 = z ∧ i/16 < j)) ↔
      (i < 16*p.L ∧ (i%16 < z+1 ∨ i%16 = z+1 ∧ i/16 < 0)) by omega] at old
    exact old
  | succ k ih =>
    have bound : 16*j+z < 2*words p.L := by unfold words Switch.words; omega
    obtain ⟨r,wr,next,put⟩ := digit_save (p := p) st bound (p.val j z)
    have head : Runs p h m (p.writeDigit z j) r := by
      unfold Lane.writeDigit
      split
      · exact (readMod ok data st (by omega : j < p.L)).append wr
      · exact wr
    have step : Written p r z (j+1) := by
      intro t ht
      by_cases he : 16*j+z = t
      · subst t
        rw [ite_eq_left (by omega),show (16*j+z)/16 = j by omega,show (16*j+z)%16 = z by omega]
        exact put.1
      apply put.2 _ _ he
      simp only [show (t%16 = z ∧ t/16 < j+1) ↔ (t%16 = z ∧ t/16 < j) by omega]
      exact before t ht
    obtain ⟨n,tail,last,out⟩ := ih next (by omega) step
    exact ⟨n,head.append tail,last,out⟩

private theorem columns (ok : p.Ready) (data : Resident p u) (st : Stable h u m)
    (len : z+k = 16) (before : Written p m z 0) :
    ∃ n, Runs p h m (unroll p.coeffAt z k) n ∧ Stable h u n ∧
      ∀ i < words p.L, Holds p n i (p.reduced i) := by
  induction k generalizing z m with
  | zero =>
    refine ⟨m,Runs.nil _ _ _,st,?_⟩
    intro i hi
    have old := before i hi
    unfold Lane.reduced
    simp only [show i%16 < z by omega,true_or,and_true] at old
    exact old
  | succ k ih =>
    have read := digit_source ok data st (by omega : z < 16)
    obtain ⟨r,wr,next,step⟩ := writeCol (j := 0) (k := p.L) ok data st (by omega) (by omega) before
    obtain ⟨n,tail,last,out⟩ := ih next (by omega) step
    exact ⟨n,(read.append wr).append tail,last,out⟩

private theorem reads (ok : p.Ready) (len : i+k = words p.L)
    (filled : ∀ t < words p.L, Holds p m t (p.reduced t)) :
    Runs p h m (unroll p.moveIn i k) m := by
  induction k generalizing i with
  | zero => exact Runs.nil _ _ _
  | succ k ih =>
    have bound : p.reduced i < B := by
      unfold Lane.reduced
      split
      next =>
        have good := digit_good ok (by omega : i/16 < p.L)
        exact (good.2.2.2.2 (i%16) (by omega)).trans (by have := good.2.1; omega)
      next => decide
    exact (digit_private_read h (by omega) bound (filled i (by omega))).append (ih (by omega))

private theorem duplicate (st : Stable h u m) (len : i+k = words p.L) (old : CopiedWords p m i) :
    ∃ n, Runs p h m (unroll p.moveOut i k) n ∧ Stable h u n ∧ CopiedWords p n (words p.L) := by
  induction k generalizing i m with
  | zero => exact ⟨m,Runs.nil _ _ _,st,by rw [← len,Nat.add_zero]; exact old⟩
  | succ k ih =>
    obtain ⟨r,wr,next,put⟩ := digit_save (p := p) (i := words p.L+i) st (by omega) (p.reduced i)
    have step : CopiedWords p r (i+1) := by
      intro t ht
      by_cases he : i = t
      · subst t; exact put.1
      exact put.2 _ _ (by omega) (old t (by omega))
    obtain ⟨n,tail,last,out⟩ := ih next (by omega) step
    exact ⟨n,wr.append tail,last,out⟩

def Lane.prepare (p : Lane) :=
  unroll clearAt 0 (words p.L) ++ [p.qRead] ++ unroll p.coeffAt 0 16 ++
  unroll p.moveIn 0 (words p.L) ++ unroll p.moveOut 0 (words p.L) ++ unroll clearAt 0 (words p.L)

end Digit
open Digit

theorem digit_prepare {p : Lane} {h : Heap} {m : Bytes} {u : ByteMemory}
    (ok : p.Ready) (data : Resident p u) (st : Stable h u m) :
    ∃ n, Runs p h m p.prepare n ∧ Stable h u n ∧
      (∀ t < Digit.words p.L, Holds p n t 0) ∧ CopiedWords p n (Digit.words p.L) := by
  obtain ⟨a,ca,sa,clean,_⟩ := clearAll (p := p) (i := 0) (k := Digit.words p.L) (b := 0)
    st (by omega) (by intro i hi; omega) (by intro i hi; omega)
  have init : Written p a 0 0 := by
    intro i hi
    rw [ite_eq_right (by omega)]
    exact clean i hi
  have read := readMod ok data sa (digit_sizes ok).2.2.2.1
  obtain ⟨b,cb,sb,filled⟩ := columns (k := 16) ok data sa rfl init
  have loads := reads (i := 0) (k := Digit.words p.L) (h := h) ok (by omega) filled
  obtain ⟨c,cc,sc,copied⟩ := duplicate (p := p) (i := 0) (k := Digit.words p.L)
    sb (by omega) (by intro i hi; omega)
  obtain ⟨n,cn,sn,out⟩ := clearAll (i := 0) (k := Digit.words p.L)
    sc (by omega) (by intro i hi; omega) copied
  exact ⟨n,((((ca.append read).append cb).append loads).append cc).append cn,sn,out⟩

#print axioms digit_prepare
end ExpLUT

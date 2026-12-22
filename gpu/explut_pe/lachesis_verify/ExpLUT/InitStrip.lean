import ExpLUT.InitKey

/-! Reusable unrolled source strip, reading the coefficient words high to
low, plus the unconditional branch instruction. The preceding checker
only admits addresses disjoint from the other lanes' output slots. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

theorem jump {w : World} {f : Replay.Frame} {pc n : Nat}
    (fetch : w.e.code[f.pc]? = some (none,.bra pc)) :
    run w (n+1) f = run w n {f with pc} := by
  unfold run
  rw [Checked.drive,List.getElem?_toArray,fetch]
  simp [Replay.issue,Guard.eval,quiet,publish,done]

def strip (ptr d : Nat) : Nat → Code
  | 0 => []
  | k+1 =>
    (none,.ld .weak (.sp .global) 8 [d] (.disp ptr 64 (↑(8*k)))) ::
      strip ptr (d+1) k

theorem strip_len (ptr d n : Nat) : (strip ptr d n).length = n := by
  induction n generalizing d <;> simp_all [strip]

structure Resident (l : Lane) (m : Bytes) (src n : Nat) (v : Nat → Nat) : Prop where
  values : HoldsArray (snapshot l.h m) src n v
  fit : src+8*n ≤ B
  align : src%8 = 0
  clear : Outside l.out src (8*n)

theorem Resident.read {l : Lane} {m : Bytes} {src n j : Nat} {v : Nat → Nat}
    {ptr d : Nat} {r : RF} (mem : Resident l m src n v) (hi : l.i < l.a.n)
    (addr : r ptr = some src) (hj : j < n) :
    Cycle (l.w m) r (none,.ld .weak (.sp .global) 8 [d] (.disp ptr 64 (↑(8*j))))
      (put r d (v j)) := by
  obtain ⟨small,bytes⟩ := mem.values j hj
  have al : (src+8*j)%8 = 0 := by simp [Nat.add_mod,mem.align]
  have bound := mem.fit
  exact ld (l := l) (m := m) (off := 8*j) addr rfl (by omega) al
    (fun y lo up => exterior hi mem.clear (by omega) (by omega)) small bytes

theorem readStrip {l : Lane} {m : Bytes} {src n k ptr d : Nat} {v : Nat → Nat} {r : RF}
    (mem : Resident l m src n v) (hi : l.i < l.a.n) (addr : r ptr = some src)
    (low : ptr < d) (len : k ≤ n) :
    ∃ s, Block (l.w m) r (strip ptr d k) s ∧ Below r s d ∧
      ∀ j < k, s (d+k-1-j) = some (v j) := by
  induction k generalizing d r with
  | zero => exact ⟨r,Block.nil,fun _ _ => rfl,by simp⟩
  | succ k ih =>
    have head := mem.read (d := d) hi addr len
    obtain ⟨s,tail,keep,rest⟩ := ih (r := put r d (v k)) (d := d+1)
      ((put_lt _ _ low).trans addr) (by omega) (by omega)
    refine ⟨s,Block.cons head tail,fun i h => (keep _ (by omega)).trans (put_lt _ _ h),?_⟩
    intro j hj
    by_cases eq : j = k
    · subst j
      rw [show d+k.succ-1-k = d by omega,keep d (by omega),put_same]
    rw [show d+k.succ-1-j = d+1+k-1-j by omega]
    exact rest j (by omega)

theorem lt32 {i n : Nat} (hi : i < 2^31) (hn : n < 2^31) :
    AluOp.apply (.setp .lt 32 true) [i,n] = (decide (i < n)).toNat := by
  simp [AluOp.apply,Cmp.on,Cmp.test,toInt,Bool.toNat]
  split_ifs <;> omega

theorem startFrom {a : Mode} {p : Args} {i : Nat} {w : World} {f : Replay.Frame}
    {cs : Code} (entry : a.Entry p i w f)
    (code : Segment w.e.code (a.prologue.length+1) cs) :
    w.e.code.drop f.pc = cs ++ w.e.code.drop (f.pc+cs.length) := by
  rw [entry.1]; exact code.split

end ExpLUT.InitPTX

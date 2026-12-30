import SigabaNeoStd.Lattices.GPU.Run.Automorphism.Device

namespace SigabaNeo.Lattices.GPU.Automorphism
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

/-! Both calls to reverseBits are compiled to a six-instruction loop
body followed by a predicate branch. In the second loop the low bit of
the initial exponent is skipped before the first insertion. -/

def headPC (b : Bool) := if b then 61 else 37
def predReg (b : Bool) := if b then 51 else 37
def accum (b : Bool) := if b then 48 else 32
def digit (b : Bool) (q : ℕ) := if b then q/2 else q
def again (d : ℕ) : UInt64 := if 3 < 2^(d+1) then 1 else 0

def reserve (b : Bool) (p : Param) (L : Layout) (k : UInt64) (i : ℕ) : SymRegs :=
  if b then atEnd L i (p.slot i) else (30,skip p.depth)::first p L k i

def withinLoop (b : Bool) (p : Param) (L : Layout) (k : UInt64) (i d q a : ℕ) : SymRegs :=
  (accum b,u a)::(if b then 44 else 33,u q)::(if b then 7 else 34,u (2^d))::reserve b p L k i

theorem deposit {a : ℕ} (ha : a < 2^64) (q : ℕ) :
    insert64 (u a) (u q &&& 1) 1 63 = u (2*a + q%2) := by
  rw [show (1 : UInt64) = u 1 by rfl,odd_ofNat q,insert64,insertField,ite_eq_left (by decide : 64 ≤ 1+63),joinBits,
    toNat_ofNat_lt ha,toNat_ofNat_lt (by omega : q%2 < 2^64),UInt64.ofNat_mod_size]
  simp

theorem half {q : ℕ} (hq : q < 2^64) : shrw 64 (u q) 1 = u (q/2) :=
  shr_ofNat hq (by decide : 1 < 64)

theorem nextDegree {d : ℕ} (hd : 2^(d+1) < 2^64) :
    shrw 64 (u (2^(d+1))) 1 = u (2^d) := by
  rw [half hd,pow_succ,Nat.mul_div_cancel _ (by decide : 0 < 2)]

theorem again_eq {d : ℕ} (hd : 2^(d+1) < 2^64) :
    (if (3:UInt64).toNat < (u (2^(d+1))).toNat then (1:UInt64) else 0) = again d := by
  rw [toNat_ofNat_lt hd]; rfl

variable {p : Param} {P : Machine (GridId p)} {t : GridId p} {L : Layout}
    {k x : ByteArray} {s : Thread} {i j : ℕ} {M N : Mem}

variable {b : Bool} {scalar : UInt64} {d q a : ℕ}

theorem loopBody (D : Device p P L k x)
    (h : Abs s (headPC b) (withinLoop b p L scalar i (d+1) q a))
    (ha : a < 2^64) (hq : q < 2^64) (hd : 2^(d+1) < 2^64) :
    ∃ z, Lane P t (ro 1) M N s z blank ∧ Abs z (headPC b+6)
      ((predReg b,again d)::withinLoop b p L scalar i d (q/2) (2*a+digit b q%2)) := by
  refine straight h (D.codeEq t) (D.window t) 6 [] _ (by cases b <;> rfl) ?_
  cases b
  · exact ⟨congrArg some (again_eq hd),congrArg some (deposit ha q),
      congrArg some (half hq),congrArg some (nextDegree hd),by live⟩
  · have step : insert64 (u a) (shrw 64 (u q) 1 &&& 1) 1 63 = u (2*a+q/2%2) := by
      rw [half hq,deposit ha (q/2)]
    exact ⟨congrArg some (again_eq hd),congrArg some step,
      congrArg some (half hq),congrArg some (nextDegree hd),by live⟩

theorem loop (D : Device p P L k x)
    (h : Abs s (headPC b) (withinLoop b p L scalar i (d+1) q a))
    (hq : q < 2^64) (bound : 2^(d+1)*(a+1) < 2^64) :
    ∃ z, Lane P t (ro 1) M N s z blank ∧ Abs z (headPC b+7)
      ((accum b,u (reverse (d+1) (digit b q) a))::reserve b p L scalar i) := by
  induction d generalizing s q a
  all_goals
    have ha := lt_of_le_of_lt (Nat.le_mul_of_pos_left (a+1) (by positivity)) bound
    have hd := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.succ_pos a)) bound
    obtain ⟨y,g,hy⟩ := loopBody (M := M) (N := N) (t := t) D h (by omega) hq hd
    have branchAt (b : Bool) :
        code[headPC b+6]? = some (some (predReg b,true),.bra (headPC b)) := by cases b <;> rfl
    rw [reverse]
  case zero =>
      obtain ⟨z,r,hz⟩ := fall (R := ro 1) (M := M) (N := N) hy (D.codeEq t)
        (branchAt b) (by cases b <;> rfl)
      refine ⟨z,g.before r,hz.sub (Live.sub ?_)⟩
      cases b <;> live
  case succ d ih =>
      have next : again (d+1) = 1 := by
        apply ite_eq_left
        exact lt_of_lt_of_le (by decide : 3 < (2:ℕ)^2)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
      obtain ⟨w,r,hw⟩ := taken (R := ro 1) (M := M) (N := N) hy (D.codeEq t)
        (branchAt b) (v := 1) (by rw [next];cases b <;> rfl) (by decide)
      have start : Abs w (headPC b)
          (withinLoop b p L scalar i (d+1) (q/2) (2*a+digit b q%2)) :=
        hw.sub (Live.sub (by cases b <;> live))
      rw [pow_succ,Nat.mul_assoc] at bound
      obtain ⟨z,e,hz⟩ := ih start (by omega) (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) bound)
      rw [show digit b q/2 = digit b (q/2) by cases b <;> rfl]
      exact ⟨z,g.before (r.before e),hz⟩

end SigabaNeo.Lattices.GPU.Automorphism

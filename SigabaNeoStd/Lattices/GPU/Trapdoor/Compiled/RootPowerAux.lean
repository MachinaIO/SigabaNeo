import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RootPowerWords

/-!
# The auxiliary power loop of the roots kernel

Lines 14 to 74 of `roots_kernel` compute the table entry modulo the auxiliary
prime by square and multiply. A zero exponent leaves through the branch at
line 16. Every other exponent runs the loop at line 19, which leaves through
the branch at line 43 once the shifted exponent is zero.

| lines | instructions |
| --- | --- |
| 14..18 | zero test, the result 1 and the base |
| 19..24 | low exponent bit and the branch around the product |
| 25..32 | product with the result and its remainder |
| 33..40 | square of the base and its remainder |
| 41..44 | exponent shift, exit test and the jump back |
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Roots
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Transform
variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {s : Thread} {ptr a b c : UInt64} {i k x y : ℕ}

namespace Aux

def loopRegs (ptr : UInt64) (i : ℕ) (a b c : UInt64) (x y k : ℕ) : SymRegs :=
  (15,u k)::(19,u x)::(20,u y)::kept ptr i a b c

private theorem first (h : Abs s 19 (loopRegs ptr i a b c x y k))
    (hc : (P.env t).code = roots_kernel.body) (hw : (P.env t).window = 0)
    (hk : k < 2^32) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z 24 ((25,if k%2 = 1 then 0 else 1)::loopRegs ptr i a b c x y k) := by
  obtain ⟨_,r₁,h₁⟩ := straight (R := R) (M := M) (N := N) h hc hw 1 []
    ((21,u (k%2))::loopRegs ptr i a b c x y k) rfl ⟨congrArg some (Subtract.bitval hk),by live⟩
  have hv : u (k%2) = 0 ∨ u (k%2) = 1 := by
    rcases Nat.mod_two_eq_zero_or_one k with he|he <;> rw [he] <;> decide
  obtain ⟨_,r₂,h₂⟩ := bitTest (R := R) (M := M) (N := N) (src := 21) h₁ hc rfl rfl hv
  obtain ⟨_,r₃,h₃⟩ := straight (R := R) (M := M) (N := N) h₂ hc hw 1 []
    ((23,0)::(22,u (k%2))::loopRegs ptr i a b c x y k) rfl (by live)
  obtain ⟨_,r₄,h₄⟩ := aluStep (R := R) (M := M) (N := N) (o := .xor 1)
    (args := [.reg 22,.reg 23]) (dst := 24) h₃ hc rfl rfl [(u (k%2)).toNat,0]
    (by simp [TState.val,h₃.2.2 22 (u (k%2)) rfl,h₃.2.2 23 0 rfl]) rfl (u (k%2))
    (by rcases hv with e|e <;> rw [e] <;> rfl)
  have hn : u (1-(u (k%2)).toNat % 2) = if k%2 = 1 then 0 else 1 := by
    rcases Nat.mod_two_eq_zero_or_one k with he|he <;> rw [he] <;> decide
  obtain ⟨z,r₅,h₅⟩ := straight (R := R) (M := M) (N := N) h₄ hc hw 1 []
    ((25,if k%2 = 1 then 0 else 1)::loopRegs ptr i a b c x y k) rfl
    ⟨congrArg some hn,by live⟩
  exact ⟨z,r₁.before (r₂.before (r₃.before (r₄.before r₅))),h₅⟩

private def update (x y k : ℕ) := if k%2 = 1 then x*y % 2^64 % 1811939329 else x

private theorem times (h : Abs s 19 (loopRegs ptr i a b c x y k))
    (hc : (P.env t).code = roots_kernel.body) (hw : (P.env t).window = 0)
    (hk : k < 2^32) (hx : x < 2^32) (hy : y < 2^32) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z 33 (loopRegs ptr i a b c (update x y k) y k) := by
  obtain ⟨_,r,h₁⟩ := first (R := R) (M := M) (N := N) h hc hw hk
  unfold update
  split
  · rename_i he
    rw [ite_eq_left he] at h₁
    obtain ⟨_,r₂,h₂⟩ := fall (R := R) (M := M) (N := N) h₁ hc
      (dest := 33) (p := 25) rfl rfl
    obtain ⟨z,r₃,h₃⟩ := straight (R := R) (M := M) (N := N) h₂ hc hw 8 []
      (loopRegs ptr i a b c (x*y%2^64%1811939329) y k) rfl
      ⟨rfl,congrArg some (mulRemAux hx hy),by live⟩
    exact ⟨z,r.before (r₂.before r₃),h₃⟩
  · rename_i he
    rw [ite_eq_right he] at h₁
    obtain ⟨z,r₂,h₂⟩ := taken (R := R) (M := M) (N := N) h₁ hc
      (dest := 33) (p := 25) (v := 1) rfl rfl (by decide)
    exact ⟨z,r.before r₂,h₂.sub (Live.sub (by live))⟩

private theorem square (h : Abs s 33 (loopRegs ptr i a b c x y k))
    (hc : (P.env t).code = roots_kernel.body) (hw : (P.env t).window = 0)
    (hk : k < 2^32) (hy : y < 2^32) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z 43 ((40,if k/2 = 0 then 1 else 0)::
        loopRegs ptr i a b c x (y*y%2^64%1811939329) (k/2)) := by
  have cmp :
      (if (shrw 32 (u k) 1).toNat % 2^32 = 0 then (1:UInt64) else 0) =
        if k/2 = 0 then 1 else 0 := by
    rw [Subtract.shift hk, toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (by omega : k/2 < 2^32)]
  exact straight h hc hw 10 [] ((40,if k/2 = 0 then 1 else 0)::
      loopRegs ptr i a b c x (y*y%2^64%1811939329) (k/2)) rfl
    ⟨congrArg some cmp,congrArg some (Subtract.shift hk),rfl,
      congrArg some (mulRemAux hy hy),by live⟩

theorem loop {n : ℕ} (h : Abs s 19 (loopRegs ptr i a b c x y k))
    (hc : (P.env t).code = roots_kernel.body) (hw : (P.env t).window = 0)
    (hk : k < 2^32) (hx : x < 2^32) (hy : y < 2^32) (hk0 : k ≠ 0) (hn : k < 2^n) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z 75 ((19,u (powerLoop 1811939329 n x y k))::kept ptr i a b c) := by
  induction n generalizing s x y k with
  | zero => simp only [pow_zero] at hn; omega
  | succ n ih =>
    obtain ⟨_,r₁,ha⟩ := times (R := R) (M := M) (N := N) h hc hw hk hx hy
    obtain ⟨_,r₂,hb⟩ := square (R := R) (M := M) (N := N) ha hc hw hk hy
    rw [powerLoop,ite_eq_right hk0]
    change ∃ z, _ ∧ Abs z 75 ((19,u (powerLoop 1811939329 n
      (update x y k) (y*y%2^64%1811939329) (k/2)))::kept ptr i a b c)
    by_cases he : k/2 = 0
    · rw [ite_eq_left he] at hb
      obtain ⟨z,r,hz⟩ := taken (R := R) (M := M) (N := N) hb hc
        (p := 40) (dest := 75) (v := 1) rfl rfl (by decide)
      refine ⟨_,r₁.before (r₂.before r),?_⟩
      rw [he]
      cases n <;> exact hz.sub (Live.sub (by live))
    · rw [ite_eq_right he] at hb
      obtain ⟨_,r₃,h₃⟩ := fall (R := R) (M := M) (N := N) hb hc
        (p := 40) (dest := 75) rfl rfl
      obtain ⟨_,r₄,h₄⟩ := branch (R := R) (M := M) (N := N) h₃ hc
        (g := none) (dest := 19) rfl rfl
      rw [pow_succ] at hn
      obtain ⟨z,r,hz⟩ := ih (x := update x y k) (y := y*y%2^64%1811939329) (k := k/2)
        (h₄.sub (Live.sub (by live))) (by omega) (by unfold update;split <;> omega)
        (by omega) he (by omega)
      exact ⟨_,r₁.before (r₂.before (r₃.before (r₄.before r))),hz⟩

/-- Lines 14 to 74: the auxiliary power of an arbitrary 32-bit exponent. -/
theorem power (h : Abs s 14 ((15,u k)::kept ptr i a b c))
    (hc : (P.env t).code = roots_kernel.body) (hw : (P.env t).window = 0)
    (hk : k < 2^32) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z 75 ((19,u (Transform.power 1811939329 1154101769 k))::kept ptr i a b c) := by
  have flag : (if (u k).toNat % 2^32 = 0 % 2^32 then (1:UInt64) else 0) =
      if k = 0 then 1 else 0 := by
    rw [toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt hk]
    rfl
  obtain ⟨_,r₁,h₁⟩ := straight (R := R) (M := M) (N := N) h hc hw 2 []
    ((18,if k = 0 then 1 else 0)::(19,1)::(15,u k)::kept ptr i a b c) rfl
    ⟨congrArg some flag,by live⟩
  by_cases hk0 : k = 0
  · rw [ite_eq_left hk0] at h₁
    obtain ⟨z,r,hz⟩ := taken (R := R) (M := M) (N := N) h₁ hc
      (p := 18) (dest := 75) (v := 1) rfl rfl (by decide)
    rw [hk0, zero]
    exact ⟨z,r₁.before r,hz.sub (Live.sub (by live))⟩
  · rw [ite_eq_right hk0] at h₁
    obtain ⟨_,r₂,h₂⟩ := fall (R := R) (M := M) (N := N) h₁ hc
      (p := 18) (dest := 75) rfl rfl
    obtain ⟨_,r₃,h₃⟩ := straight (R := R) (M := M) (N := N) h₂ hc hw 2 []
      (loopRegs ptr i a b c 1 1154101769 k) rfl (by live)
    obtain ⟨z,r,hz⟩ := loop (R := R) (M := M) (N := N) (n := 32) h₃ hc hw hk
      (by norm_num) (by norm_num) hk0 hk
    rw [result (by norm_num) (by norm_num) (by norm_num) hk] at hz
    exact ⟨z,r₁.before (r₂.before (r₃.before r)),hz⟩

end Aux
end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Roots

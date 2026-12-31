import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Bits

/-!
# Square and multiply over the exact PTX register values
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Subtract
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Transform
variable {seed : ℕ} {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {s : Thread} {pc : ℕ} {ρ : SymRegs}

theorem bitval {k : ℕ} (hk : k < 2^32) :
    low32 (u k &&& 1) = u (k%2) := by
  apply UInt64.toNat_inj.mp
  rw [low32_toNat, UInt64.toNat_and, toNat_ofNat_lt (by omega : k < 2^64),
    show (1:UInt64).toNat = 1 by rfl, Nat.and_one_is_mod,
    toNat_ofNat_lt (by omega : k%2 < 2^64)]
  omega

theorem shift {k : ℕ} (hk : k < 2^32) :
    shrw 32 (u k) 1 = u (k/2) := by
  rw [shrw,toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt hk,Nat.shiftRight_eq_div_pow]
  rfl

theorem mulRem {x y : ℕ} (hx : x < 2^32) (hy : y < 2^32) :
    modQ (u x * u y) = u (x*y % 2^64 % 2013265921) := by
  apply UInt64.toNat_inj.mp
  rw [modQ_eq, UInt64.toNat_mul,toNat_ofNat_lt (by omega : x < 2^64),
    toNat_ofNat_lt (by omega : y < 2^64),
    toNat_ofNat_lt (by omega : x*y % 2^64 % 2013265921 < 2^64)]

def loopRegs (ptr pos : UInt64) (x y k : ℕ) : SymRegs :=
  [(8,u k),(10,u x),(11,u y),(3,ptr),(7,pos)]

def exitRegs (ptr pos : UInt64) (x : ℕ) : SymRegs :=
  [(10,u x),(3,ptr),(7,pos)]

variable {ptr pos : UInt64} {k x y : ℕ}

private theorem first (h : Abs s 11 (loopRegs ptr pos x y k))
    (hc : (P.env t).code = (regular seed).body) (hw : (P.env t).window = 0)
    (hk : k < 2^32) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z 16 ((16,if k%2 = 1 then 0 else 1)::loopRegs ptr pos x y k) := by
  obtain ⟨a,r₁,h₁⟩ := straight (R := R) (M := M) (N := N) h hc hw 1 []
    ((12,u (k%2))::loopRegs ptr pos x y k) rfl ⟨congrArg some (bitval hk),by live⟩
  have hv : u (k%2) = 0 ∨ u (k%2) = 1 := by
    rcases Nat.mod_two_eq_zero_or_one k with he|he <;> rw [he] <;> decide
  obtain ⟨b,r₂,h₂⟩ := set_bit (R := R) (M := M) (N := N) h₁ hc rfl hv
  obtain ⟨c,r₃,h₃⟩ := straight (R := R) (M := M) (N := N) h₂ hc hw 1 []
    ((14,0)::(13,u (k%2))::loopRegs ptr pos x y k) rfl (by live)
  obtain ⟨d,r₄,h₄⟩ := xor_bit (R := R) (M := M) (N := N) h₃ hc rfl rfl hv
  have hn : u (1-(u (k%2)).toNat % 2) = if k%2 = 1 then 0 else 1 := by
    rcases Nat.mod_two_eq_zero_or_one k with he|he <;> rw [he] <;> decide
  obtain ⟨z,r₅,h₅⟩ := straight (R := R) (M := M) (N := N) h₄ hc hw 1 []
    ((16,if k%2 = 1 then 0 else 1)::loopRegs ptr pos x y k) rfl
    ⟨congrArg some hn,by live⟩
  exact ⟨z,r₁.before (r₂.before (r₃.before (r₄.before r₅))),h₅⟩

private def update (x y k : ℕ) := if k%2 = 1 then x*y % 2^64 % 2013265921 else x

private theorem times (h : Abs s 11 (loopRegs ptr pos x y k))
    (hc : (P.env t).code = (regular seed).body) (hw : (P.env t).window = 0)
    (hk : k < 2^32) (hx : x < 2^32) (hy : y < 2^32) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z 25 (loopRegs ptr pos (update x y k) y k) := by
  obtain ⟨a,r,h₁⟩ := first (R := R) (M := M) (N := N) h hc hw hk
  unfold update
  split
  · rename_i he
    rw [ite_eq_left he] at h₁
    obtain ⟨b,r₂,h₂⟩ := fall (R := R) (M := M) (N := N) h₁ hc
      (dest := 25) (p := 16) rfl rfl
    obtain ⟨z,r₃,h₃⟩ := straight (R := R) (M := M) (N := N) h₂ hc hw 8 []
      (loopRegs ptr pos (x*y%2^64%2013265921) y k) rfl
      ⟨rfl,congrArg some (mulRem hx hy),by live⟩
    exact ⟨z,r.before (r₂.before r₃),h₃⟩
  · rename_i he
    rw [ite_eq_right he] at h₁
    obtain ⟨z,r₂,h₂⟩ := taken (R := R) (M := M) (N := N) h₁ hc
      (dest := 25) (p := 16) (v := 1) rfl rfl (by decide)
    exact ⟨z,r.before r₂,h₂.sub (Live.sub (by live))⟩

private theorem square (h : Abs s 25 (loopRegs ptr pos x y k))
    (hc : (P.env t).code = (regular seed).body) (hw : (P.env t).window = 0)
    (hk : k < 2^32) (hy : y < 2^32) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z 35 ((31,if k/2 = 0 then 0 else 1)::
        loopRegs ptr pos x (y*y%2^64%2013265921) (k/2)) := by
  have cmp :
      (if (shrw 32 (u k) 1).toNat % 2^32 = 0 then (0:UInt64) else 1) =
        if k/2 = 0 then 0 else 1 := by
    rw [shift hk, toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (by omega : k/2 < 2^32)]
  exact straight h hc hw 10 [] ((31,if k/2 = 0 then 0 else 1)::
      loopRegs ptr pos x (y*y%2^64%2013265921) (k/2)) rfl
    ⟨congrArg some cmp,congrArg some (shift hk),rfl,congrArg some (mulRem hy hy),by live⟩

theorem loop {n : ℕ} (h : Abs s 11 (loopRegs ptr pos x y k))
    (hc : (P.env t).code = (regular seed).body) (hw : (P.env t).window = 0)
    (hk : k < 2^32) (hx : x < 2^32) (hy : y < 2^32) (hk0 : k ≠ 0) (hn : k < 2^n) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z 36 (exitRegs ptr pos (powerLoop 2013265921 n x y k)) := by
  induction n generalizing s x y k with
  | zero => simp only [pow_zero] at hn; omega
  | succ n ih =>
    obtain ⟨a,r₁,ha⟩ := times (R := R) (M := M) (N := N) h hc hw hk hx hy
    obtain ⟨b,r₂,hb⟩ := square (R := R) (M := M) (N := N) ha hc hw hk hy
    rw [powerLoop,ite_eq_right hk0]
    change ∃ z, _ ∧ Abs z 36 (exitRegs ptr pos (powerLoop 2013265921 n
      (update x y k) (y*y%2^64%2013265921) (k/2)))
    by_cases he : k/2 = 0
    · rw [ite_eq_left he] at hb
      obtain ⟨z,r,hz⟩ := fall (R := R) (M := M) (N := N) hb hc
        (p := 31) (dest := 11) rfl rfl
      refine ⟨_,r₁.before (r₂.before r),?_⟩
      rw [he]
      cases n <;> exact hz.sub (Live.sub (by live))
    · rw [ite_eq_right he] at hb
      obtain ⟨c,r₃,hc'⟩ := taken (R := R) (M := M) (N := N) hb hc
        (p := 31) (dest := 11) (v := 1) rfl rfl (by decide)
      rw [pow_succ] at hn
      obtain ⟨z,r,hz⟩ := ih (s := c) (x := update x y k) (y := y*y%2^64%2013265921) (k := k/2)
        (hc'.sub (Live.sub (by live))) (by omega) (by unfold update;split <;> omega)
        (by omega) he (by omega)
      exact ⟨_,r₁.before (r₂.before (r₃.before r)),hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Subtract

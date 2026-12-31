import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WideShift
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WidePrefix

/-!
# One complete quotient digit of all three division loops
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.WideDivision
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {s : Site} {w : Window} {ρ : SymRegs} {z : Thread}
  {d k a b c e f q x n : ℕ}

theorem shiftExact (code : (P.env t).code = s.code) (win : (P.env t).window = 0)
    (keep : ∀ r ∈ ρ, s.uses r.1 = false)
    (we : w.e = u e) (wf : w.f = u f) (he : e < 2^32) (hf : f < 2^32)
    (hq : q < 2^32) (hc : c < 2^32) (hr : x < 2^32)
    (h : Abs z (s.next true) (s.remRegs w (u q) (u c) (u x) 0 ++ ρ)) :
    ∃ y, Lane P t R M N z y blank ∧
      Abs y s.tail (s.afterShift w (u q) (w.f,w.e,u c,u x,1) ++ ρ) := by
  obtain ⟨m,l,hm⟩ := (s.zeroProduct w (u q) (u c) (u x)).run
    (R := R) (M := M) (N := N) code win keep h
  have zeros : products (u q) 0 = (0,0,0) := by
    have h := products_eq hq (by decide : 0 < 2^32)
    simp only [Nat.mul_zero,Nat.zero_mod,Nat.zero_div] at h
    exact h
  rw [zeros] at hm
  obtain ⟨n,ln,hn⟩ := s.shiftDigit (R := R) (M := M) (N := N) w (u q) (u c) (u x)
    code win keep hm
  have shift : shiftWords w.f w.e (u c) (u x) = (w.f,w.e,u c,u x,1) := by
    rw [wf,we,shift_eq hf he hc hr]
  rw [shift] at hn
  obtain ⟨y,ly,hy⟩ := taken (R := R) (M := M) (N := N) hn code s.skipBranch (v := 1)
    (by simp [Site.afterShift,look]) (by decide)
  exact ⟨y,l.before (ln.before ly),hy⟩

theorem endDigit (last : Bool) (code : (P.env t).code = s.code) (win : (P.env t).window = 0)
    (keep : ∀ r ∈ ρ, s.uses r.1 = false)
    (flag : s.again w = if last then 0 else 1) (v c r : UInt64)
    (h : Abs z s.tail (s.afterShift w v (w.f,w.e,c,r,1) ++ ρ)) :
    ∃ y, Lane P t R M N z y blank ∧
      Abs y (if last then s.finish+1 else s.start)
        ((if last then s.leave w v c r else s.initial (Site.advance w v) r c w.e) ++ ρ) := by
  obtain ⟨m,l,hm⟩ := (s.tickCount w v c r last).run (R := R) (M := M) (N := N)
    code win keep h
  have test : look (s.returning w v c r last ++ ρ) (s.pick 311 532 937) =
      some (if last then 0 else 1) := by simp [Site.returning,look,flag]
  have drop : ∀ {y : Thread} {pc : ℕ}, Abs y pc (s.returning w v c r last ++ ρ) →
      Abs y pc ((if last then s.leave w v c r else s.initial (Site.advance w v) r c w.e) ++ ρ) :=
    fun hy => hy.sub (append_live (by cases s <;> cases last <;> live)
      (by cases s <;> cases last <;> rfl) keep)
  cases last
  · obtain ⟨y,ly,hy⟩ := taken (R := R) (M := M) (N := N) hm code s.backBranch (v := 1)
      test (by decide)
    exact ⟨y,l.before ly,drop hy⟩
  · obtain ⟨y,ly,hy⟩ := fall (R := R) (M := M) (N := N) hm code s.backBranch test
    exact ⟨y,l.before ly,drop hy⟩

def window (d k n q e f : ℕ) : Window := ⟨u d,u k,u n,u q,u e,u f⟩

/-- The loop makes progress for every allowed divisor and for every
possible pair of correction decisions. -/
theorem digit (last : Bool) (code : (P.env t).code = s.code) (win : (P.env t).window = 0)
    (keep : ∀ r ∈ ρ, s.uses r.1 = false) (validDK : valid d k)
    (ha : a < d) (hb : b < 2^32) (hc : c < 2^32) (he : e < 2^32) (hf : f < 2^32)
    (hn : n ≤ 96) (flag : s.again (window d k n q e f) = if last then 0 else 1)
    (h : Abs z s.start (s.initial (window d k n q e f) (u a) (u b) (u c) ++ ρ)) :
    ∃ y, Lane P t R M N z y blank ∧
      Abs y (if last then s.finish+1 else s.start)
        ((if last then s.leave (window d k n q e f) (u (part d a b)) (u c) (u (rest d a b))
          else s.initial (window d k (n+32) (part d a b) f 0) (u (rest d a b)) (u c) (u e)) ++ ρ) := by
  let w := window d k n q e f
  obtain ⟨m,l,hm⟩ := proposeDigit (R := R) (M := M) (N := N)
    (w := w) code win keep rfl rfl validDK ha hb hc h
  obtain ⟨m',l',hm'⟩ := shiftExact (R := R) (M := M) (N := N) (w := w) code win keep
    rfl rfl he hf (part_lt ha hb) hc ((rest_lt (by omega : 0 < d) a b).trans (valid_lt validDK)) hm
  obtain ⟨y,ly,hy⟩ := endDigit (R := R) (M := M) (N := N) last code win keep flag _ _ _ hm'
  have small : n+32 < 2^32 := by omega
  have step : Site.advance w (u (part d a b)) = window d k (n+32) (part d a b) f 0 := by
    have add : Site.tick w = u (n+32) := by
      change low32 (UInt64.ofNat n + UInt64.ofNat 32) = _
      rw [← UInt64.ofNat_add,low32_ofNat small]
    unfold Site.advance
    rw [add]
    rfl
  change Abs y _ ((if last then _ else s.initial (Site.advance w _) _ _ _) ++ ρ) at hy
  rw [step] at hy
  exact ⟨y,l.before (l'.before ly),hy⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.WideDivision

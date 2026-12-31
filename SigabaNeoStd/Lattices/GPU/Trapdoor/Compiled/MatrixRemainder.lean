import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeRawMatrixMul
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixRemainderSteps

/-!
# Instructions 907 to 910 and 1370 to 1383 of raw_matrix_mul_kernel

The accumulator `x` arrives as two 64-bit words in registers 61 and 62, the prime in
register 41 and the loop counter 63 in register 56. A nonzero high word continues with
the wide division at instruction 911. A zero high word takes the narrow path at 1370:
the low word is already reduced, or it is reduced by a 32-bit or a 64-bit remainder.
Either way register 60 holds the residue on arrival at instruction 1274.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {s : Thread} {ρ : SymRegs} {p x : ℕ}

set_option hygiene false in
local macro "live" : tactic => `(tactic| repeat first | exact trivial | refine ⟨rfl,?_⟩)

/-- The narrow path from instruction 1370, with the accumulator in one word. -/
private theorem narrow (hc : (P.env t).code = raw_matrix_mul_kernel.body)
    (hw : (P.env t).window = 0) (p0 : 0 < p) (hp : p < 2^31) (hx : x < 2^64)
    (keep : ∀ r ∈ ρ, r.1 < 60)
    (h : Abs s 1370 ([(687,1),(686,0),(41,u p),(61,u x),(62,u 0),(56,63)] ++ ρ)) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z 1274 ((60,u (x%p))::([(41,u p),(61,u x),(62,u 0),(56,63)] ++ ρ)) := by
  have hp32 : p < 2^32 := hp.trans (by decide)
  have hp64 : p < 2^64 := hp.trans (by decide)
  have hpv : (u p).toNat = p := toNat_ofNat_lt hp64
  have hxv : (u x).toNat = x := toNat_ofNat_lt hx
  have hr : x % p < 2^32 := lt_trans (Nat.mod_lt _ p0) hp32
  obtain ⟨a,la,ha⟩ := steps (R := R) (M := M) (N := N) h hc hw 2
    [(60,u x),(1038,if (u x).toNat < (u p).toNat then 1 else 0),
      (687,1),(686,0),(41,u p),(61,u x),(62,u 0),(56,63)] rfl rfl
  rw [hxv,hpv] at ha
  by_cases lt : x < p
  · rw [ite_eq_left lt] at ha
    obtain ⟨z,lz,hz⟩ := taken (R := R) (M := M) (N := N) ha hc (dest := 1274) (v := 1)
      rfl rfl (by decide)
    refine ⟨z,la.before lz,?_⟩
    rw [Nat.mod_eq_of_lt lt]
    exact hz.sub (reframe (B := [(60,u x),(41,u p),(61,u x),(62,u 0),(56,63)])
      (by live) rfl keep)
  rw [ite_eq_right lt] at ha
  obtain ⟨b,lb,hb⟩ := fall (R := R) (M := M) (N := N) ha hc (dest := 1274) rfl rfl
  obtain ⟨c,lc,hc'⟩ := steps (R := R) (M := M) (N := N) hb hc hw 3
    [(1041,if (u x ||| u p) &&& u 18446744069414584320 = 0 then 1 else 0),
      (1040,(u x ||| u p) &&& u 18446744069414584320),(1039,u x ||| u p),
      (60,u x),(1038,0),(687,1),(686,0),(41,u p),(61,u x),(62,u 0),(56,63)] rfl rfl
  by_cases small : x < 2^32
  · rw [ite_eq_left ((wide_flag hx hp32).mpr small)] at hc'
    obtain ⟨d,ld,hd⟩ := taken (R := R) (M := M) (N := N) hc' hc (dest := 1379) (v := 1)
      rfl rfl (by decide)
    obtain ⟨e,le,he⟩ := steps (R := R) (M := M) (N := N) hd hc hw 2
      [(1043,low32 (u x)),(1042,low32 (u p)),(1041,1),
        (1040,(u x ||| u p) &&& u 18446744069414584320),(1039,u x ||| u p),
        (60,u x),(1038,0),(687,1),(686,0),(41,u p),(61,u x),(62,u 0),(56,63)] rfl rfl
    rw [low32_ofNat small,low32_ofNat hp32] at he
    obtain ⟨f,lf,hf⟩ := opStep (R := R) (M := M) (N := N) he hc hw
      (o := .rem 32 false) (dst := 1044) (as := [.reg 1043,.reg 1042]) rfl [u x,u p] rfl rfl
      (show (if (u p).toNat % 2^32 = 0 then _ else none) = none from
        ite_eq_right (by rw [hpv,Nat.mod_eq_of_lt hp32]; omega))
      (u (x%p)) (by
        show (u x).toNat % 2^32 % ((u p).toNat % 2^32) = (u (x%p)).toNat
        rw [hxv,hpv,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt hp32,
          toNat_ofNat_lt (hr.trans (by decide))])
    obtain ⟨g,lg,hg⟩ := steps (R := R) (M := M) (N := N) hf hc hw 1
      [(60,low32 (u (x%p))),(1044,u (x%p)),(1043,u x),(1042,u p),(1041,1),
        (1040,(u x ||| u p) &&& u 18446744069414584320),(1039,u x ||| u p),
        (60,u x),(1038,0),(687,1),(686,0),(41,u p),(61,u x),(62,u 0),(56,63)] rfl rfl
    rw [low32_ofNat hr] at hg
    obtain ⟨z,lz,hz⟩ := branch (R := R) (M := M) (N := N) hg hc (dest := 1274) (g := none)
      rfl rfl
    refine ⟨z,la.before (lb.before (lc.before (ld.before (le.before (lf.before
      (lg.before lz)))))),?_⟩
    exact hz.sub (reframe (B := [(60,u (x%p)),(41,u p),(61,u x),(62,u 0),(56,63)])
      (by live) rfl keep)
  · rw [ite_eq_right (fun e => small ((wide_flag hx hp32).mp e))] at hc'
    obtain ⟨d,ld,hd⟩ := fall (R := R) (M := M) (N := N) hc' hc (dest := 1379) rfl rfl
    obtain ⟨f,lf,hf⟩ := opStep (R := R) (M := M) (N := N) hd hc hw
      (o := .rem 64 false) (dst := 60) (as := [.reg 61,.reg 41]) rfl [u x,u p] rfl rfl
      (show (if (u p).toNat % 2^64 = 0 then _ else none) = none from
        ite_eq_right (by rw [hpv,Nat.mod_eq_of_lt hp64]; omega))
      (u (x%p)) (by
        show (u x).toNat % 2^64 % ((u p).toNat % 2^64) = (u (x%p)).toNat
        rw [hxv,hpv,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hp64,
          toNat_ofNat_lt (hr.trans (by decide))])
    obtain ⟨z,lz,hz⟩ := branch (R := R) (M := M) (N := N) hf hc (dest := 1274) (g := none)
      rfl rfl
    refine ⟨z,la.before (lb.before (lc.before (ld.before (lf.before lz)))),?_⟩
    exact hz.sub (reframe (B := [(60,u (x%p)),(41,u p),(61,u x),(62,u 0),(56,63)])
      (by live) rfl keep)

/-- The dispatch of the reduction, keeping its input registers. A high word sends the
accumulator to the wide division unchanged. Otherwise register 60 receives the residue
modulo `p` on arrival at instruction 1274. -/
theorem enterFrame (hc : (P.env t).code = raw_matrix_mul_kernel.body)
    (hw : (P.env t).window = 0) (p0 : 0 < p) (hp : p < 2^31) (hx : x < 2^100)
    (keep : ∀ r ∈ ρ, r.1 < 60)
    (h : Abs s 907 ([(41,u p),(61,u (x%2^64)),(62,u (x/2^64)),(56,63)] ++ ρ)) :
    ∃ z, Lane P t R M N s z blank ∧
      if 2^64 ≤ x then
        Abs z 911 ([(41,u p),(61,u (x%2^64)),(62,u (x/2^64)),(56,63)] ++ ρ)
      else
        Abs z 1274
          ((60,u (x%p))::([(41,u p),(61,u (x%2^64)),(62,u (x/2^64)),(56,63)] ++ ρ)) := by
  obtain ⟨a,la,ha⟩ := steps (R := R) (M := M) (N := N) h hc hw 1
    [(686,0),(41,u p),(61,u (x%2^64)),(62,u (x/2^64)),(56,63)] rfl rfl
  obtain ⟨b,lb,hb⟩ := fall (R := R) (M := M) (N := N) ha hc (dest := 1274) rfl rfl
  obtain ⟨c,lc,hc'⟩ := steps (R := R) (M := M) (N := N) hb hc hw 1
    [(687,if u (x/2^64) = 0 then 1 else 0),(686,0),
      (41,u p),(61,u (x%2^64)),(62,u (x/2^64)),(56,63)] rfl rfl
  by_cases big : 2^64 ≤ x
  · have ne : u (x/2^64) ≠ 0 := by
      intro e
      have v : (u (x/2^64)).toNat = 0 := congrArg UInt64.toNat e
      rw [toNat_ofNat_lt (by omega)] at v
      omega
    rw [ite_eq_right ne] at hc'
    obtain ⟨z,lz,hz⟩ := fall (R := R) (M := M) (N := N) hc' hc (dest := 1370) rfl rfl
    refine ⟨z,la.before (lb.before (lc.before lz)),?_⟩
    rw [ite_eq_left big]
    exact hz.sub (reframe (B := [(41,u p),(61,u (x%2^64)),(62,u (x/2^64)),(56,63)])
      (by live) rfl keep)
  · have small : x < 2^64 := by omega
    have e1 : x % 2^64 = x := Nat.mod_eq_of_lt small
    have e2 : x / 2^64 = 0 := Nat.div_eq_of_lt small
    rw [e1,e2] at hc'
    rw [show (if u 0 = 0 then (1 : UInt64) else 0) = 1 from rfl] at hc'
    obtain ⟨d,ld,hd⟩ := taken (R := R) (M := M) (N := N) hc' hc (dest := 1370) (v := 1)
      rfl rfl (by decide)
    obtain ⟨z,lz,hz⟩ := narrow (R := R) (M := M) (N := N) hc hw p0 hp small keep hd
    refine ⟨z,la.before (lb.before (lc.before (ld.before lz))),?_⟩
    rw [ite_eq_right big,e1,e2]
    exact hz

/-- The dispatch of the reduction in its short form. The frame may list registers 41
and 56 again only with the values the dispatch reads. -/
theorem enter (hc : (P.env t).code = raw_matrix_mul_kernel.body)
    (hw : (P.env t).window = 0) (p0 : 0 < p) (hp : p < 2^31) (hx : x < 2^100)
    (keep : ∀ r ∈ ρ, r.1 < 60)
    (prime : ∀ v, look ρ 41 = some v → v = u p)
    (count : ∀ v, look ρ 56 = some v → v = 63)
    (h : Abs s 907 ([(41,u p),(61,u (x%2^64)),(62,u (x/2^64)),(56,63)] ++ ρ)) :
    ∃ z, Lane P t R M N s z blank ∧
      if 2^64 ≤ x then Abs z 911 ([(41,u p),(61,u (x%2^64)),(62,u (x/2^64))] ++ ρ)
      else Abs z 1274 ((60,u (x%p))::ρ) := by
  obtain ⟨z,lz,hz⟩ := enterFrame (R := R) (M := M) (N := N) hc hw p0 hp hx keep h
  refine ⟨z,lz,?_⟩
  by_cases big : 2^64 ≤ x
  · rw [ite_eq_left big] at hz ⊢
    refine hz.sub (forget (D := [(41,u p),(61,u (x%2^64)),(62,u (x/2^64))])
      (B := [(56,63)]) ?_)
    intro r w hb v hv
    have m := Roots.look_mem hb
    simp at m
    obtain ⟨rfl,rfl⟩ := m
    exact count v hv
  · rw [ite_eq_right big] at hz ⊢
    refine hz.sub (forget (D := [(60,u (x%p))])
      (B := [(41,u p),(61,u (x%2^64)),(62,u (x/2^64)),(56,63)]) ?_)
    intro r w hb v hv
    have lt : r < 60 := keep (r,v) (Roots.look_mem hv)
    have m := Roots.look_mem hb
    simp at m
    rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact prime v hv
    · omega
    · omega
    · exact count v hv

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product

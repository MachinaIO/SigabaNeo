import PE.Impl.ExpLUT.Asymptotic.EncRun
import PE.Impl.ExpLUT.Asymptotic.FamilyPolynomial
import PE.Impl.ExpLUT.Prog.SetupConf
import PE.Impl.ExpLUT.Prog.EncSamplerTime
import SigabaNeoStd.Machines.Prog.FrameFamilyCost

/-! Polynomial execution bounds for the three coefficient streams of ExpLUT encryption. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic

open Cslib SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.XProg
open Prog AdvancedEncryption.RingBTVW.Prog

set_option maxHeartbeats 700000

structure PolyBound (B : ℕ → Bnd) : Prop where
  threshold : PolynomiallyBounded (fun n => (B n).S₀)
  append : PolynomiallyBounded (fun n => (B n).a)
  scratch : PolynomiallyBounded (fun n => (B n).s)
  clock {x S : ℕ → ℕ} : PolynomiallyBounded x → PolynomiallyBounded S →
    PolynomiallyBounded (fun n => (B n).T (x n) (S n))

private theorem PolyBound.seq {B C : ℕ → Bnd} (hb : PolyBound B) (hc : PolyBound C) :
    PolyBound (fun n => (B n).seq (C n)) :=
  ⟨hb.threshold.max hc.threshold,hb.append.add hc.append,hb.scratch.add hc.scratch,
   fun hx hs => (hb.clock hx hs).add (hc.clock (hx.add hb.append) (hs.add hb.scratch))⟩

private theorem PolyBound.branch {B C : ℕ → Bnd} (hb : PolyBound B) (hc : PolyBound C) :
    PolyBound (fun n => (B n).ite (C n)) :=
  ⟨hb.threshold.max hc.threshold,hb.append.max hc.append,hb.scratch.max hc.scratch,
   fun hx hs => ((hb.clock hx hs).max (hc.clock hx hs)).add (.const 1)⟩

theorem PolyBound.count {B : ℕ → Bnd} (hb : PolyBound B) {r : ℕ → ℕ}
    (hr : PolynomiallyBounded r) : PolyBound (fun n => (B n).count (r n)) := by
  refine ⟨hb.threshold.max hr,hr.mul hb.append,hr.mul hb.scratch,?_⟩
  intro x S hx hs
  have ha := hb.append
  have hg := hb.scratch
  have ht := hb.clock (hx.add (hr.mul ha)) (hs.add (hr.mul hg))
  change PolynomiallyBounded (fun n => XProg.countT _ _ _ _ _ _)
  unfold XProg.countT
  exp_poly

private theorem primitive (a s : ℕ) : PolyBound (fun _ => Bnd.prim a s) := by
  refine ⟨.const _,.const _,.const _,?_⟩
  intro x S hx hS
  change PolynomiallyBounded (fun n => tBit (x n) (S n))
  unfold tBit
  fun_prop

private theorem PolyBound.repeat {B : ℕ → Bnd} (hb : PolyBound B) :
    ∀ k, PolyBound (fun n => (B n).rep k)
  | 0 => primitive 0 0
  | k+1 => hb.seq (hb.repeat k)

private theorem word : ∀ k, PolyBound (fun _ => bWord k)
  | 0 => primitive 0 0
  | k+1 => (primitive 1 0).seq (word k)

private theorem chain {K : ℕ → ℕ} (hk : PolynomiallyBounded K) (L : ℕ) :
    ∀ f, PolyBound (fun n => bChain (K n) L f)
  | 0 => (primitive 0 0).seq ((word L).seq ((primitive 1 0).count (hk.tsub (fun _ => L))))
  | f+1 => (chain hk L 0).branch ((primitive 0 0).seq (chain hk L f))

theorem coefficient_coin (a s : ℕ) :
    PolyBound (fun _ => (⟨1,a,s,tCoin,mono_tCoin⟩ : Bnd)) := by
  refine ⟨.const _,.const _,.const _,?_⟩
  intro x S hx hS
  change PolynomiallyBounded (fun n => tCoin (x n) (S n))
  unfold tCoin
  fun_prop

private theorem cbd {K : ℕ → ℕ} (hk : PolynomiallyBounded K) (η L : ℕ) :
    PolyBound (fun n => bCbd η L (K n)) := by
  have step := ((primitive 0 1).branch (primitive 0 0)).seq (primitive 0 0)
  have down := ((primitive 0 0).branch (primitive 0 0)).seq (primitive 0 0)
  exact ((coefficient_coin 0 1).repeat _).seq (((primitive 0 1).repeat _).seq ((step.repeat _).seq
    ((down.repeat _).seq (chain hk L _))))

theorem flooded {K e : ℕ → ℕ} (hk : PolynomiallyBounded K) (he : PolynomiallyBounded e) :
    PolyBound (fun n => bEntF (K n) (e n)) :=
  ((coefficient_coin 1 0).count (.mono_of_le he (fun _ => min_le_left ..))).seq
    ((primitive 1 0).count (hk.tsub e))

@[fun_prop] theorem polynomial_small_count : PolynomiallyBounded (fun n => nEncSmall (dims n)) := by
  simp only [nEncSmall, BCol, Wb, Jh, Col, Encode.Enum.length_prod, len_sum, Prog.len_fin]
  have hb : PolynomiallyBounded (fun n => (dims n).b) := PolynomiallyBounded.const 22
  exp_poly

@[fun_prop] theorem polynomial_flood_count : PolynomiallyBounded (fun n => nFl (dims n)) := by
  simp only [nFl, Dig, Col, Pos, Encode.Enum.length_prod, Prog.len_fin]
  have hb : PolynomiallyBounded (fun n => (dims n).b) := PolynomiallyBounded.const 22
  exp_poly

private theorem enc_bound : PolyBound (fun n => encCoinsBound (dims n) 16 6 (floodBits n)) := by
  have he : PolynomiallyBounded floodBits := (PolynomiallyBounded.const 400).mul (PolynomiallyBounded.id.add (.const 1))
  exact
    ((cbd polynomial_modulusBits 16 6).count (polynomial_small_count.mul polynomial_degree)).seq
      (((flooded polynomial_modulusBits he).count (polynomial_flood_count.mul polynomial_degree)).seq
        ((cbd polynomial_modulusBits 16 6).count polynomial_degree))

private noncomputable def PolyBound.program {B : ℕ → Bnd} {p : ℕ → XProg 7} (Bok : PolyBound B)
    (ok : ∀ n, ATBb (p n) (B n)) : FamilyRun p := by
  intro m hm
  let s n := max (m n) (B n).S₀
  have hs : PolynomiallyBounded s := hm.max Bok.threshold
  refine ⟨_,_,Bok.clock hs hs,hs.add (Bok.append.max Bok.scratch),?_⟩
  intro n l hl
  have h := ok n (s n) (s n) (le_max_right ..)
  have hin : l ≤ shp 0 (s n) (s n) := fun i => by
    simpa [shp] using (hl i).trans (show m n ≤ s n from le_max_left ..)
  refine ⟨(XProg.timeBoundT_mono _ hin).trans h.1,fun i => ((XProg.lenBoundT_mono _ hin i).trans (h.2 i)).trans ?_⟩
  simp only [shp]
  split <;> exact Nat.add_le_add_left (by first | apply le_max_left | apply le_max_right) _

noncomputable def polynomial_encryption_sampler : FamilyRun (fun n => encCoinsP (dims n) 16 6 (floodBits n)) :=
  enc_bound.program (fun n => atbb_encCoinsP (dims n) 16 6 (floodBits n))

end AdvancedEncryption.ExpLUT.Asymptotic

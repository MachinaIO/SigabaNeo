import PE.Impl.ExpLUT.Asymptotic.EncFieldDegrees
import PE.Impl.ExpLUT.Asymptotic.SamplerCost

/-! Degree of the tape budget after sampling all encryption coefficients. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic

open SigabaNeo SigabaNeo.Tape Cslib
open Prog AdvancedEncryption.RingBTVW.Prog

private structure Span (B : ℕ → Bnd) (d : ℕ) : Prop where
  threshold : PolyCost (fun n => (B n).S₀) d
  append : PolyCost (fun n => (B n).a) d
  scratch : PolyCost (fun n => (B n).s) d

attribute [local irreducible] PolyCost

private theorem fixed (B : Bnd) : Span (fun _ => B) 0 :=
  ⟨.const _,.const _,.const _⟩

private theorem Span.seq {B C : ℕ → Bnd} {a b} (h : Span B a) (k : Span C b) :
    Span (fun n => (B n).seq (C n)) (max a b) :=
  ⟨h.threshold.max k.threshold,h.append.add k.append,h.scratch.add k.scratch⟩

private theorem Span.branch {B C : ℕ → Bnd} {a b} (h : Span B a) (k : Span C b) :
    Span (fun n => (B n).ite (C n)) (max a b) :=
  ⟨h.threshold.max k.threshold,h.append.max k.append,h.scratch.max k.scratch⟩

private theorem Span.count {B : ℕ → Bnd} {r : ℕ → ℕ} {a b} (h : Span B a) (k : PolyCost r b) :
    Span (fun n => (B n).count (r n)) (b+a) :=
  ⟨(h.threshold.max k).weaken (max_le (by omega) (by omega)),k.mul h.append,k.mul h.scratch⟩

private theorem chain_span (K : ℕ → ℕ) (hk : PolyCost K 1) (L : ℕ) :
    ∀ f, Span (fun n => bChain (K n) L f) 1
  | 0 => (fixed _).seq ((fixed (bWord L)).seq ((fixed (Bnd.prim 1 0)).count (hk.sub (fun _ => L))))
  | f+1 => (chain_span K hk L 0).branch ((fixed _).seq (chain_span K hk L f))

private theorem cbd_span (K : ℕ → ℕ) (hk : PolyCost K 1) (η L : ℕ) :
    Span (fun n => bCbd η L (K n)) 1 :=
  (fixed _).seq ((fixed _).seq ((fixed _).seq ((fixed _).seq (chain_span K hk L _))))

private theorem sample_span : Span (fun n => encCoinsBound (dims n) 16 6 (floodBits n)) 6 := by
  have hk : PolyCost (fun n => (dims n).K) 1 := by
    unfold PolyCost
    exact ⟨65536,fun n => by simp [dims,modulusBits]⟩
  have hn : PolyCost (fun n => (dims n).N) 2 := by
    unfold PolyCost
    exact ⟨2^24,ring_degree_upper⟩
  have cbd := cbd_span _ hk 16 6
  have fl : Span (fun n => bEntF (dims n).K (floodBits n)) 1 :=
    ((fixed bCoin).count (hk.mono (fun _ => min_le_right ..))).seq
      ((fixed (Bnd.prim 1 0)).count (hk.sub floodBits))
  exact (cbd.count small_count_degree).seq ((fl.count flood_count_degree).seq (cbd.count hn))

theorem sampler_output_degree {m : ℕ → ℕ} (h : PolyCost m 6) (hm : PolynomiallyBounded m) :
    PolyCost (polynomial_encryption_sampler m hm).output 6 :=
  (h.max sample_span.threshold).add (sample_span.append.max sample_span.scratch)

end AdvancedEncryption.ExpLUT.Asymptotic

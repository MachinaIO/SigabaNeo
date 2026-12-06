import PE.Impl.ExpLUT.Asymptotic.RedLayout
import PE.Impl.ExpLUT.Prog.RedPubPDc
import PE.Impl.ExpLUT.Prog.RedChalDc

/-! Time, output and table size of the public-key and challenge handlers. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic

open Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.XProg
open Prog

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

private theorem poly_sum {ι : Type} (l : List ι) {f : ι → ℕ → ℕ} (hf : ∀ i, PolynomiallyBounded (f i)) :
    PolynomiallyBounded (fun n => (l.map (fun i => f i n)).sum) := by
  induction l with
  | nil => exact PolynomiallyBounded.const 0
  | cons i l ih => exact (hf i).add ih

theorem polynomial_public_base (r : ℕ) : PolynomiallyBounded (fun n => RedPubP.tmBase (dims n) r) := by
  have hb : PolynomiallyBounded (fun n => (dims n).b) := PolynomiallyBounded.const 22
  unfold RedPubP.tmBase
  split
  case h_2 => exact polynomial_enc_public
  all_goals (try simp only [RedPubP.pnE_bcol, Jh, Wb, Col, Dig, RedPubP.pnE_prod, RedPubP.pnE_fin, RedPubP.pnE_pos16]) <;> exp_poly

theorem polynomial_challenge_base (r : ℕ) : PolynomiallyBounded (fun n => RedChal.tmBase (dims n) r) := by
  have hb : PolynomiallyBounded (fun n => (dims n).b) := PolynomiallyBounded.const 22
  have hr : PolynomiallyBounded (fun n => (circParamsD (dims n)).rows) := polynomial_rows
  unfold RedChal.tmBase
  split <;> (try simp only [FixedEnc.len, RedChal.nE, BCol, Wb, Jh, Col, Pos, Dig, len_sum,
    Enum.length_prod, Prog.len_fin]) <;> exp_poly

def templateCap (D : Dims) (f : ℕ → ℕ) (a b : ℕ) :=
  1 + 2*D.N + D.K + D.N*D.K + a + b + ((List.range 200).map f).sum

private theorem cap_template (D : Dims) (f : ℕ → ℕ) (a b : ℕ) (r : Fin 200) : f r.val ≤ templateCap D f a b := by
  have h := List.le_sum_of_mem (List.mem_map_of_mem (f := f) (List.mem_range.mpr r.isLt))
  unfold templateCap; omega

theorem polynomial_cap {f : ℕ → ℕ → ℕ} {a b : ℕ → ℕ} (h : ∀ r, PolynomiallyBounded (fun n => f n r))
    (ha : PolynomiallyBounded a) (hb : PolynomiallyBounded b) :
    PolynomiallyBounded (fun n => templateCap (dims n) (f n) (a n) (b n)) := by
  have hs := poly_sum (List.range 200) h
  unfold templateCap
  exp_poly

theorem pub_cap (D : Dims) (a b : ℕ) (r : Fin 200) :
    RedPubP.tm D r ≤ templateCap D (RedPubP.tmBase D) a b := by
  unfold RedPubP.tm
  split
  · unfold templateCap; omega
  split
  · have := RedPubP.pκD_lt D (r.val-80); unfold templateCap; omega
  · exact cap_template ..

theorem chal_cap (D : Dims) (a b : ℕ) (r : Fin 200) :
    RedChal.tm D r ≤ templateCap D (RedChal.tmBase D) a b := by
  unfold RedChal.tm
  split
  · have := RedChal.κD_lt D (r.val-48); unfold templateCap; omega
  split
  · unfold templateCap; omega
  · exact cap_template ..



private theorem public_bounds (D : Dims) (a b : ℕ) :
    let M := templateCap D (RedPubP.tmBase D) a b
    (∀ i, lenBoundT (RedPubP.pubP D) (io2 a b 0) i ≤ M) ∧
      timeBoundT (RedPubP.pubP D) (io2 a b 0) ≤
        210*((2*M+1)*(4*M+12)) + (478+241*D.b)*
          (M^5*(2*M+4+RedPubP.pIB M M)*6) + 300*(2*M+3) := by
  let M := templateCap D (RedPubP.tmBase D) a b
  have caps : D.N*D.K ≤ M ∧ D.K ≤ M ∧ D.N ≤ M ∧ 1 ≤ M ∧ a ≤ M ∧ b ≤ M := by dsimp [M,templateCap]; omega
  obtain ⟨hnk,hk,hn,h1,ha,hb⟩ := caps
  have ht : ∀ r, RedPubP.tm D r ≤ RedPubP.pBf M M M r := fun r => by
    simpa only [RedPubP.pBf,ite_self] using pub_cap D a b r
  have h := RedPubP.bounds_pubP D hnk hk hn le_rfl le_rfl h1 ha hb ht hnk
  refine ⟨?_,h.2⟩
  intro i
  have hh := h.1 i
  have hr : RedPubP.tm D RedPubP.rOut ⊔ M ≤ M := max_le (pub_cap D a b _) le_rfl
  refine hh.trans ?_
  simp only [io2_apply]; split_ifs <;> omega

theorem reduction_public_resources {a b : ℕ → ℕ} (ha : PolynomiallyBounded a) (hb : PolynomiallyBounded b) :
    PolynomiallyBounded (fun n => timeBoundT (RedPubP.pubP (dims n)) (io2 (a n) (b n) 0)) ∧
    PolynomiallyBounded (fun n => lenBoundT (RedPubP.pubP (dims n)) (io2 (a n) (b n) 0) 0) := by
  have hc := polynomial_cap polynomial_public_base ha hb
  refine ⟨?_,hc.mono_of_le (fun n => (public_bounds (dims n) (a n) (b n)).1 0)⟩
  apply PolynomiallyBounded.mono_of_le _ (fun n => (public_bounds (dims n) (a n) (b n)).2)
  simp only [show ∀ n, (dims n).b=22 from fun _ => rfl,RedPubP.pIB]
  exp_poly

theorem reduction_public_workspace {a b : ℕ → ℕ} (ha : PolynomiallyBounded a) (hb : PolynomiallyBounded b) :
    ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ n i, lenBoundT (RedPubP.pubP (dims n)) (io2 (a n) (b n) 0) i ≤ s n :=
  ⟨_,polynomial_cap polynomial_public_base ha hb,fun n => (public_bounds (dims n) (a n) (b n)).1⟩

theorem reduction_public_states : PolynomiallyBounded (fun n => (RedPubP.pubP (dims n)).size) := by
  let m n := templateCap (dims n) (RedPubP.tmBase (dims n)) 0 0
  have hm : PolynomiallyBounded m := polynomial_cap polynomial_public_base (.const 0) (.const 0)
  apply PolynomiallyBounded.mono_of_le _ (fun n => RedPubP.size_pubP (dims n) (m n) ?_ ?_ ?_ ?_)
  · simp only [show ∀ n, (dims n).b = 22 from fun _ => rfl]; exp_poly
  · exact lt_of_le_of_lt (by dsimp [m,templateCap]; omega) (Nat.lt_two_pow_self (n := m n))
  · exact lt_of_le_of_lt (by dsimp [m,templateCap]; omega) (Nat.lt_two_pow_self (n := m n))
  · exact lt_of_le_of_lt (by dsimp [m,templateCap]; omega) (Nat.lt_two_pow_self (n := m n))
  · exact fun r => (pub_cap _ 0 0 r).trans_lt Nat.lt_two_pow_self

private theorem challenge_bounds (D : Dims) (a b : ℕ) :
    let M := templateCap D (RedChal.tmBase D) a b
    (∀ i, lenBoundT (RedChal.chalP D) (io2 a b 0) i ≤ M) ∧
      timeBoundT (RedChal.chalP D) (io2 a b 0) ≤
        210*((2*M+1)*(4*M+12)) + (1205+16*D.b)*
          (M^2*(2*M+4+RedChal.IB M M)*3) + 300*(2*M+3) := by
  let M := templateCap D (RedChal.tmBase D) a b
  have caps : D.N*D.K ≤ M ∧ D.K ≤ M ∧ D.N ≤ M ∧ 1 ≤ M ∧ a ≤ M ∧ b ≤ M := by dsimp [M,templateCap]; omega
  obtain ⟨hnk,hk,hn,h1,ha,hb⟩ := caps
  have ht : ∀ r, RedChal.tm D r ≤ RedChal.Bf M M M r := fun r => by
    simpa only [RedChal.Bf,ite_self] using chal_cap D a b r
  have h := RedChal.bounds_chalP D hnk hk hn le_rfl le_rfl h1 ha hb ht hnk
  refine ⟨?_,h.2⟩
  intro i
  apply (h.1 i).trans
  simp only [io2_apply]; split_ifs <;> omega

theorem reduction_challenge_resources {a b : ℕ → ℕ} (ha : PolynomiallyBounded a) (hb : PolynomiallyBounded b) :
    PolynomiallyBounded (fun n => timeBoundT (RedChal.chalP (dims n)) (io2 (a n) (b n) 0)) ∧
    PolynomiallyBounded (fun n => lenBoundT (RedChal.chalP (dims n)) (io2 (a n) (b n) 0) 0) := by
  have hc := polynomial_cap polynomial_challenge_base ha hb
  refine ⟨?_,hc.mono_of_le (fun n => (challenge_bounds (dims n) (a n) (b n)).1 0)⟩
  apply PolynomiallyBounded.mono_of_le _ (fun n => (challenge_bounds (dims n) (a n) (b n)).2)
  simp only [show ∀ n, (dims n).b=22 from fun _ => rfl,RedChal.IB]
  exp_poly

theorem reduction_challenge_workspace {a b : ℕ → ℕ} (ha : PolynomiallyBounded a) (hb : PolynomiallyBounded b) :
    ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ n i, lenBoundT (RedChal.chalP (dims n)) (io2 (a n) (b n) 0) i ≤ s n :=
  ⟨_,polynomial_cap polynomial_challenge_base ha hb,fun n => (challenge_bounds (dims n) (a n) (b n)).1⟩

theorem reduction_challenge_states : PolynomiallyBounded (fun n => (RedChal.chalP (dims n)).size) := by
  let m n := templateCap (dims n) (RedChal.tmBase (dims n)) 0 0
  have hm : PolynomiallyBounded m := polynomial_cap polynomial_challenge_base (.const 0) (.const 0)
  apply PolynomiallyBounded.mono_of_le _ (fun n => RedChal.size_chalP (dims n) (m n) ?_ ?_ ?_ ?_)
  · simp only [show ∀ n, (dims n).b = 22 from fun _ => rfl]; exp_poly
  · exact lt_of_le_of_lt (by dsimp [m,templateCap]; omega) (Nat.lt_two_pow_self (n := m n))
  · exact lt_of_le_of_lt (by dsimp [m,templateCap]; omega) (Nat.lt_two_pow_self (n := m n))
  · exact lt_of_le_of_lt (by dsimp [m,templateCap]; omega) (Nat.lt_two_pow_self (n := m n))
  · exact fun r => (chal_cap _ 0 0 r).trans_lt Nat.lt_two_pow_self

end AdvancedEncryption.ExpLUT.Asymptotic

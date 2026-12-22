import PE.ExpLUT.Practical.PackedRing.Safety
import PE.ExpLUT.Practical.PackedRing.Flat

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
def correct (m s : ℕ) := cut m (s-approx m s*m)

theorem correct_rep (hm : Valid m) (ha : a < 2^64) : Rep m (correct m a) (a:ZMod m) := by
  obtain ⟨hl,hu⟩ := approx_spec hm ha
  have h := reduced hm (show a-approx m a*m < 2*m by omega)
  rw [Nat.cast_sub hl,Nat.cast_mul,ZMod.natCast_self,mul_zero,sub_zero] at h
  exact h

def raw {k : ℕ} (x y : Fin k → ℕ) := ∑ j, x j * y j
def dotWord (m : ℕ) {k : ℕ} (x y : Fin k → ℕ) := correct m (raw x y)

theorem sum_bounds {x y : Fin k → ℕ} (hm : Valid m) (hx : ∀ j, x j < m) (hy : ∀ j, y j < m)
    (s : Finset (Fin k)) : ∑ j ∈ s, x j * y j ≤ k * 2^48 := by
  calc
    _ ≤ ∑ _j ∈ s, (2^48:ℕ) := Finset.sum_le_sum (fun j _ => (pair_words hm (hx j) (hy j)).2.2.2.2.le)
    _ = s.card * 2^48 := by simp
    _ ≤ k * 2^48 := Nat.mul_le_mul_right _ (by simpa using Finset.card_le_univ s)

theorem dot_bounds {x y : Fin k → ℕ} (hm : Valid m) (hx : ∀ j, x j < m) (hy : ∀ j, y j < m)
    (hk : k ≤ 295) : raw x y < 2^57 ∧
    (k ≤ 30 → ∀ v < m, raw x y + v < 2^53) := by
  have := sum_bounds hm hx hy Finset.univ
  have := limits hm
  unfold raw
  constructor
  · omega
  · intros;omega

theorem dot_rep {x y : Fin k → ℕ} {A B : Fin k → ZMod m} (hm : Valid m)
    (hx : ∀ j, Rep m (x j) (A j)) (hy : ∀ j, Rep m (y j) (B j)) (hk : k ≤ 295) :
    Rep m (dotWord m x y) (∑ j, A j * B j) := by
  have h := (dot_bounds hm (fun j => (hx j).fit) (fun j => (hy j).fit) hk).1
  have he := correct_rep hm (show raw x y < 2^64 by omega)
  refine ⟨he.fit,he.eq.trans ?_⟩
  rw [raw,Nat.cast_sum]
  exact Finset.sum_congr rfl (fun j _ => by rw [Nat.cast_mul,(hx j).eq,(hy j).eq])

theorem batch_rep {x y : Fin k → ℕ} {A B : Fin k → ZMod m} {v : ZMod m} (hm : Valid m)
    (hx : ∀ j, Rep m (x j) (A j)) (hy : ∀ j, Rep m (y j) (B j)) (ha : Rep m a v) (hk : k ≤ 30) :
    Rep m (correct m (raw x y + a)) ((∑ j, A j * B j) + v) := by
  have h := (dot_bounds hm (fun j => (hx j).fit) (fun j => (hy j).fit) (by omega)).2 hk _ ha.fit
  have he := correct_rep hm (show raw x y + a < 2^64 by omega)
  refine ⟨he.fit,he.eq.trans ?_⟩
  rw [Nat.cast_add,ha.eq,raw,Nat.cast_sum]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => by rw [Nat.cast_mul,(hx j).eq,(hy j).eq])

def dot {k : ℕ} (x y : Fin k → Buffer) : Buffer := fun m i =>
  dotWord m (fun j => x j m i) (fun j => y j m i)
def batch {k : ℕ} (x y : Fin k → Buffer) (v : Buffer) : Buffer := fun m i =>
  correct m (raw (fun j => x j m i) (fun j => y j m i) + v m i)

theorem ntt_sum (z : ZMod m) (A : Fin k → PolyM m) (i : ℕ) :
    nttAt z (∑ j, A j) i = ∑ j, nttAt z (A j) i := by
  simp only [nttAt,Finset.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem ntt_dot (hm : Valid m) (f : ZMod n →+* ZMod m) (A B : Fin k → PolyM n) (i : ℕ) :
    nttAt (psi m:ZMod m) (f ∘ ∑ j, negacyclicMul (A j) (B j)) i =
    ∑ j, nttAt (psi m:ZMod m) (f ∘ A j) i * nttAt (psi m:ZMod m) (f ∘ B j) i := by
  have he : (f ∘ ∑ j, negacyclicMul (A j) (B j)) =
      ∑ j, negacyclicMul (f ∘ A j) (f ∘ B j) := by
    simp only [←map_negacyclicMul]
    funext j
    simp only [Function.comp_apply,Finset.sum_apply,map_sum]
  rw [he,ntt_sum]
  exact Finset.sum_congr rfl (fun _ _ => ntt_mul hm _ _ _)

variable {big : Bool} {x y : Fin k → Buffer} {A B : Fin k → Model big}
theorem Spectrum.dot (hx : ∀ j, Spectrum big (x j) (A j)) (hy : ∀ j, Spectrum big (y j) (B j))
    (hk : k ≤ 295) : Spectrum big (PackedRing.dot x y) (∑ j, negacyclicMul (A j) (B j)) := by
  intro m hm i
  rw [ntt_dot (valid hm)]
  exact dot_rep (valid hm) (fun j => hx j _ hm i) (fun j => hy j _ hm i) hk

theorem Spectrum.batchDot {v : Buffer} {C : Model big}
    (hx : ∀ j, Spectrum big (x j) (A j)) (hy : ∀ j, Spectrum big (y j) (B j))
    (hv : Spectrum big v C) (hk : k ≤ 30) :
    Spectrum big (PackedRing.batch x y v) ((∑ j, negacyclicMul (A j) (B j)) + C) := by
  intro m hm i
  have he (D : Model big) : nttAt (psi m:ZMod m) (cast big hm ∘ (D+C)) i =
      nttAt (psi m:ZMod m) (cast big hm ∘ D) i + nttAt (psi m:ZMod m) (cast big hm ∘ C) i := by
    simp only [nttAt,Function.comp_apply,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
  rw [he,ntt_dot (valid hm)]
  exact batch_rep (valid hm) (fun j => hx j _ hm i) (fun j => hy j _ hm i) (hv _ hm i) hk

def autoIndex (e : ℕ) := 1 + 256*(e &&& 255)

theorem auto_index (e : ℕ) : autoIndex e = Compact.group calendar e ∧
    Odd (autoIndex e) ∧ autoIndex e < 2*N := by
  rw [autoIndex,show e &&& 255 = e%256 from Nat.and_two_pow_sub_one_eq_mod e 8]
  refine ⟨?_,⟨128*(e%256),by omega⟩,by unfold N;omega⟩
  change 1+256*(e%256)=257^e%65536
  induction e with
  | zero => rfl
  | succ e ih => rw [pow_succ,Nat.mul_mod,← ih];omega

theorem Spectrum.autoDot (hx : ∀ j, Spectrum big (x j) (A j)) (hy : ∀ j, Spectrum big (y j) (B j))
    (hk : k ≤ 295) (e : ℕ) : Spectrum big (PackedRing.dot (permute (autoIndex e) ∘ x) y)
      (∑ j, negacyclicMul (autCoeffs N (Compact.group calendar e) (A j)) (B j)) := by
  rw [← (auto_index e).1]
  exact Spectrum.dot (fun j => (hx j).aut (auto_index e).2.1) hy hk

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing

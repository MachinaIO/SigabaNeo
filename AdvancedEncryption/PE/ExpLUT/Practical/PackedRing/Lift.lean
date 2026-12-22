import PE.ExpLUT.Practical.PackedRing.Drop

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
variable {l : List ℕ} {v : Vec} {z : ℤ}

theorem lift_fold (hl : Supported l) (hp : l.Pairwise (Precedes false)) (hv : Represents l v z)
    (hm : Valid m) (he : ∀ t ∈ l, t ≠ m) (ha : v m < m) :
    let r := drops false v l m
    r < m ∧ (r : ZMod m) * (l.prod:ZMod m) =
      (Dc.nearest l.prod z : ZMod m)*l.prod + (v m : ZMod m) - z := by
  rw [← Dc.nearest_fold l (fun t ht => odd (hl t ht))]
  induction l generalizing z v with
  | nil => simp [drops,ha]
  | cons t l ih =>
    obtain ⟨ht,hp⟩ := List.pairwise_cons.mp hp
    have hb := hv t (by simp)
    have hf := hl t (by simp)
    have hc := he t (by simp)
    have hh := peel_rep (p := false) (v := v) hf hm hc (show Rep m (v m) (v m) from ⟨ha,rfl⟩) hb
    have hres : (peel false v t m:ZMod m) * t =
        (v m : ZMod m) - z + t * (Dc.nearest t z : ZMod m) := by
      rw [hh.eq,mul_assoc,mul_comm ((t:ZMod m)⁻¹),
        ZMod.coe_mul_inv_eq_one t (coprime hf hm hc),mul_one,Dc.centered_eq (odd hf)]
      push_cast;ring
    obtain ⟨hu,hv'⟩ := ih (z := Dc.nearest t z) (v := peel false v t)
      (fun u hu => hl _ (by simp [hu])) hp
      (fun u hu => peel_nearest hf (hl _ (by simp [hu])) (ht u hu) (hv _ (by simp [hu])) hb)
      (fun u hu => he _ (by simp [hu])) hh.fit
    simp only [drops,List.foldl_cons,List.prod_cons,Nat.cast_mul] at hu hv' ⊢
    refine ⟨hu,?_⟩
    rw [mul_comm (t:ZMod m),← mul_assoc,hv',sub_mul,add_mul,hres]
    ring

def prefixProd (m : ℕ) (l : List ℕ) := l.foldl (fun w t => w*t%m) 1
def negQ (m : ℕ) := m - prefixProd m calendar.qPrimes

theorem prefix_rep (hm : Valid m) (l : List ℕ) :
    Rep m (prefixProd m l) (l.prod : ZMod m) := by
  have hh (w : ℕ) (hw : w < m) :
      Rep m (l.foldl (fun z t => z*t%m) w) ((w:ZMod m)*l.prod) := by
    induction l generalizing w with
    | nil => simp only [List.prod_nil,List.foldl_nil,Nat.cast_one,mul_one];exact ⟨hw,rfl⟩
    | cons t l ih =>
      have he := ih _ (Nat.mod_lt (w*t) (pos hm))
      rw [ZMod.natCast_mod,Nat.cast_mul,mul_assoc] at he
      rw [List.prod_cons,Nat.cast_mul]
      exact he
  simpa only [prefixProd,Nat.cast_one,one_mul] using hh 1 (prime hm).one_lt

theorem prod_coprime (hl : Supported l) (hm : Valid m) (he : ∀ t ∈ l, t ≠ m) :
    l.prod.Coprime m := by
  induction l with
  | nil => simp
  | cons t l ih =>
    rw [List.prod_cons]
    exact (coprime (hl _ (by simp)) hm (he _ (by simp))).mul_left
      (ih (fun u h => hl u (by simp [h])) (fun u h => he u (by simp [h])))

theorem cross_ne (hp : m ∈ calendar.pPrimes) (t) (ht : t ∈ calendar.qPrimes) : t ≠ m :=
  (split_lt t ht m hp).ne'

theorem neg_rep (hp : m ∈ calendar.pPrimes) : Rep m (negQ m) (-(calendar.q:ZMod m)) := by
  have hm := p_valid hp
  let : Fact m.Prime := ⟨prime hm⟩
  have he := prefix_rep hm calendar.qPrimes
  have hh : prefixProd m calendar.qPrimes ≠ 0 := by
    intro hz
    have hc := prod_coprime (l := calendar.qPrimes) (fun _ h => q_valid h) hm (cross_ne hp)
    have ht := ZMod.coe_mul_inv_eq_one _ hc
    rw [← he.eq,hz,Nat.cast_zero,zero_mul] at ht
    exact zero_ne_one ht
  refine ⟨Nat.sub_lt (pos hm) (by omega),?_⟩
  rw [negQ,Nat.cast_sub he.fit.le,ZMod.natCast_self,he.eq,zero_sub]
  rfl

def liftAux (v : Vec) (m : ℕ) :=
  mul64 m (drops false v calendar.qPrimes m) (negQ m)

theorem q_pair : calendar.qPrimes.Pairwise (Precedes false) :=
  by change calendar.qPrimes.Pairwise (· ≠ ·);decide +kernel

theorem lift_aux (hp : m ∈ calendar.pPrimes) (hv : Represents calendar.qPrimes v z)
    (hz : 2*|z| < (calendar.q:ℤ)) (h0 : v m = 0) :
    Rep m (liftAux v m) (z:ZMod m) := by
  have hm := p_valid hp
  obtain ⟨hu,he⟩ := lift_fold (fun _ h => q_valid h) q_pair hv hm (cross_ne hp)
    (by rw [h0];exact pos hm)
  have hh : Dc.nearest calendar.qPrimes.prod z = 0 :=
    Dc.nearest_unique odd_q _ _ (by rw [mul_zero,sub_zero];exact hz)
  rw [hh,h0,Int.cast_zero,zero_mul,Nat.cast_zero,zero_add,zero_sub] at he
  have hr := (show Rep m (drops false v calendar.qPrimes m) ↑(drops false v calendar.qPrimes m)
    from ⟨hu,rfl⟩).wide (neg_rep hp) hm
  rw [mul_neg,Params.q,he,neg_neg] at hr
  exact hr

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing

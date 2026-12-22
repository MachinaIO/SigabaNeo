import PE.ExpLUT.Practical.PackedRing.Switch
import PE.ExpLUT.Practical.PackedRing.Rectangle

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
variable {x y z : Buffer} {v : Model false} {A B : Model true}

/-- The low q half receives the correction. The p half is never written. -/
def encDelta (even : Bool) (z y x : Buffer) : Buffer := fun m i =>
  if m ∈ calendar.qPrimes then
    let a := mul64 m (x m i) (aux m)
    minus m (z m i) (if even then mul64 m (y m i) a else a)
  else z m i

def deltaRef (even : Bool) (A B : Model true) (t : IP) :=
  A - (if even then negacyclicMul B (scale t) else scale t)

theorem enc_delta {t : IP} (even : Bool) (hz : Spectrum true z A) (hy : Spectrum true y B)
    (hx : Spectrum false x (fun i => (t i:ZMod (modulus false)))) :
    Spectrum true (encDelta even z y x) (deltaRef even A B t) := by
  let delta := if even then multiply y (scaled x) else scaled x
  have hd : Spectrum true delta (if even then negacyclicMul B (scale t) else scale t) := by
    unfold delta;split
    · exact hy.mul hx.scaled
    · exact hx.scaled
  have hf := hz.sub hd
  intro m hm i
  have hv := hf m hm i
  have h := valid hm
  have he : encDelta even z y x m i = sub z delta m i := by
    rw [encDelta,sub]
    split
    · rename_i hq
      have hs : scaled x m i = mul64 m (x m i) (aux m) := by rw [scaled,ite_eq_left hq]
      refine congrArg (minus m (z m i)) ?_
      unfold delta
      split
      · rw [multiply,slotMul,← hs]
        have hh := (hy _ hm i).fit
        have hg := (hx.scaled _ hm i).fit
        have := limits h
        rw [mul64_eq h (by omega) hg,mul32_eq h (by omega) hg]
      · exact hs.symm
    · rename_i hq
      have hp := (List.mem_append.mp h).resolve_left hq
      have he : delta m i = 0 := by
        unfold delta;split
        · exact (scaled_right (x := x) (y := y) hp i).2
        · exact (scaled_right (x := x) (y := y) hp i).1
      rw [he,minus,Nat.sub_zero,cut,ite_eq_left (by omega),Nat.add_sub_cancel]
  rw [he];exact hv

theorem delta_digit (even : Bool) (hz : Spectrum true z A) (hy : Spectrum true y B)
    (hx : Enc false x v) (hd : d < 30) :
    Spectrum true (encDelta even z y (ntt (digits x d)))
      (deltaRef even A B (Compact.digit calendar d v)) :=
  enc_delta even hz hy (hx.digits hd).forward

theorem low_half {p : ℕ} (ht : t < 15) (hi : i < N) :
    let a := offset false p t i
    2*(a/P)*P+a%P = offset true p t i ∧ a%P = t*N+i ∧
    offset true p (t+15) i = offset true p t i + P ∧
    tower true t = tower false t ∧ tower true (t+15) ∈ calendar.pPrimes := by
  have h : ∀ t ∈ List.range 15, tower true t = tower false t ∧ tower true (t+15) ∈ calendar.pPrimes :=
    by decide +kernel
  refine ⟨?_,?_,?_,h t (List.mem_range.mpr ht)⟩ <;>
    simp only [offset,width,Bool.false_eq_true,ite_false,ite_true,N,P] at * <;> omega

theorem companion_index {pkg col k : ℕ} (ha : pkg < 32) (hj : col < 60) (hk : k < 60) :
    let a := Compact.offset calendar pkg col (k/2) (k%2)
    a = (pkg*60+col)*60+k ∧ a < companions calendar ∧
    a/2/calendar.tau/60 = pkg ∧ a/2/calendar.tau%60 = col ∧
    a/2%calendar.tau = k/2 ∧ a%2 = k%2 := by
  simp only [Compact.offset,show calendar.tau=30 by rfl,show companions calendar = 115200 by rfl]
  omega

theorem message_half (hm : m ∈ calendar.qPrimes) :
    Rep m ((m+1)/2) (cast false hm (((calendar.q+1)/2:ℕ):ZMod (modulus false))) := by
  have hu := limits (q_valid hm)
  rw [map_natCast]
  refine ⟨by omega,?_⟩
  have he (n : ℕ) (hn : Odd n) : 2*((n+1)/2) = n+1 := by obtain ⟨k,hk⟩ := hn;omega
  have hc : (2:ℕ).Coprime m := Nat.coprime_two_left.mpr (odd (q_valid hm))
  have hl (n : ℕ) (hn : Odd n) (hd : m ∣ n) :
      (((n+1)/2:ℕ):ZMod m) = (2:ZMod m)⁻¹ := by
    have h₀ := ZMod.coe_mul_inv_eq_one 2 hc
    have h₁ : (2:ZMod m) * (((n+1)/2:ℕ):ZMod m) = 1 := by
      rw [← Nat.cast_ofNat,← Nat.cast_mul,he n hn,Nat.cast_add,Nat.cast_one,
        (ZMod.natCast_eq_zero_iff _ _).mpr hd,zero_add]
    rw [← one_mul (((n+1)/2:ℕ):ZMod m),← h₀]
    push_cast
    rw [mul_comm (2:ZMod m),mul_assoc,h₁,mul_one]
  rw [hl m (odd (q_valid hm)) (dvd_refl m),hl calendar.q odd_q (q_dvd hm)]

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing

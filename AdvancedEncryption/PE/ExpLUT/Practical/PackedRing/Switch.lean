import PE.ExpLUT.Practical.PackedRing.Stream
import PE.ExpLUT.Practical.PackedRing.Sign
import PE.ExpLUT.Practical.PackedRing.Convolution

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
/-- Switching widths. At a q-tower the first half of a big spectrum
projects its coefficients modulo that tower. At a p-tower a p-scaled
correction vanishes. -/
def projectQ (A : Model true) : Model false :=
  fun i => (A i).valMinAbs

def scale (v : IP) : Model true :=
  fun i => (calendar.p:ZMod (modulus true))*(v i:ZMod (modulus true))

def aux (m : ℕ) := prefixProd m calendar.pPrimes
def scaled (x : Buffer) : Buffer :=
  fun m i => if m ∈ calendar.qPrimes then mul64 m (x m i) (aux m) else 0

theorem aux_rep (hm : Valid m) : Rep m (aux m) (calendar.p : ZMod m) :=
  prefix_rep hm _

theorem cast_secret (hm : m ∈ calendar.qPrimes) (A : Model true) :
    cast false hm ∘ projectQ A = cast true (q_valid hm) ∘ A := by
  funext i
  exact (show cast false hm ((A i).valMinAbs:ZMod (modulus false)) = _ from
    (map_intCast _ _).trans (rep_cast (big_dvd (q_valid hm)) _ (ZMod.coe_valMinAbs _)).symm)

theorem Spectrum.secret {x : Buffer} {A : Compact.Big calendar} (hx : Spectrum true x A) :
    Spectrum false x (Compact.secret calendar A) := by
  intro m hm
  change Slots m (x m) (cast false hm ∘ projectQ A)
  rw [cast_secret hm A]
  exact hx _ (q_valid hm)

theorem cast_scaled (hm : m ∈ towers true) (v : IP) (i : Fin N) :
    (cast true hm ∘ scale v) i = (v i:ZMod m)*calendar.p := by
  change cast true hm ((calendar.p:ZMod (modulus true))*(v i:ZMod (modulus true))) = _
  rw [map_mul,map_natCast,map_intCast,mul_comm]

theorem ntt_scale (hm : m ∈ towers true) (v : IP) (i : ℕ) :
    nttAt (psi m:ZMod m) (cast true hm ∘ scale v) i =
    nttAt (psi m:ZMod m) (fun j => (v j:ZMod m)) i * calendar.p := by
  simp only [nttAt,cast_scaled,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => mul_right_comm ..)

theorem Spectrum.scaled {x : Buffer} {v : IP}
    (hx : Spectrum false x (fun i => (v i:ZMod (modulus false)))) :
    Spectrum true (PackedRing.scaled x) (scale v) := by
  intro m hm i
  rw [PackedRing.scaled,ntt_scale hm]
  split
  · rename_i h
    have he := hx m h i
    have hu : (cast false h ∘ fun i => (v i:ZMod (modulus false))) = (fun i => (v i:ZMod m)) :=
      funext fun _ => map_intCast ..
    rw [hu] at he
    exact he.wide (aux_rep (valid hm)) (valid hm)
  · rename_i h
    have hp := (List.mem_append.mp (valid hm)).resolve_left h
    have hh : m ∣ calendar.p := List.dvd_prod hp
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hh,mul_zero]
    exact ⟨pos (valid hm),Nat.cast_zero⟩

theorem scaled_right {x y : Buffer} (hm : m ∈ calendar.pPrimes) (i : ℕ) :
    scaled x m i = 0 ∧ multiply y (scaled x) m i = 0 := by
  have h := outside hm
  rw [scaled,ite_eq_right h,multiply,slotMul,scaled,ite_eq_right h]
  simp [mul32,shoup,factor,approx,wrapSub,cut,not_le.mpr (pos (p_valid hm))]

def adjustQ (z x : Buffer) : Buffer :=
  fun m i => if m ∈ calendar.qPrimes then plus m (z m i) (mul64 m (x m i) (aux m)) else z m i

theorem setup_embed {x z : Buffer} {v : Model false} {A : Model true}
    (hx : Spectrum false x v) (hz : Spectrum true z A) :
    Spectrum true (adjustQ z x)
      (A + fun i => (calendar.p:ZMod (modulus true))*((v i).val:ZMod (modulus true))) := by
  let : NeZero (modulus false) := q_zero
  let u : IP := fun i => (v i).val
  have h' : Spectrum false x (fun i => (u i:ZMod (modulus false))) := by
    have e : (fun i : Fin N => (u i:ZMod (modulus false))) = v := by
      funext i;dsimp only [u];rw [Int.cast_natCast,ZMod.natCast_zmod_val]
    rw [e];exact hx
  have hh := hz.add h'.scaled
  have hu : scale u = (fun i => (calendar.p:ZMod (modulus true))*((v i).val:ZMod (modulus true))) := by
    funext i
    simp only [scale,u,Int.cast_natCast]
  rw [hu] at hh
  intro m hm i
  have he := hh m hm i
  by_cases h : m ∈ calendar.qPrimes
  · rw [adjustQ,ite_eq_left h]
    rw [add,scaled,ite_eq_left h] at he
    exact he
  · rw [adjustQ,ite_eq_right h]
    rw [add,scaled,ite_eq_right h,plus,add_zero,cut,ite_eq_right
      (not_le.mpr (hz m hm i).fit)] at he
    exact he

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing

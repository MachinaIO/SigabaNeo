import ExpLUT.Arithmetic

namespace ExpLUT
open Lachesis
def nearest (d : Nat) (z : Int) := (z + (d : Int)/2)/d

private theorem nearest_eq {z : Int} {r d : Nat} (hd : Odd d)
    (hr : (r : Int) = z % d) :
    nearest d z * d = z - r + (if d/2 < r then (d : Int) else 0) := by
  have hp : (0 : Int) < d := by exact_mod_cast hd.pos
  have h := Int.emod_add_mul_ediv z d
  have hr' := Int.emod_lt_of_pos z hp
  have hm : nearest d z = ((r : Int) + d/2)/d + z/d := by
    unfold nearest
    rw [← Int.add_mul_ediv_left _ _ hp.ne']
    congr 1
    omega
  rw [hm, add_mul, mul_comm (z / ↑d)]
  obtain ⟨k,hk⟩ := hd
  split
  · have hu : ((r : Int) + d/2)/d = 1 := by
      have he := Int.add_mul_ediv_right ((r : Int) + d/2 - d) 1 hp.ne'
      rw [Int.ediv_eq_zero_of_lt (by omega : (0:Int) ≤ (r : Int) + d/2 - d)
        (show (r:Int) + d/2 - d < d by omega)] at he
      simpa using he
    rw [hu, one_mul]
    omega
  · rw [Int.ediv_eq_zero_of_lt (by omega : (0:Int) ≤ (r : Int) + d/2)
        (show (r:Int) + d/2 < d by omega), zero_mul]
    omega

private theorem rem_eq {x q : Nat} (hx : x < B) (hq : q < B) :
    rem64 x q = x%q := by
  change x%B % (q%B) = _
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hq]

theorem dc_eq (x r d q w : Nat) (z : Int)
    (hx : x < q) (hq : 2*q < B) (hd : Odd d) (hb : d < B)
    (hxz : (x : Int) ≡ z [ZMOD (q : Int)]) (hr : (r : Int) = z % d)
    (hw : w < q) (hinv : d*w ≡ 1 [MOD q]) :
    shoup (dcInput x r d q) w (w*B/q) q = (nearest d z % q).toNat := by
  have hp : 0 < q := by omega
  have hq' : q < B := by omega
  have hr' : r < B := by
    have := Int.emod_lt_of_pos z (show (0:Int) < d by exact_mod_cast hd.pos)
    omega
  let u := x+q-r%q
  let v := if d/2 < r then d%q else 0
  have hv : v < q := by unfold v; split; exact Nat.mod_lt _ hp; exact hp
  have hu : u%q < q := Nat.mod_lt _ hp
  have he : dcInput x r d q = (u%q + v)%q := by
    have hs : shr d 1 = d/2 := by
      change (d%B) >>> 1 = d/2
      rw [Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hb]
    rw [dcInput, rem_eq hr' hq', rem_eq hb hq', diff_eq hx (Nat.mod_lt _ hp) hq,
      select, hs, Nat.mod_eq_of_lt (show d/2 < B by omega), Nat.mod_eq_of_lt hr']
    change red ((u%q+v)%B) q = _
    rw [Nat.mod_eq_of_lt (by omega), reduce hq (by omega)]
  have hu' : (u%q + r : Nat) ≡ x [MOD q] := by
    have hl : r%q < q := Nat.mod_lt _ hp
    apply ((Nat.mod_modEq u q).add (Nat.mod_modEq r q).symm).trans
    rw [show u+r%q = x+q by unfold u; omega]
    exact Nat.add_mod_right x q
  have hu'' : ((u%q : Nat) : Int) ≡ z-r [ZMOD (q : Int)] := by
    have h := Int.natCast_modEq_iff.mpr hu'
    rw [Nat.cast_add] at h
    apply (Int.ModEq.refl (r:Int)).add_right_cancel
    rw [sub_add_cancel]
    exact h.trans hxz
  have hv' : (v : Int) ≡ (if d/2 < r then (d:Int) else 0) [ZMOD (q:Int)] := by
    unfold v
    split
    · exact Int.natCast_modEq_iff.mpr (Nat.mod_modEq d q)
    · simp
  have hi := Int.natCast_modEq_iff.mpr hinv
  rw [Nat.cast_mul, Nat.cast_one] at hi
  have hm := (hu''.add hv').mul_right (w:Int)
  rw [← nearest_eq hd hr, mul_assoc] at hm
  have hm' := hm.trans (hi.mul_left (nearest d z))
  rw [mul_one] at hm'
  have ha : (u%q+v)%q*w%q = (nearest d z % q).toNat := by
    rw [Nat.mod_mul_mod]
    have h := congrArg Int.toNat (show _ % (q:Int) = _ % (q:Int) from hm')
    simpa only [← Nat.cast_add, ← Nat.cast_mul, ← Int.natCast_emod, Int.toNat_natCast] using h
  rw [he, shoup_eq (Nat.mod_lt _ hp) hw hq, ha]

#print axioms dc_eq

theorem dc_step (p x r d q w : Nat) (z : Int)
    (hx : x < q) (hq : 2*q < B) (hd : Odd d) (hb : d < B)
    (hxz : (x : Int) ≡ z [ZMOD (q : Int)]) (hr : (r : Int) = z % d)
    (hw : w < q) (hinv : d*w ≡ 1 [MOD q]) :
    Refines dcBody (params [p,x,r,d,q,w,w*B/q] ++
      [output p (nearest d z % q).toNat]) := by
  have hq' : q < B := by omega
  have h := dc_trace p x r d q w (w*B/q) (by rw [Nat.mod_eq_of_lt hq']; omega)
  rw [dc_eq x r d q w z hx hq hd hb hxz hr hw hinv] at h
  exact h

#print axioms dc_step
end ExpLUT

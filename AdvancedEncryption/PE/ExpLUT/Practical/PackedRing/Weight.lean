import PE.ExpLUT.Practical.PackedRing.Lift

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
abbrev Tower := Fin calendar.qPrimes.length
def primeAt (i : Tower) := calendar.qPrimes.get i
def sourceTower (d : ℕ) (hd : d < 30) : Tower := ⟨d/2,by change d/2 < 15;omega⟩

def initWeight (d m : ℕ) :=
  if m = calendar.qPrimes[d/2]?.getD 1 then power m 4096 (d%2) else 0

def extend (v : Vec) : Vec := fun m => if m ∈ calendar.qPrimes then v m else liftAux v m

def weight (d : ℕ) := extend (initWeight d)
def scalar (d : ℕ) := (crtWeight calendar d : ZMod calendar.q).valMinAbs

theorem weight_proj (hm : m ∈ calendar.qPrimes) (hd : d < 30) :
    Rep m (initWeight d m) (scalar d : ZMod m) := by
  let i := sourceTower d hd
  let j : Fin calendar.digitsPerLimb := ⟨d%2,by change d%2<2;omega⟩
  have he : Compact.position calendar i j = d := by
    change d%2 + 2*(d/2) = d;omega
  have hi := List.get_mem calendar.qPrimes i
  have hg : calendar.qPrimes[d/2]?.getD 1 = calendar.qPrimes.get i := by
    rw [List.getElem?_eq_getElem (show d/2 < calendar.qPrimes.length from i.isLt)];rfl
  let f := ZMod.castHom (q_dvd hm) (ZMod m)
  have hs : (scalar d : ZMod m) = f ↑(crtWeight calendar d) := by
    rw [scalar,← map_intCast f,ZMod.coe_valMinAbs]
  have hw := Compact.weight_eq (p := calendar) i j
  rw [he] at hw
  rw [initWeight,hg,hs,hw,map_mul,map_pow,map_natCast]
  rw [show f (Compact.idempotent calendar (calendar.qPrimes.get i)) =
    (if m = calendar.qPrimes.get i then 1 else 0) from Compact.project calendar_algOK.2.1 hm hi]
  split
  · rw [one_mul]
    exact power_rep (q_valid hm) 4096 (a := d%2) (by omega)
  · rw [zero_mul];exact ⟨pos (q_valid hm),Nat.cast_zero⟩

theorem small_center (x : ZMod calendar.q) : 2*|x.valMinAbs| < (calendar.q:ℤ) := by
  let : NeZero calendar.q := ⟨odd_q.pos.ne'⟩
  have h := x.natAbs_valMinAbs_le
  obtain ⟨t,ht⟩ := odd_q
  rw [← Int.natCast_natAbs]
  omega

theorem outside (hp : m ∈ calendar.pPrimes) : m ∉ calendar.qPrimes :=
  fun h => (split_lt m h m hp).false

theorem extend_rep {v : Vec} {z : ℤ} (hv : Represents calendar.qPrimes v z)
    (hz : 2*|z| < (calendar.q:ℤ)) (hh : ∀ m ∈ calendar.pPrimes, v m = 0) :
    Represents basis (extend v) z := by
  intro m hm
  rcases List.mem_append.mp hm with hm|hm
  · rw [extend,ite_eq_left hm];exact hv _ hm
  · rw [extend,ite_eq_right (outside hm)];exact lift_aux hm hv hz (hh _ hm)

theorem weight_rep (hd : d < 30) : Represents basis (weight d) (scalar d) := by
  refine extend_rep (fun _ h => weight_proj h hd) (small_center _) ?_
  intro m hm
  rw [initWeight,ite_eq_right]
  intro he
  apply outside hm
  rw [he,List.getElem?_eq_getElem (show d/2 < calendar.qPrimes.length from (sourceTower d hd).isLt)]
  exact List.get_mem _ (sourceTower d hd)

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing

import PE.ExpLUT.Practical.PackedRing.Ring

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
variable {x : Buffer} {A : Compact.Big calendar}

theorem rep_cast {n : ℕ} (h : m ∣ n) (a : ZMod n) {z : ℤ} (he : (z:ZMod n) = a) :
    ZMod.castHom h (ZMod m) a = z := by rw [← he,map_intCast]

theorem q_zero : NeZero calendar.q := ⟨odd_q.pos.ne'⟩
theorem big_zero : NeZero calendar.Q := ⟨big_pos.ne'⟩

def lift (x : Buffer) : Buffer := fun m i =>
  extend (fun t => if t ∈ calendar.qPrimes then x t i else 0) m

theorem Enc.lift {B : Compact.R calendar} (hx : Enc false x B) :
    Enc true (PackedRing.lift x) (fun i => ((B i).valMinAbs : ZMod calendar.Q)) := by
  intro m hm i
  let v : Vec := fun t => if t ∈ calendar.qPrimes then x t i else 0
  have hv : Represents calendar.qPrimes v (B i).valMinAbs := by
    intro t ht
    dsimp only [v]
    rw [ite_eq_left ht,← rep_cast (q_dvd ht) (B i) (ZMod.coe_valMinAbs _)]
    exact hx t ht i
  change Rep m _ (ZMod.castHom (big_dvd hm) (ZMod m) ((B i).valMinAbs : ZMod calendar.Q))
  rw [map_intCast]
  exact extend_rep hv (small_center (B i)) (fun t ht => ite_eq_right (outside ht)) m hm

def prep (x : Buffer) (digit : Option ℕ) (j : ℕ) : Vec := fun t =>
  match digit with
  | none => x t j
  | some d => mul32 t (x t j) (weight d t)

def project (x : Buffer) (digit : Option ℕ) : Buffer :=
  fun m j => drops true (prep x digit j) calendar.pPrimes.reverse m

theorem prepared (hx : Enc true x A) (j : Fin N) :
    Represents basis (prep x none j) ((A j).val:ℤ) := by
  let : NeZero calendar.Q := big_zero
  intro t ht
  have e : (((A j).val:ℤ):ZMod calendar.Q) = A j := by rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [← rep_cast (big_dvd ht) _ e]
  exact hx _ ht j

theorem weighted (hx : Enc true x A) (hd : d < 30) (j : Fin N) :
    Represents basis (prep x (some d) j) (scalar d * (A j).val) := by
  intro t ht
  rw [Int.cast_mul,mul_comm]
  exact (prepared hx j t ht).times (weight_rep hd t ht) ht

theorem drop_all {v : Vec} {z : ℤ} (hv : Represents basis v z) (hm : m ∈ calendar.qPrimes) :
    Rep m (drops true v calendar.pPrimes.reverse m) (Dc.dc calendar.p m z) := by
  have hp : calendar.pPrimes.reverse.Pairwise (Precedes true) := by
    change calendar.pPrimes.reverse.Pairwise (· < ·)
    decide +kernel
  have he := drops_rep (z := z) (fun _ h => p_valid (List.mem_reverse.mp h)) hp
    (fun t h => hv t (p_valid (List.mem_reverse.mp h))) (q_valid hm)
    (fun t h => split_lt m hm t (List.mem_reverse.mp h)) (hv m (q_valid hm))
  rw [List.prod_reverse] at he
  exact he

theorem Enc.down (hx : Enc true x A) : Enc false (project x none) (Practical.down calendar A) := by
  intro m hm j
  change Rep m _ (ZMod.castHom (q_dvd hm) (ZMod m) (Practical.down calendar A j))
  rw [Dc.down_eq_dc calendar A j,Dc.dc,map_intCast]
  exact drop_all (prepared hx j) hm

theorem Enc.dc (hx : Enc true x A) (hd : d < 30) :
    Enc false (project x (some d)) (Compact.dc calendar A d) := by
  let : NeZero calendar.Q := big_zero
  intro m hm j
  change Rep m _ (ZMod.castHom (q_dvd hm) (ZMod m) (Compact.dc calendar A d j))
  have e : (((A j).val:ℤ):ZMod calendar.Q) = A j := by rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [Dc.compact_lift calendar odd_p big_pos A d j _ e,Dc.dc,map_intCast]
  exact drop_all (weighted hx hd j) hm

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing

import ExpLUT.InitRingBytes
import Mathlib.Data.ZMod.ValMinAbs

namespace ExpLUT.InitPTX.Ring
open Lachesis Lachesis.Front Verify
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000


namespace Fixtures
open Compact16
variable {b : Bool} {w : Words}

def big (b : Bool) (x : Poly Nat) (j : Nat) :=
  join fixture (2*(setupMode b).L) (Q b) fun t => x t j

def weighted (b : Bool) (x : Poly Nat) (j d : Nat) : ZMod (Q b) :=
  let l := (setupMode b).L
  let g : ZMod (smallMod fixture l) := weight fixture l d
  (g.valMinAbs : ZMod (Q b)) * big b x j

/-- Compact.dc at one coefficient, taking the canonical representative
of the product in the big ring before dividing by the auxiliary modulus. -/
def dc (b : Bool) (x : Poly Nat) (j d : Nat) : ZMod (smallMod fixture (setupMode b).L) :=
  let l := (setupMode b).L
  let p := fixture.aux l
  (((weighted b x j d).val + p/2)/p : Nat)

theorem centered : ∀ b : Bool, ∀ d : Fin (3*(setupMode b).L),
    let l := (setupMode b).L
    (weight fixture l d : ZMod (smallMod fixture l)).valMinAbs = centeredWeight l d := by
  decide +kernel

theorem weighted_mod (x : Poly Nat) (j : Nat) {d t : Nat}
    (hd : d < 3*(setupMode b).L) (ht : t < 2*(setupMode b).L) :
    (weighted b x j d).val % fixture.q t =
      x t j * (basis b).weight d t % fixture.q t := by
  have h := crt b
  have hp := Nat.mul_pos h.aux h.nonzero
  let _ : NeZero (fixture.q t) := ⟨(h.size t ht).ne'⟩
  have hv : fixture.q t ∣ Q b := by
    by_cases low : t < (setupMode b).L
    · exact dvd_mul_of_dvd_right (h.low t low) _
    exact dvd_mul_of_dvd_left (h.high t ht (by omega)) _
  obtain ⟨hc,ho⟩ := full_coprime b ⟨t,ht⟩
  have hz : ((big b x j).val : ZMod (fixture.q t)) = x t j :=
    join_mod hp (h.size t ht) ht hv hc (fun k lt => ho ⟨k,lt⟩) (fun v => x v j)
  have eq : ((basis b).weight d t : ZMod (fixture.q t)) =
      (centeredWeight (setupMode b).L d : ZMod (fixture.q t)) := by
    unfold basis
    dsimp only
    rw [← ZMod.val_intCast,Int.toNat_natCast,ZMod.natCast_zmod_val]
  have sc : (weight fixture (setupMode b).L d : ZMod (smallMod fixture (setupMode b).L)).valMinAbs =
      centeredWeight (setupMode b).L d := centered b ⟨d,hd⟩
  rw [← ZMod.val_natCast,← ZMod.val_natCast,← residue hv _ hp,weighted]
  rw [map_mul,map_intCast,residue hv _ hp,hz,sc,Nat.cast_mul,eq,mul_comm]

theorem dc_mod (enc : Encoded (setupMode b).L w fixture)
    (x : Poly Nat) (j : Nat) {d t : Nat}
    (hd : d < 3*(setupMode b).L) (ht : t < (setupMode b).L) :
    let l := (setupMode b).L
    let y := layer (2*l) fun v i => x v i * (basis b).weight d v % fixture.q v
    fixture.modular.down l y t j = (dc b x j d).val % fixture.q t := by
  intro l y
  have hx : Fourier.Represents fixture l y j (weighted b x j d).val := by
    intro k hk
    simp only [y,layer,memo_eq,← Int.natCast_emod,weighted_mod x j hd hk]
  obtain ⟨small,eq⟩ := Fourier.project (valid b) enc hx t ht
  have h := crt b
  rw [← ZMod.val_natCast,← residue (h.low t ht) _ h.nonzero,dc]
  rw [map_natCast,← divided, ← Fourier.cast_mod eq, ZMod.val_natCast_of_lt small]

/-- The same centered digit rule as Compact.digit at radix 1024. -/
theorem digit_mod {m x : Nat} (hx : x < m) (d : Nat) :
    Digit.pick (ExpLUT.centered x m) (d%3) =
      balanced ((quotient^[d%3]) (x : ZMod m).valMinAbs) := by
  let _ : NeZero m := ⟨by omega⟩
  have eq : ExpLUT.centered x m = (x : ZMod m).valMinAbs := by
    rw [ZMod.valMinAbs_def_pos,ZMod.val_natCast_of_lt hx]
    unfold ExpLUT.centered
    split_ifs <;> omega
  rw [eq]
  rcases (show d%3 = 0 ∨ d%3 = 1 ∨ d%3 = 2 by omega) with h|h|h <;> rw [h] <;> rfl

end Fixtures
end ExpLUT.InitPTX.Ring

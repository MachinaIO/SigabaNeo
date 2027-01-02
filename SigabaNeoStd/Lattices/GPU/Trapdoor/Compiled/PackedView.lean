import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Format
import SigabaNeoStd.GPU.PTX.Block.Record

/-! # Byte slices of packed by-value descriptors -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym.Block Lachesis Lachesis.Front

set_option maxRecDepth 8192
set_option exponentiation.threshold 20000
set_option maxHeartbeats 1000000

def Slice (q base size v : ℕ) := q / 2^(8*base) % 2^(8*size) = v

namespace Slice

variable {q b s v o w x : ℕ}

theorem field (h : Slice q b s v) (inside : o+w ≤ s) (hv : Slice v o w x) :
    Slice q (b+o) w x := by
  unfold Slice at *
  subst v
  rw [Nat.mul_add,pow_add,← Nat.div_div_eq_div_mul]
  rw [show 8*s = 8*o+8*(s-o) by omega,pow_add,Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))] at hv
  exact hv

theorem start (h : Slice q b s v) (inside : w ≤ s) : Slice q b w (v % 2^(8*w)) := by
  simpa using field (o:=0) h (by omega : 0+w ≤ s) (by simp [Slice])

theorem packed (n : ℕ) (vs : List ℕ) (i : ℕ) :
    Slice (pack (8*n) vs) (n*i) n (vs.getD i 0 % 2^(8*n)) := by
  rw [Slice,← Nat.mul_assoc,pack_get]

theorem map {α : Type} {xs : List α} {i : ℕ} (n : ℕ) (f : α → ℕ) (d : α)
    (hi : i < xs.length) (lt : f (xs.getD i d) < 2^(8*n)) :
    Slice (pack (8*n) (xs.map f)) (n*i) n (f (xs.getD i d)) := by
  have eq : (xs.map f).getD i 0 = f (xs.getD i d) := by
    simp [List.getD,hi]
  simpa only [eq,Nat.mod_eq_of_lt lt] using packed n (xs.map f) i

theorem first {x y : ℕ} (hx : x < 2^(8*w)) : Slice (x+2^(8*w)*y) 0 w x := by
  simp [Slice,Nat.mod_eq_of_lt hx]

theorem tail {x y : ℕ} (hx : x < 2^(8*b)) (h : Slice y o w v) :
    Slice (x+2^(8*b)*y) (b+o) w v := by
  rw [Slice,Nat.mul_add,pow_add,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt hx,Nat.zero_add]
  exact h

theorem view_lt (n size addr rows cols limb p step : ℕ) (tr conj : Bool) :
    Launch.view n size addr rows cols limb p step tr conj < 2^(8*48) :=
  pack_lt 64 [_,_,_,_,_,_]

theorem load {e : Env Reg Loc} {M : PtxSym.Mem} {p a : ℕ}
    (h : Slice q o w v) (r : Word.Window e M p s a q)
    (pos : 0 < w) (al : a%w = 0) (atOffset : o%w = 0) (len : o+w ≤ s) :
    Load e Word.Param M (.sp .param) w (p+o) v := r pos al atOffset len h

end Slice
end SigabaNeo.Lattices.GPU.Trapdoor.Compiled

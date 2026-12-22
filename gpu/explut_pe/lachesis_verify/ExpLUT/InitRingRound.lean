import ExpLUT.InitRingScalar

namespace ExpLUT.InitPTX.Ring
open Lachesis Lachesis.Front Verify
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

namespace Fourier
variable {a : Tables} {l : Nat}

theorem nearest_mul {d m : Nat} (hd : 0 < d) (hm : Odd m) (x : Int) :
    nearest m (nearest d x) = nearest (d*m) x := by
  unfold nearest
  have pos : (0 : Int) < d := by omega
  have half : (d:Int)/2+((m:Int)/2)*d = ((d:Int)*m)/2 := by
    obtain ⟨j,hj⟩ := hm
    rw [hj,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,
      show ((2:Int)*j+1)/2 = j by omega,
      show (d:Int)*(2*j+1) = 2*((j:Int)*d)+d by ring];omega
  rw [← Int.add_mul_ediv_right _ _ pos.ne',Int.ediv_ediv_of_nonneg pos.le,add_assoc,half,Nat.cast_mul]

def divisor (a : Tables) (l k : Nat) :=
  ((List.range k).map fun i => a.q (2*l-1-i)).prod

theorem divisor_aux (a : Tables) (l : Nat) : divisor a l l = a.aux l := by
  unfold divisor Tables.aux
  rw [← List.prod_reverse ((List.range l).map fun i => a.q (l+i))]
  congr 1
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp only [List.getElem_reverse,List.getElem_map,List.getElem_range,List.length_map,List.length_range]
  simp only [List.length_map,List.length_range] at hi
  congr 1;omega

theorem divisor_succ (a : Tables) (l k : Nat) :
    divisor a l (k+1) = divisor a l k*a.q (2*l-1-k) := by
  simp [divisor,List.range_succ]

theorem divisor_pos (ok : Valid a l) {k : Nat} (hk : k ≤ l) : 0 < divisor a l k := by
  induction k with
  | zero => simp [divisor]
  | succ k ih =>
    rw [divisor_succ]
    exact Nat.mul_pos (ih (by omega)) (ok.odd _ (by omega) (by omega)).pos

def progress (a : Tables) (l : Nat) (x : Poly Nat) (k : Nat) :=
  (List.range k).foldl (fun z d =>
    let t := 2*l-1-d
    memo (2*l) fun u => memo 16 fun j =>
      if u < t then a.modular.drop t u (z u j) (z t j) else z u j) x

def Represents (a : Tables) (l : Nat) (x : Poly Nat) (i : Nat) (z : Int) :=
  ∀ t < 2*l, (x t i : Int) = z % a.q t

theorem progress_ok (ok : Valid a l) {w : Words} (htab : Encoded l w a)
    {x : Poly Nat} {i : Nat} {z : Int} (hx : Represents a l x i z)
    {k : Nat} (hk : k ≤ l) (t : Nat) (ht : t < 2*l-k) :
    let y := progress a l x k t i
    y < a.q t ∧ (y : Int) = nearest (divisor a l k) z % a.q t := by
  have small {j : Nat} (hj : j < 2*l) (v : Int) : v % (a.q j : Int) < a.q j :=
    Int.emod_lt_of_pos _ (by exact_mod_cast (htab.size _ hj).1)
  induction k generalizing t with
  | zero =>
    have h := hx t ht
    have := small ht z
    simp only [progress,List.range_zero,List.foldl_nil,divisor,List.map_nil,List.prod_nil]
    exact ⟨by omega,by simpa [nearest] using h⟩
  | succ k ih =>
    let d := 2*l-1-k
    have hd : d < 2*l := by unfold d;omega
    have hld : l ≤ d := by unfold d;omega
    have htd : t < d := by unfold d;omega
    have low := ih (by omega) t (by omega)
    have high := ih (by omega) d (by unfold d;omega)
    have hq := (htab.size t (by omega)).2
    have hb := (htab.size d hd).2
    have hlow : (progress a l x k t i : Int) ≡ nearest (divisor a l k) z [ZMOD a.q t] := by
      change (_ : Int) % (a.q t : Int) = _
      rw [low.2,Int.emod_emod]
    have proj := projection_nearest low.1 high.1 (by unfold B;omega) (by unfold B;omega)
      (htab.inv d hd hld t htd).1 (ok.odd d hd hld) hlow high.2 (ok.inv d hd hld t htd)
    simp only [progress,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,memo_eq,
      ite_eq_left (show t < 2*l-1-k from htd),divisor_succ]
    change Projection.lower (progress a l x k t i) (progress a l x k d i) (a.q d) (a.q t)
      (a.cross d t) < a.q t ∧ _
    constructor
    · exact Nat.mod_lt _ (htab.size _ (by omega)).1
    change (Projection.lower (progress a l x k t i) (progress a l x k d i) (a.q d) (a.q t)
      (a.cross d t) : Int) = _
    rw [proj,nearest_mul (divisor_pos ok (by omega)) (ok.odd d hd hld),Int.toNat_of_nonneg
      (Int.emod_nonneg _ (by have := (htab.size t (by omega)).1;omega))]

theorem project (ok : Valid a l) {w : Words} (htab : Encoded l w a)
    {x : Poly Nat} {i : Nat} {z : Int} (hx : Represents a l x i z)
    (t : Nat) (ht : t < l) :
    let y := a.modular.down l x t i
    y < a.q t ∧ (y : Int) = nearest (a.aux l) z % a.q t := by
  have h := progress_ok ok htab hx (k := l) (by omega) t (by omega)
  rw [divisor_aux] at h
  exact h

end Fourier
end ExpLUT.InitPTX.Ring

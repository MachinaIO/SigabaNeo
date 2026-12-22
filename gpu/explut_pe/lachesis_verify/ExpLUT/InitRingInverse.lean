import ExpLUT.InitRingFourier

namespace ExpLUT.InitPTX.Ring
open Lachesis Lachesis.Front Verify
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

namespace Fourier
variable {q : Nat} {z s : ZMod q}

theorem cancel (hz : z^16 = -1) {e : Nat} (he : e ≤ 32) :
    z^e * z^((32-e)%32) = 1 := by
  rw [modpow hz,← pow_add,Nat.add_sub_of_le he,period hz]

theorem undo_step (hz : z^16 = -1) {h : Nat} (hh : h ∈ [1,2,4,8])
    (t : Nat) (c : ZMod q) (x y : Vec (ZMod q))
    (hy : ∀ i < 16, y i = c * (arithmetic z s).level t false h x i)
    (i : Nat) (hi : i < 16) :
    (arithmetic z s).level t true h y i = (2*c) * x i := by
  let j := off h i
  have addr : j+h < 16 ∧ j%(2*h)<h ∧ ¬(j+h)%(2*h)<h ∧ off h j = j ∧ off h (j+h) = j ∧
      (j+h)%h = i%h ∧ i%h*(16/h) ≤ 32 ∧ (if i%(2*h)<h then j else j+h) = i := by
    unfold j off;simp at hh;rcases hh with rfl|rfl|rfl|rfl <;> split <;> omega
  obtain ⟨bound,hj,hk,lo,up,eq,lim,final⟩ := addr
  have yl := hy j (by omega)
  have yr := hy (j+h) bound
  have step (v : Vec (ZMod q)) (k : Nat) :
      (arithmetic z s).level t false h v k =
        if k%(2*h)<h then v (off h k) + v (off h k+h)
        else (v (off h k)-v (off h k+h))*z^(k%h*(16/h)) := by
    simp only [Ops.level,memo_eq,arithmetic,Bool.false_eq_true,ite_false,off]
  rw [step,ite_eq_left hj,lo] at yl
  rw [step,ite_eq_right hk,up,eq] at yr
  simp only [Ops.level,memo_eq,arithmetic,ite_true,← show j = i/(2*h)*(2*h)+i%h by rfl,yl,yr,
     mul_assoc,cancel hz lim,mul_one]
  split at final <;> rename_i br
  · rw [ite_eq_left br,←final]; ring
  · rw [ite_eq_right br,←final]; ring

theorem undo (hz : z^16 = -1) (hs : 16*s = 1) (t : Nat)
    (x y : Vec (ZMod q)) (hy : ∀ i < 16, y i = (arithmetic z s).forward t x i)
    (i : Nat) (hi : i < 16) : (arithmetic z s).inverse t y i = x i := by
  have f : ∀ i < 16, y i = 1 * (arithmetic z s).forward t x i := by simpa using hy
  simp only [Ops.forward,Ops.stages,List.foldl_cons,List.foldl_nil] at f
  have a := undo_step hz (h := 1) (by decide) t _ _ _ f
  have b := undo_step hz (h := 2) (by decide) t _ _ _ a
  have c := undo_step hz (h := 4) (by decide) t _ _ _ b
  have d := undo_step hz (h := 8) (by decide) t _ _ _ c i hi
  simp only [Ops.inverse,Ops.stages,List.foldl_cons,List.foldl_nil,memo_eq,d]
  change (2 * (2 * (2 * (2 * (1 : ZMod q)))) * (x i * z^i)) * s * z^((32-i)%32) = _
  calc
    _ = (16*s)*x i*(z^i*z^((32-i)%32)) := by ring
    _ = x i := by rw [hs,cancel hz (by omega),one_mul,mul_one]

def sign (k : Nat) : ZMod q := if k < 16 then 1 else -1

/-- Direct coefficients in (Z/qZ)[X]/(X^16+1). -/
def schoolbook (x y : Vec (ZMod q)) : Vec (ZMod q) :=
  memo 16 fun k =>
    ∑ i ∈ Finset.range 16, ∑ j ∈ Finset.range 16,
      if (i+j)%16 = k then x i * y j * sign (i+j) else 0

theorem eval_mul (hz : z^16 = -1) (x y : Vec (ZMod q)) :
    evaluate (schoolbook x y) z = evaluate x z * evaluate y z := by
  simp only [evaluate,schoolbook,memo_eq,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_eq_single_of_mem ((i+j)%16) (Finset.mem_range.mpr (by omega))]
  · rw [ite_eq_left rfl]
    have phase : sign (i+j) * z^((i+j)%16) = z^(i+j) := by
      have := Finset.mem_range.mp hi;have := Finset.mem_range.mp hj
      unfold sign
      split
      · rw [one_mul,Nat.mod_eq_of_lt (by omega)]
      rw [← hz,← pow_add,show 16+(i+j)%16 = i+j by omega]
    rw [mul_assoc,phase,pow_add];ring
  · intro k hk hne;rw [ite_eq_right (Ne.symm hne),zero_mul]

theorem convolution (hz : z^16 = -1) (hs : 16*s = 1) (t : Nat)
    (x y : Vec (ZMod q)) (i : Nat) (hi : i < 16) :
    (arithmetic z s).mul t x y i = schoolbook x y i := by
  refine undo hz hs t _ _ ?_ i hi
  intro k hk
  simp only [memo_eq,forward hz _ _ _ hk]
  have odd : (z^(freq 1 k))^16 = -1 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,hz]
    unfold freq
    rw [pow_add,pow_mul];ring
  exact (eval_mul odd x y).symm

end Fourier
end ExpLUT.InitPTX.Ring

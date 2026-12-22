import PE.ExpLUT.Practical.PackedEval.Geometry

namespace AdvancedEncryption.ExpLUT.Practical.PackedEval
open SigabaNeo.Lattices Cslib PackedRing FinitePE
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r t u w : ℕ}
variable {big : Bool} {x y : Buffer} {A B : Model big}

def toWords (big : Bool) (A : Model big) : Buffer := fun m i =>
  if h : i < N then (A ⟨i,h⟩).val % m else 0

def put (big : Bool) (A : Model big) := ntt (toWords big A)

theorem encoded (big : Bool) (A : Model big) : Enc big (toWords big A) A := by
  let : NeZero (modulus big) := ⟨(positive big).ne'⟩
  intro m hm i
  simp only [toWords,dite_eq_left i.isLt,Fin.eta,Function.comp_apply,PackedRing.cast,ZMod.castHom_apply,
    ZMod.cast_eq_val]
  exact ⟨Nat.mod_lt _ (pos (valid hm)),ZMod.natCast_mod _ _⟩

theorem put_spec (big : Bool) (A : Model big) : Spectrum big (put big A) A :=
  (encoded big A).forward

theorem id_auto (A : Model big) : autCoeffs N 1 A = A := by
  funext j
  have h := autCoeffs_autPos (by decide : Nat.Coprime 1 N) A j
  have he : autPos N 1 j = j := Fin.ext (by simp [autPos,Nat.mod_eq_of_lt j.isLt])
  simpa only [he,autSign,one_mul,Nat.div_eq_of_lt j.isLt,Nat.zero_mod,ite_true] using h

theorem rotate (hx : Spectrum big x A) (e : ℕ) :
    Spectrum big (autoLeft e x) (autCoeffs N (g e) A) := by
  have h := hx.left e
  rw [autoRef] at h
  split at h
  · rename_i he;subst e;rw [show g 0=1 by rfl,id_auto];exact h
  · exact h

def times (x y : Buffer) : Buffer :=
  dot (fun _ : Fin 1 => x) (fun _ => y)

theorem times_spec (hx : Spectrum big x A) (hy : Spectrum big y B) :
    Spectrum big (times x y) (negacyclicMul A B) := by
  have h := Spectrum.dot (k := 1) (x := fun _ => x) (y := fun _ => y)
    (A := fun _ => A) (B := fun _ => B) (fun _ => hx) (fun _ => hy) (by decide)
  rw [Fin.sum_univ_one] at h;exact h

theorem one_call {X Y : Memory} (hx : Spectrum big (read big X 0) A)
    (hy : Spectrum big (read big Y j) B) {C : Model big} {Z : Memory}
    (hz : Spectrum big (read big Z j) C) (neg : Bool) :
    Spectrum big (read big (kernelWord big false neg 0 1 0 1 Z X Y) j)
      (updateRef big false neg C (negacyclicMul A B)) := by
  rw [← kernel_eq]
  have h := mul_slots (big := big) (p := j) (k := 1) (sx := 0) (sy := 1) (old := Z)
    (x := X) (y := Y) (A := fun _ => A) (B := fun _ => B) (C := C) false neg 0 (by decide)
    (fun _ => hz)
    (fun _ => by simp only [operand,mul_zero,Fin.val_eq_zero,add_zero];exact hx)
    (fun _ => by simp only [operand,mul_one,Fin.val_eq_zero,add_zero];exact hy)
  simpa only [Fin.sum_univ_one,autoRef,ite_true] using h

theorem dot_spec (f h : Fin k → Buffer) (X Y : Fin k → R) (hk : k ≤ 295)
    (hf : ∀ j, Spectrum false (f j) (X j)) (hh : ∀ j, Spectrum false (h j) (Y j)) :
    Spectrum false (dot f h) (∑ j, negacyclicMul (X j) (Y j)) :=
  Spectrum.dot hf hh hk

end
end AdvancedEncryption.ExpLUT.Practical.PackedEval

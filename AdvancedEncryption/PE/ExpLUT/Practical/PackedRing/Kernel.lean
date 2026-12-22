import PE.ExpLUT.Practical.PackedRing.Stream

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
variable {big : Bool} {p sx sy : ℕ}

def updateWord (m : ℕ) (reset negative : Bool) (v a : ℕ) :=
  (if negative then minus else plus) m (if reset then 0 else v) a

theorem update_at (reset negative : Bool) (old x : Buffer) (m i : ℕ) :
    update reset negative old x m i = updateWord m reset negative (old m i) (x m i) := by
  cases reset <;> cases negative <;> rfl

def kernelWord (big reset negative : Bool) (e k sx sy : ℕ) (old x y : Memory) (i : ℕ) :=
  let m := tower big (i/N%width big)
  let s := span big
  let b := i/s
  let a := i%s
  let u := leftAddress e a
  let acc := raw (fun j : Fin k => x (b*(sx*s)+u+j*s)) (fun j : Fin k => y (b*(sy*s)+a+j*s))
  updateWord m reset negative (old i) (correct m acc)

theorem kernel_at (reset negative : Bool) (e k sx sy : ℕ) (old x y : Memory)
    (p : ℕ) (ht : t < width big) (hi : i < N) :
    mulSlots big reset negative e k sx sy old x y (offset big p t i) =
    kernelWord big reset negative e k sx sy old x y (offset big p t i) := by
  obtain ⟨hp,ha,hm,_⟩ := slot_address p ht hi
  have hy (j : Fin k) :
      operand big y p sy j (tower big t) i = y (p*(sy*span big)+(t*N+i)+j*span big) := by
    rw [operand,read_at _ _ _ ht]
    refine congrArg y ?_;unfold offset span;ring
  rw [mulSlots,store_at _ _ ht hi,update_at,read_at _ _ _ ht]
  simp only [dot,dotWord,kernelWord,hp,ha,hm,hy,operand_at _ _ _ _ _ ht hi]

theorem kernel_eq (big reset negative : Bool) (e k sx sy : ℕ) (old x y : Memory) :
    mulSlots big reset negative e k sx sy old x y =
    kernelWord big reset negative e k sx sy old x y := by
  funext a
  have hi := Nat.mod_lt a (by decide : 0<N)
  have ht := Nat.mod_lt (a/N) (show 0 < width big by cases big <;> decide)
  have he : a = offset big (a/N/width big) (a/N%width big) (a%N) := by
    cases big <;> simp only [offset,width,N,Bool.false_eq_true,ite_true,ite_false] <;> omega
  rw [he]
  exact kernel_at _ _ _ _ _ _ _ _ _ _ ht hi

def unaryWord (big reset negative : Bool) (e : ℕ) (old x : Memory) (i : ℕ) :=
  let m := tower big (i/N%width big)
  let s := span big
  updateWord m reset negative (old i) (x (i/s*s+leftAddress e (i%s)))

theorem unary_at (reset negative : Bool) (e : ℕ) (old x : Memory)
    (p : ℕ) (ht : t < width big) (hi : i < N) :
    opSlots big reset negative e old x (offset big p t i) =
    unaryWord big reset negative e old x (offset big p t i) := by
  obtain ⟨hp,ha,hm,_⟩ := slot_address p ht hi
  have hx := operand_at x p 1 0 e ht hi
  simp only [operand,mul_one,one_mul,zero_mul,add_zero] at hx
  rw [opSlots,store_at _ _ ht hi,update_at,read_at _ _ _ ht,hx]
  simp only [unaryWord,hp,ha,hm]

theorem unary_eq (big reset negative : Bool) (e : ℕ) (old x : Memory) :
    opSlots big reset negative e old x = unaryWord big reset negative e old x := by
  funext a
  have hi := Nat.mod_lt a (by decide : 0<N)
  have ht := Nat.mod_lt (a/N) (show 0 < width big by cases big <;> decide)
  have he : a = offset big (a/N/width big) (a/N%width big) (a%N) := by
    cases big <;> simp only [offset,width,N,Bool.false_eq_true,ite_true,ite_false] <;> omega
  rw [he]
  exact unary_at _ _ _ _ _ _ ht hi

theorem kernel_range (big : Bool) {s : ℕ} (hs : s ≤ 295) (hp : p < 2^31)
    (hk : k ≤ 295) (hj : j < k) (hi : i < span big) :
    p*(s*span big)+i+j*span big < 2^64 ∧
    (p*(s*span big)+i+j*span big)*4+3 < 2^64 := by
  have h : span big ≤ 30*32768 := by cases big <;> decide
  have h₁ := Nat.mul_le_mul hp.le (Nat.mul_le_mul hs h)
  have h₂ := Nat.mul_le_mul (hj.le.trans hk) h
  omega

theorem short_addresses {c p t i : ℕ} (hc : c ≤ 295*30) (hp : p < c) (ht : t < 2) (hi : i < N) :
    let a := (p*2+t)*N+i
    a < c*2*N ∧ a/(2*N)=p ∧ a/N%2=t ∧ a%N=i ∧
      c*2*N < 2^31 ∧ c*2*16 < 2^31 ∧
      p*N+i < c*N ∧ (p*N+i)/N*2*N+(p*N+i)%N+t*N = a := by
  unfold N at *;omega

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing

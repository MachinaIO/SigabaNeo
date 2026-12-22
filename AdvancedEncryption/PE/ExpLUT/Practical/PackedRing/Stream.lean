import PE.ExpLUT.Practical.PackedRing.Physical
import PE.ExpLUT.Practical.PackedRing.Two

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
variable {big : Bool} {p e : ℕ}
def span (big : Bool) := width big*N
def zero : Buffer := fun _ _ => 0

theorem spectrum_zero (big : Bool) : Spectrum big zero 0 := by
  intro m hm i
  exact ⟨pos (valid hm),by simp [zero,nttAt]⟩

def update (reset negative : Bool) (old v : Buffer) :=
  (if negative then sub else add) (if reset then zero else old) v
def updateRef (big reset negative : Bool) (old v : Model big) :=
  let x := if reset then 0 else old
  if negative then x-v else x+v

theorem Spectrum.update {x y : Buffer} {A B : Model big} (reset negative : Bool)
    (hx : reset = false → Spectrum big x A) (hy : Spectrum big y B) :
    Spectrum big (PackedRing.update reset negative x y) (updateRef big reset negative A B) := by
  have h : Spectrum big (if reset then zero else x) (if reset then 0 else A) := by
    cases reset;exact hx rfl;exact spectrum_zero _
  cases negative;exact h.add hy;exact h.sub hy

def autoLeft (e : ℕ) (x : Buffer) := if e = 0 then x else permute (autoIndex e) x
def autoRef (big : Bool) (e : ℕ) (A : Model big) :=
  if e = 0 then A else autCoeffs N (Compact.group calendar e) A

theorem Spectrum.left {x : Buffer} {A : Model big} (hx : Spectrum big x A) (e : ℕ) :
    Spectrum big (autoLeft e x) (autoRef big e A) := by
  rw [autoLeft,autoRef];split
  · exact hx
  · rw [← (auto_index _).1];exact hx.aut (auto_index e).2.1

def operand (big : Bool) (x : Memory) (p stride j : ℕ) : Buffer :=
  read big x (p*stride+j)

def mulSlots (big reset negative : Bool) (e k sx sy : ℕ) (old x y : Memory) : Memory :=
  store big (fun p => update reset negative (read big old p)
    (dot (fun j : Fin k => autoLeft e (operand big x p sx j))
      (fun j : Fin k => operand big y p sy j)))

def opSlots (big reset negative : Bool) (e : ℕ) (old x : Memory) : Memory :=
  store big (fun p => update reset negative (read big old p) (autoLeft e (read big x p)))

theorem mul_slots {old x y : Memory} {A B : Fin k → Model big} {C : Model big}
    {sx sy : ℕ} (reset negative : Bool) (e : ℕ) (hk : k ≤ 295)
    (hv : reset=false → Spectrum big (read big old p) C)
    (hx : ∀ j : Fin k, Spectrum big (operand big x p sx j) (A j))
    (hy : ∀ j : Fin k, Spectrum big (operand big y p sy j) (B j)) :
    Spectrum big (read big (mulSlots big reset negative e k sx sy old x y) p)
      (updateRef big reset negative C
        (∑ j, negacyclicMul (autoRef big e (A j)) (B j))) := by
  apply Spectrum.store
  exact Spectrum.update reset negative hv
    (Spectrum.dot (fun j => (hx j).left e) hy hk)

theorem op_slots {old x : Memory} {A C : Model big}
    (reset negative : Bool) (e : ℕ)
    (hv : reset=false → Spectrum big (read big old p) C)
    (hx : Spectrum big (read big x p) A) :
    Spectrum big (read big (opSlots big reset negative e old x) p)
      (updateRef big reset negative C (autoRef big e A)) := by
  apply Spectrum.store
  exact Spectrum.update reset negative hv (hx.left e)

def leftAddress (e a : ℕ) := if e=0 then a else a-a%N+source (a%N) (autoIndex e)

theorem slot_address (p : ℕ) (ht : t < width big) (hi : i < N) :
    let a := offset big p t i
    a/span big = p ∧ a%span big = t*N+i ∧ a/N%width big = t ∧ a%N = i := by
  cases big <;> simp only [span,offset,width,N,Bool.false_eq_true,ite_false,ite_true] at * <;> omega

theorem left_address (e : ℕ) (ht : t < width big) (hi : i < N) :
    leftAddress e (t*N+i) = t*N+(if e=0 then i else source i (autoIndex e)) ∧
    leftAddress e (t*N+i) < span big := by
  have hs := (source_bound hi (auto_index e).2.2).1
  rw [leftAddress,show (t*N+i)%N=i by unfold N at *;omega]
  rw [Nat.add_sub_cancel]
  have h : (if e=0 then i else source i (autoIndex e)) < N := by split <;> assumption
  rw [← apply_ite (fun a => t*N+a)]
  refine ⟨rfl,?_⟩
  unfold span
  exact (Nat.add_lt_add_left h (t*N)).trans_le (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right N ht)

theorem operand_at (x : Memory) (p s j e : ℕ) (ht : t < width big) (hi : i < N) :
    autoLeft e (operand big x p s j) (tower big t) i =
      x (p*(s*span big) + leftAddress e (t*N+i) + j*span big) := by
  rw [(left_address e ht hi).1,autoLeft,operand]
  split
  · rw [read_at _ _ _ ht];congr 1;unfold offset span;ring
  · rw [permute,slotAut,read_at _ _ _ ht];congr 1;unfold offset span;ring

theorem read_signed (x : ℕ → ℤ) (p : ℕ) (ht : t < width big) (hi : i < N) :
    let a := offset big p t i
    signed (tower big (a/N%width big)) (x (a/span big*N + a%N)) =
      signed (tower big t) (x (p*N+i)) := by
  obtain ⟨ha,_,hb,hc⟩ := slot_address p ht hi
  simp only [ha,hb,hc]

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing

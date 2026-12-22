import PE.ExpLUT.Practical.PackedRing.Payload

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
/- One rectangular update of a row in the streamed branch calculation.
The current running sum is arbitrary, so callers can compose as many
components as they need without choosing an evaluation order here. -/
variable {b r : ℕ} {left right old : Memory} {A : Fin 30 → Model false} {C : Model false}

theorem branch_low {D : Model false} (hj : j < 60)
    (hx : ∀ k : Fin 30, Spectrum false (read false left (b*30+k)) (A k))
    (hy : Enc false (read false right j) D)
    (hv : Spectrum false (read false old (b*60+j)) C) :
    Spectrum false (read false (rectangle left (twoPass false false
      (digitTile 0 30 right)) old) (b*60+j))
      ((∑ k, negacyclicMul (A k) (Compact.dec calendar k D)) + C) := by
  refine rect_spectrum (B := fun k => Compact.dec calendar k D) hj hx (fun k => ?_) hv
  have h := (hy.digitBatch (f := 0) (w := 30) (by decide) k.isLt).launch
  rw [zero_add] at h;exact h

theorem branch_high {D : Model true} (hj : j < 60)
    (hx : ∀ k : Fin 30, Spectrum false (read false left (b*30+k)) (A k))
    (hy : Enc true (read true right j) D)
    (hv : Spectrum false (read false old (b*60+j)) C) :
    Spectrum false (read false (rectangle left (twoPass false false
      (projectTile (some 0) 30 right)) old) (b*60+j))
      ((∑ k, negacyclicMul (A k) (Compact.dc calendar D k)) + C) := by
  refine rect_spectrum (B := fun k => Compact.dc calendar D k) hj hx (fun k => ?_) hv
  have h := (hy.projectBatch (f := 0) (w := 30) (by decide) k.isLt).launch
  rw [zero_add] at h;exact h

def rhsDigits (x : ℕ → Buffer) (k : Fin (2*calendar.tau)) :=
  ntt (digits (x (k.val/calendar.tau)) (k.val%calendar.tau))

theorem compact_product {a x : ℕ → Buffer} {U V : Compact.Mat calendar}
    (ha : ∀ i < 60, Spectrum false (a i) (U r i))
    (hx : ∀ b < 2, Enc false (x b) (V b j)) :
    Spectrum false (dot (fun i : Fin (2*calendar.tau) => a i) (rhsDigits x))
      (Compact.product calendar U V r j) := by
  apply Spectrum.dot (big := false) (A := fun i : Fin (2*calendar.tau) => U r i)
    (B := fun i => Compact.dec calendar (i.val%calendar.tau) (V (i.val/calendar.tau) j))
  · exact fun i => ha _ i.isLt
  · intro i
    have h : i.val < 60 := i.isLt
    exact ((hx (i.val/calendar.tau) (by change i.val/30 < 2;omega)).digits
      (by change i.val%30 < 30;omega)).forward
  · decide

theorem branch_budget {n : ℕ} (hn : n ≤ 60*30) (big : Bool) :
    Budget big n ∧ n*width big*N < 2^31 ∧ n*width big*16 < 2^31 := by
  cases big <;> simp only [Budget,width,N,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem coefficient_address {count side : ℕ} (hc : count=1 ∨ count=16) (hb : b < count)
    (hs : side < 2) (hk : k < 60) :
    (side*count+b)*30+k/2 < count*60 ∧
    ((side*count+b)*30+k/2)/30/count=side ∧
    ((side*count+b)*30+k/2)/30%count=b ∧
    ((side*count+b)*30+k/2)%30=k/2 := by
  rcases hc with rfl|rfl <;> omega

theorem parent_address {count rows : ℕ} (hc : count=1 ∨ count=16) (hb : b < count)
    (hr : r < rows) (hj : j < 60) (ht : t < 15) (hi : i < N) :
    let a := r*(count*60*P)+(b*60+j)*P+t*N+i
    a < rows*(count*60*P) ∧ a/P/60/count=r ∧ a/P/60%count=b ∧ a/P%60=j ∧
      a/N%15=t ∧ a%N=i := by
  rcases hc with rfl|rfl <;> unfold N P at * <;> omega

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing

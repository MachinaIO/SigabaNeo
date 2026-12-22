import PE.ExpLUT.Practical.PackedEval.Slots

namespace AdvancedEncryption.ExpLUT.Practical.PackedEval
open SigabaNeo.Lattices Cslib PackedRing FinitePE
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r t u w : ℕ}

/-- Strided companion accesses select column j with k fixed.
The generated path adjusts the slot before reading any trial. -/
def generatedAt (span i : ℕ) := i+i/span*59*span

theorem compact_rns (hr : r<2) (hp : p<32) (hj : j<60) (hk : k<60)
    (hi : i < 2*P) (ha : a<128) :
    let u := Slots.publicCompact r p k 0+generatedAt (2*P) (j*(2*P)+i)*128+a
    u = Slots.publicCompact r p k j+i*128+a ∧ u < Slots.setupWords ∧
      (j*(2*P)+i)/N%30 = i/N ∧ (j*(2*P)+i) < 60*2*P := by
  have h := (Slots.companion_select hr hp hk hj).2.1
  simp only [Slots.publicCompact,Slots.narrow,compIndex,generatedAt,P,N] at *
  omega

theorem compact_chi (hp : p<32) (hj : j<60) (hk : k<60) (hi : i<N)
    (ha : a<128) (ht : t<3) :
    let u := Slots.compactError p k 0+generatedAt N (j*N+i)*384+a*3+t
    u = Slots.compactError p k j+i*384+a*3+t ∧ u < Slots.encWords ∧ j*N+i<60*N := by
  have h := (Slots.companion_select (by decide : 0<2) hp hk hj).2.2.1
  simp only [Slots.compactError,Slots.noise,compIndex,generatedAt,N] at *
  omega

theorem generated_span (hr : r<2) (hp : p<32) (hk : k<60) :
    Slots.publicCompact r p k 0 + 2*P*(59*60+1)*128 ≤ Slots.setupWords ∧
    Slots.compactError p k 0 + N*(59*60+1)*384 ≤ Slots.encWords := by
  obtain ⟨_,h,u,_⟩ := Slots.companion_select hr hp hk (by decide : 59<60)
  simp only [Slots.publicCompact,Slots.compactError,Slots.narrow,Slots.noise,compIndex,P,N] at *
  omega

theorem block_draw (big : Bool) (hj : j<b) (ht : t<width big) (hi : i<N) :
    let u := j*span big+t*N+i
    u < b*span big ∧ u/N%width big=t ∧ u%N=i ∧ u/(width big*N)=j ∧
      u*128 = j*span big*128+(t*N+i)*128 := by
  cases big <;> simp only [span,width,N,Bool.false_eq_true,ite_true,ite_false] at * <;> omega

theorem helper_block (r e j : ℕ) :
    Slots.publicHelper e r j = Slots.publicHelper e r 0+j*Slots.narrow ∧
    Slots.helperError e j = Slots.helperError e 0+j*Slots.noise := by
  unfold Slots.publicHelper Slots.helperError Slots.narrow Slots.noise;split_ifs <;> omega

theorem query_index (hr : r<2+n) (h : ¬r<2) : r-2<n ∧ 2+(r-2)=r := by omega

theorem delta_index (hj : j<60) (ht : t<15) (hi : i<N) :
    let a := j*P+t*N+i
    let dst := 2*(a/P)*P+a%P
    a < 60*P ∧ a/P=j ∧ a/N%15=t ∧ a%P=t*N+i ∧
    dst = offset true j t i ∧ dst < 120*P ∧
    dst+P = offset true j (t+15) i ∧ dst+P < 120*P := by
  simp only [offset,width,ite_true,P,N] at *
  omega

theorem anchor_raw (hb : b+w≤295) (hi : i<w) (ht : t<30) (ha : a<N) :
    let z := offset true i t a
    z < 2*w*P ∧ 2*b*P+z=offset true (b+i) t a ∧
    2*b*P+z<2*295*P ∧ Slots.anchors+2*(295+(b+i))*Slots.narrow+2*Slots.narrow≤Slots.message := by
  simp only [offset,width,ite_true,P,N,Slots.message,Slots.narrow] at *
  omega

end
end AdvancedEncryption.ExpLUT.Practical.PackedEval

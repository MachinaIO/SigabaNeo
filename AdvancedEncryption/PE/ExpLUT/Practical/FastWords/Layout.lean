import PE.ExpLUT.Practical.FastWords.Result

namespace AdvancedEncryption.ExpLUT.Practical.FastWords
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open FastTransform
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}
abbrev TrapIndex (p : Params) := Fin p.n × Fin p.mBar × Fin p.tau
abbrev TriIndex (p : Params) := Fin p.n × {t : Fin p.mBar × Fin p.mBar // t.2 ≤ t.1}

def tri (n : ℕ) := n*(n+1)/2

theorem tri_step (n : ℕ) : tri (n+1) = tri n + n+1 := by
  unfold tri
  rw [show (n+1)*(n+1+1) = n*(n+1)+2*(n+1) by ring]
  omega

theorem tri_mono : Monotone tri := monotone_nat_of_le_succ fun i => by rw [tri_step];omega

theorem triangle_range {i j : ℕ} (hi : i < m) (hj : j ≤ i) :
    tri i+j < tri m := by
  exact lt_of_lt_of_le (b := tri (i+1)) (by rw [tri_step];omega) (tri_mono hi)

theorem rect_range {i j : ℕ} (hi : i < m) (hj : j < n) : i*n+j < m*n := by
  calc
    _ < (i+1)*n := by rw [add_mul,one_mul];omega
    _ ≤ _ := Nat.mul_le_mul_right n hi

theorem rect_inj {a b c e : ℕ} (hb : b < n) (he : e < n) (h : a*n+b = c*n+e) :
    a = c ∧ b = e := by
  have hx : a = c := by
    rcases lt_trichotomy a c with ha|ha|ha
    · have := rect_range ha hb; omega
    · exact ha
    · have := rect_range ha he; omega
  exact ⟨hx,by rw [hx] at h;omega⟩

def trapAddr (t : TrapIndex p) := (t.1.val*p.mBar+t.2.1.val)*p.tau+t.2.2.val
def lowerAddr (t : TriIndex p) := t.1.val*tri p.mBar + tri t.2.val.1.val + t.2.val.2.val

theorem trap_range (t : TrapIndex p) : trapAddr t < p.n*p.mBar*p.tau :=
  rect_range (rect_range t.1.isLt t.2.1.isLt) t.2.2.isLt

theorem lower_range (t : TriIndex p) : lowerAddr t < p.n*tri p.mBar := by
  rw [lowerAddr,add_assoc]
  exact rect_range t.1.isLt (triangle_range t.2.val.1.isLt t.2.property)

theorem trap_inj : Function.Injective (trapAddr (p := p)) := by
  rintro ⟨j,i,k⟩ ⟨j',i',k'⟩ h
  obtain ⟨h₁,h₂⟩ := rect_inj k.isLt k'.isLt h
  obtain ⟨h₃,h₄⟩ := rect_inj i.isLt i'.isLt h₁
  exact Prod.ext (Fin.ext h₃) (Prod.ext (Fin.ext h₄) (Fin.ext h₂))

theorem lower_inj : Function.Injective (lowerAddr (p := p)) := by
  rintro ⟨j,⟨⟨i,k⟩,hk⟩⟩ ⟨j',⟨⟨i',k'⟩,hk'⟩⟩ h
  change k ≤ i at hk
  change k' ≤ i' at hk'
  simp only [lowerAddr,add_assoc] at h
  obtain ⟨h₁,h₂⟩ := rect_inj (triangle_range i.isLt hk) (triangle_range i'.isLt hk') h
  have hx : i.val = i'.val := by
    rcases lt_trichotomy i.val i'.val with ha|ha|ha
    · have := triangle_range ha hk;omega
    · exact ha
    · have := triangle_range ha hk';omega
  rw [hx] at h₂
  exact Prod.ext (Fin.ext h₁) (Subtype.ext (Prod.ext (Fin.ext hx) (Fin.ext (by dsimp;omega))))

theorem calendar_bytes :
    calendar.n*(calendar.mBar*calendar.tau+tri calendar.mBar)*32 = 45293240320 ∧
    calendar.n*calendar.mBar*calendar.tau < R ∧
    calendar.n*tri calendar.mBar < R ∧
    256*calendar.n*(calendar.mBar+calendar.tau)*8 < R ∧
    calendar.mBar*calendar.tau ≤ tri calendar.mBar := by decide +kernel

theorem transpose_slot {rows j r : ℕ} (hr : r < rows) (hj : j < n) :
    let i := r*n+j
    i%n*rows+i/n = j*rows+r ∧ i%n*rows+i/n < n*rows := by
  have he : (r*n+j)/n=r := by
    rw [mul_comm,Nat.mul_add_div (by omega),Nat.div_eq_of_lt hj,add_zero]
  have he' : (r*n+j)%n=j := by rw [mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt hj]
  simp only [he,he',true_and,rect_range hj hr]

theorem block_slot {i j slot : ℕ} (hi : i < m) (hj : j < m) :
    let index := (slot*m+i)*m+j
    index%m = j ∧ index/m%m = i ∧ index/(m*m) = slot := by
  have he (a b : ℕ) (hb : b < m) : (a*m+b)%m = b ∧ (a*m+b)/m = a := by
    rw [mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt hb,Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt hb,add_zero]; exact ⟨rfl,rfl⟩
  simp only [← Nat.div_div_eq_div_mul,(he (slot*m+i) j hj).1,(he (slot*m+i) j hj).2,
    (he slot i hi).1,(he slot i hi).2,and_self]

theorem scatter_slot {i slot base rows : ℕ} (hi : i < rows) (hs : slot+base < n) :
    let index := slot*rows+i
    base+(index%rows*n+index/rows) = i*n+(base+slot) ∧ i*n+(base+slot) < rows*n := by
  simp only [mul_comm slot rows,Nat.mul_add_mod,Nat.mod_eq_of_lt hi,
    Nat.mul_add_div (show 0 < rows by omega),Nat.div_eq_of_lt hi]
  exact ⟨by omega,rect_range hi (by omega)⟩

end
end AdvancedEncryption.ExpLUT.Practical.FastWords

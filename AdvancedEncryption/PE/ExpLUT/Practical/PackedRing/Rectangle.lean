import PE.ExpLUT.Practical.PackedRing.Stream

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
/-- Tile indexing of peMulBatch. A logical job writes a rectangle at
a single tower and frequency. -/
abbrev P := 491520
def parents (count : ℕ) := if count = 1 then 1 else 4
def jobs (count : ℕ) := if count = 1 then 15*P else 4*15*P
def rect (count i h c : ℕ) :=
  ((i/(P*15)*parents count+h)*60+i/P%15*4+c)*P+i%P
def rectThread (count b j a : ℕ) := (b/parents count*15+j/4)*P+a
def rectSelect (count k : ℕ) :=
  (rectThread count (k/P/60) (k/P%60) (k%P),k/P/60%parents count,k/P%60%4)

variable {count h c u v : ℕ}

theorem rect_bounds (hc : count=1 ∨ count=16) (hi : i < jobs count) (hh : h < parents count)
    (hw : c < 4) :
    rect count i h c < count*60*P ∧
    rectSelect count (rect count i h c) = (i,h,c) ∧
    rect count i h c / P / 60 = i/(P*15)*parents count+h ∧
    rect count i h c / P % 60 = i/P%15*4+c ∧ rect count i h c % P = i%P := by
  rcases hc with rfl|rfl <;>
    simp only [rect,rectSelect,rectThread,jobs,parents,P,Prod.mk.injEq,
      show ¬(16:ℕ)=1 by decide,ite_true,ite_false] at * <;> omega

theorem rect_cover (hc : count=1 ∨ count=16) (ha : a < count*60*P) :
    let w := rectSelect count a
    w.1 < jobs count ∧ w.2.1 < parents count ∧ w.2.2 < 4 ∧
    rect count w.1 w.2.1 w.2.2 = a := by
  rcases hc with rfl|rfl <;>
    simp only [rect,rectSelect,rectThread,jobs,parents,P,
      show ¬(16:ℕ)=1 by decide,ite_true,ite_false] at * <;> omega

theorem rect_disjoint (hc : count=1 ∨ count=16) (hi : i < jobs count)
    (hj : j < jobs count) (hh : h < parents count) (hu : u < parents count)
    (hw : c < 4) (hv : v < 4) (he : rect count i h c = rect count j u v) :
    i=j ∧ h=u ∧ c=v := by
  have hx := (rect_bounds hc hi hh hw).2.1
  rw [he,(rect_bounds hc hj hu hv).2.1] at hx
  simpa only [Prod.mk.injEq] using hx.symm

theorem batch_inputs (hc : count=1 ∨ count=16) (hi : i < jobs count) (hh : h < parents count)
    (hw : c < 4) (hk : k < 30) :
    ((i/(P*15)*parents count+h)*30+k)*P+i%P < count*30*P ∧
    ((i/P%15*4+c)*30+k)*P+i%P < 60*30*P ∧
    count*30*P < 2^31 ∧ 60*30*P < 2^31 ∧ count*60*P < 2^31 := by
  rcases hc with rfl|rfl <;>
    simp only [jobs,parents,P,show ¬(16:ℕ)=1 by decide,ite_true,ite_false] at * <;> omega

def rectangle (left right old : Memory) := store false (fun a =>
  batch (fun k : Fin 30 => read false left (a/60*30+k))
    (fun k : Fin 30 => read false right (a%60*30+k)) (read false old a))

theorem rect_word (left right old : Memory) (hc : count=1 ∨ count=16) (hi : i < jobs count)
    (hh : h < parents count) (hw : c < 4) :
    let a := i%P
    let j := i/P%15*4+c
    let b := i/(P*15)*parents count+h
    let dst := rect count i h c
    rectangle left right old dst =
      correct (tower false (a/N))
        (raw (fun k : Fin 30 => left ((b*30+k)*P+a))
          (fun k : Fin 30 => right ((j*30+k)*P+a)) + old dst) := by
  obtain ⟨_,_,hb,hj,ha⟩ := rect_bounds hc hi hh hw
  have ht : i%P/N < width false := by change i%491520/32768 < 15;omega
  have he : rect count i h c / N / width false = rect count i h c / P ∧
      rect count i h c / N % width false = i%P/N ∧
      rect count i h c % N = i%P%N := by
    rw [show width false=15 by rfl]
    unfold N P at *;omega
  have hr (x : Memory) (p : ℕ) : read false x p (tower false (i%P/N)) (i%P%N) = x (p*P+i%P) := by
    rw [read_at _ _ _ ht]
    refine congrArg x ?_
    simp only [offset,show width false=15 by rfl,N,P];omega
  have hu : rect count i h c / P * P + i%P = rect count i h c := by unfold P at *;omega
  simp only [rectangle,store,he.1,he.2.1,he.2.2,batch,hr,hu,hb,hj]

theorem rect_spectrum {left right old : Memory} {A B : Fin 30 → Compact.R calendar}
    {C : Compact.R calendar} (hj : j < 60)
    (hx : ∀ k : Fin 30, Spectrum false (read false left (b*30+k)) (A k))
    (hy : ∀ k : Fin 30, Spectrum false (read false right (j*30+k)) (B k))
    (hv : Spectrum false (read false old (b*60+j)) C) :
    Spectrum false (read false (rectangle left right old) (b*60+j))
      ((∑ k, negacyclicMul (A k) (B k)) + C) := by
  apply Spectrum.store
  rw [show (b*60+j)/60=b by omega,show (b*60+j)%60=j by omega]
  exact Spectrum.batchDot hx hy hv le_rfl

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing

import PE.ExpLUT.Practical.PackedSampler.Base

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

/-- A slot's square workspace. Its strict upper triangle is arbitrary. -/
abbrev Square := ℕ → ℕ → C
def squareAddr (s i j : ℕ) := s*(M*M)+i*M+j

def corner (x : Square) (b : ℕ) (n : ℕ) : MatC n := fun i j =>
  x (b+i.val) (b+j.val)

/-- The first barrier separates division from the rank-one updates. -/
def publish (x : Square) (b : ℕ) : Square := fun i j =>
  if b< i ∧ j=b then (x i j).over (x b b).re else x i j

def rawUpdate (y : Square) (b i j : ℕ) :=
  let v := (y i b).scale (y b b).re
  (y i j).minus (v.times (y j b).star)

def update (y : Square) (b : ℕ) : Square := fun i j =>
  if b<j ∧ j≤ i then
    let z := rawUpdate y b i j
    if i=j then realC z.re else z
  else y i j

def pivotStep (x : Square) (b : ℕ) := update (publish x b) b

theorem publish_eq (x : Square) (b : ℕ) (i : Fin n) :
    publish x b (b+i.succ.val) b = divided (corner x b (n+1)) i := by
  simp only [publish,Fin.val_succ,divided,corner,Fin.val_zero,add_zero,
    show b<b+(i.val+1) by omega,ite_true,and_self]

theorem update_eq (x : Square) (b : ℕ) (i j : Fin n) :
    rawUpdate (publish x b) b (b+i.succ.val) (b+j.succ.val) =
      rankOne (corner x b (n+1)) i j := by
  rw [rawUpdate,publish_eq,publish_eq,rankOne]
  simp only [publish,corner,Fin.val_succ,Fin.val_zero,add_zero,lt_self_iff_false,false_and,
    ite_false,show b+(j.val+1) ≠ b by omega,and_false]

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler

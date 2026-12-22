import PE.ExpLUT.Practical.CircuitUniformCoordinates
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Binary
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open Turing.MultiTapeTM ComputableTidilyInPolyTime
open Tables
variable {A : Type} {E : A ↪ List Bool}

open Param (bits Rotation)
variable {p : Params} {J : KeyNet.InputData p}

theorem atBit_eq (u : Rotation J) {d : ℕ} (e : u.point = roots p d)
    (l : Fin (Rotation.count J)) :
    atBit p.n d J.data.bits l.val = Rotation.wire u l := by
  let x := (finProdFinEquiv (m := p.n*p.n) (n := 2*(2*J.data.bits))).symm l
  let q := (finProdFinEquiv (m := p.n) (n := p.n)).symm x.1
  let b := (finProdFinEquiv (m := 2) (n := 2*J.data.bits)).symm x.2
  let c := (finProdFinEquiv (m := 2) (n := J.data.bits)).symm b.2
  change (component (coordinates p.n d q.1.val q.2.val) b.1.val c.1.val).testBit c.2.val =
    (u.word q.1 q.2 b.1 c.1).testBit c.2.val
  rw [coordinates_eq,←e]
  rfl

theorem build_eq (u : Rotation J) {d : ℕ} (e : u.point = roots p d) :
    build p.n d J.data.bits = bits Rotation.wire u := by
  apply List.ext_getElem
  · unfold build bits
    rw [List.length_map,List.length_range,List.length_ofFn]
    rfl
  intro i h l
  unfold build at h ⊢
  unfold bits at l ⊢
  rw [List.getElem_map,List.getElem_range,List.getElem_ofFn]
  exact atBit_eq u e ⟨i,by simpa only [List.length_ofFn] using l⟩

@[simp] theorem build_length (n d k : ℕ) : (build n d k).length = n*n*(2*(2*k)) := by
  simp [build]

end ExpLUTSaved.Uniform.Binary

import PE.ExpLUT.FFTTimeline
import PE.ExpLUT.FlatFold

/-! # Interleaving tier boundaries with ordinary butterfly rounds -/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Timeline
open SigabaNeo SigabaNeo.Circuit Cslib Dim Stripes Stripes.Grid FlatTree
open FlatPass (rows exec merge)
open Sweep (oldCount newCount changeLevel)

variable {D : Dims} {R L n d j : ℕ} {g : Shape} {x z : Mem D}

def beginData (R : ℕ) (inv : Bool) (g : Shape) (x : Mem D) : Mem D :=
  if inv then FlatPack.moves R (GapRotate.mirror (FlatPass.cols g) (FlatPass.cols g + rows g))
      (GapRotate.inject R g x)
  else GapRotate.prepare R g x

def endData (R : ℕ) (inv : Bool) (g : Shape) (c : RotatePlanes.Plane) (y x : Mem D) : Mem D :=
  if inv then FlatFold.packed D R g x
  else GapRotate.compress R g (PostRanges.negate R g c y x)

def accumulated (R : ℕ) (inv : Bool) (g : Shape) (x : Mem D) (k : ℕ) :=
  exec ((List.range k).flatMap (merge (2^R) (FlatPass.cols g)))
    ((fun _ => false,beginData R inv g x),fun _ => 0)

theorem accumulated_succ (inv : Bool) (k : ℕ) :
    accumulated R inv g x (k+1) =
      exec (merge (2^R) (FlatPass.cols g) k) (accumulated R inv g x k) := by
  simp [accumulated,List.range_succ,FlatPass.exec_append]

def finish (R : ℕ) (inv : Bool) (g : Shape) (x : Mem D) : Mem D :=
  let b := accumulated R inv g x (rows g)
  endData R inv g b.1.1 b.2 b.1.2

theorem inverse_data (R : ℕ) (g : Shape) (x : Mem D) :
    (accumulated R true g x (rows g)).1.2 =
      FlatPass.applyPass D R (fun _ => false) (fun _ => 0) g true (GapRotate.inject R g x) := by
  simp only [FlatPass.applyPass,FlatPass.schedule,FlatPass.rounds,List.append_nil,ite_true,
    FlatPass.exec_append,GapRotate.pass_mirror,accumulated,beginData]

theorem finish_correct (inv : Bool) (hR : g.e+3 ≤ R)
    (hp : 8*g.cells ≤ 2^R) (hL : g.child.cells ≤ FlatTree.width n)
    (hx : Has x 0 (oldCount inv g) z) :
    Has (finish R inv g x) 0 (newCount inv g) (changeLevel D n inv g z) := by
  have area : g.count*(g.p.T*g.p.P) ≤ 2^R := by rw [Shape.grid]; exact hp
  have room := FlatPack.Room.of_grid hR area
  cases inv with
  | false =>
    change Has _ 0 g.child.cells (down D (FlatTree.width n) g z)
    have step := GapRotate.fused_forward room hL (fun _ => false) (fun _ => 0)
      (x := x) (z := z) hx
    rw [GapRotate.butterflies,FlatPass.exec_append] at step
    exact step
  | true =>
    have bound : g.cells ≤ FlatTree.width n := by rw [Shape.twice] at hL; omega
    let y := FlatPass.applyPass D R (fun _ => false) (fun _ => 0) g true (GapRotate.inject R g x)
    have eq := GapRotate.backward room bound
      (FlatPass.implements D area (fun _ => false) (fun _ => 0) true)
      (x := x) (y := z) hx
    simp only [finish,endData,ite_true,inverse_data]
    change Has (FlatFold.packed D R g y) 0 g.cells (up D (FlatTree.width n) g z)
    rw [← eq]
    intro i hi
    rw [zero_add]
    exact FlatFold.packed_at D hR hp bound y hi

def entryData (R : ℕ) (inv : Bool) (g : Shape) (j : ℕ) (x : Mem D) :=
  if j = 0 then beginData R inv g x else x

def pulse (R : ℕ) (inv : Bool) (g : Shape) (j : ℕ) (x : Mem D)
    (c : RotatePlanes.Plane) (y : Mem D) : Mem D :=
  let b := exec (merge (2^R) (FlatPass.cols g) j) ((c,entryData R inv g j x),y)
  if g.e = 3 then x
  else if j+1 = rows g then endData R inv g b.1.1 b.2 b.1.2 else b.1.2

def partialData (R : ℕ) (inv : Bool) (g : Shape) (x : Mem D) (j : ℕ) :=
  if j = 0 then x else if j = rows g then finish R inv g x
  else (accumulated R inv g x j).1.2

theorem partial_zero (R : ℕ) (inv : Bool) (g : Shape) (x : Mem D) :
    partialData R inv g x 0 = x := by simp [partialData]

theorem partial_last (R : ℕ) (inv : Bool) (g : Shape) (x : Mem D) :
    partialData R inv g x (rows g) = finish R inv g x := by simp [partialData,rows]

theorem partial_succ (inv : Bool) (hg : 4 ≤ g.e) (hj : j < rows g) :
    let a := accumulated R inv g x j
    pulse R inv g j (partialData R inv g x j) a.1.1 a.2 =
      partialData R inv g x (j+1) := by
  have enter : entryData R inv g j (partialData R inv g x j) =
      (accumulated R inv g x j).1.2 := by
    cases j with
    | zero => rfl
    | succ j => simp only [partialData,entryData,hj.ne,
        Nat.succ_ne_zero,ite_false]
  simp only [pulse,enter,show g.e ≠ 3 by omega,ite_false]
  have ax := accumulated_succ (R := R) (g := g) (x := x) inv j
  simp only [partialData,Nat.succ_ne_zero,ite_false]
  rw [ax]
  split
  · rename_i h
    rw [← ax,h]
    rfl
  · rfl

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Timeline

import PE.ExpLUT.Practical.IR.WordCanonical

/-! The PEIR half-angle and quadrant program computes the very same signed roots as the profile, including canonical zero. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

namespace Word
open _root_.ExpLUT.LDL

open FixedPoint FastTransform


abbrev ScalarRoot := _root_.ExpLUT.LDL.primitive
abbrev RootTable := _root_.ExpLUT.LDL.table
abbrev QPower := _root_.ExpLUT.LDL.power

theorem lift_one : Lift one FastWords.q1 := lift_int (a:=1) (by decide)

theorem lift_half : Lift _root_.ExpLUT.LDL.half (FastWords.fraction (FastWords.limb (2^63))) :=
  fun _ => ⟨rfl,rfl⟩

theorem halfStep_lift {x : Q} {y : FastWords.Q} (r : Lift x y) :
    Lift (value (halfStep x)) (FastWords.halfRoot y) :=
  (r.times lift_half).zero_root (canonical_checked _ _)

theorem primitive_lift (d : ℕ) : Twins (value (ScalarRoot d)) (FastWords.primitiveC d) := by
  induction d with
  | zero => exact ⟨lift_zero,lift_one⟩
  | succ d ih =>
    rw [ScalarRoot,_root_.ExpLUT.LDL.primitive,value_seq,FastWords.primitiveC]
    exact ⟨halfStep_lift (lift_one.plus ih.re),halfStep_lift (lift_one.minus ih.re)⟩

theorem quadrant_lift (d i : ℕ) :
    Twins (QPower (value (ScalarRoot d)) i) (FastWords.firstQuad d i) := by
  induction i with
  | zero => exact ⟨lift_one,lift_zero⟩
  | succ i ih =>
    rw [QPower,_root_.ExpLUT.LDL.power,FastWords.firstQuad]
    exact ih.product (primitive_lift d)

theorem turn_lift {z : C} {w : FastWords.C} (h : Twins z w) (i : ℕ) :
    Twins (rot z i) (FastWords.turn w i) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [_root_.ExpLUT.LDL.rot,FastWords.turn]; exact ⟨ih.im.neg,ih.re⟩

def CanonC (z : C) := Canon z.re ∧ Canon z.im

theorem quadrant_canon (u : C) (i : ℕ) : CanonC (QPower u i) := by
  cases i with
  | zero => exact ⟨canonical_checked _ _,fun _ => rfl⟩
  | succ i =>
    rw [QPower,_root_.ExpLUT.LDL.power]
    exact ⟨canonical_checked _ _,canonical_checked _ _⟩

theorem rot_canon {z : C} (h : CanonC z) (i : ℕ) : CanonC (rot z i) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [_root_.ExpLUT.LDL.rot]; exact ⟨canon_negate _,ih.1⟩

theorem table_lift {n d : ℕ} (h : 2 ≤ n) (i : ℕ) :
    Twins (value (RootTable n d) i) (FastWords.tableC n d i) := by
  rw [RootTable,table_value h]
  exact turn_lift (quadrant_lift _ _) _

theorem table_words {n d : ℕ} (hd : d ≤ 14) (hn : n = 2^(d+1)) :
    value (RootTable n d) = fun i => fromPair (rawRoots n d i) := by
  have h : 2 ≤ n := by
    rw [hn,pow_succ]
    have : 0 < 2^d := by positivity
    omega
  funext i
  have l := table_lift (d:=d) h i
  have e := FastWords.table_rel hd hn i
  rw [← raw_roots] at e
  have c : CanonC (value (RootTable n d) i) := by
    rw [RootTable,table_value h]
    exact rot_canon (quadrant_canon _ _) _
  exact congrArg₂ C.mk (l.re.word c.1 _ e.re) (l.im.word c.2 _ e.im)

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR

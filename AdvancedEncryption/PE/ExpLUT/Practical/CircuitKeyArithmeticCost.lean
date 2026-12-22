import PE.ExpLUT.Practical.CircuitKey

/-! Width-sensitive gate bounds. Multiplication is quadratic, the bitwise
quotient and square-root searches take at most cubic work. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.KeyNet
open EncNet Net RingNet SigabaNeo SigabaNeo.Encode CoinLoader.Gates FinitePE
open CDT.Moving SpectralSampler PreimageSampling
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

namespace Bounds
variable {d : ℕ} {K M F : ℕ → ℕ}
local notation "cn" => PolyCost.const

theorem polyRows {n u : ℕ → ℕ} {a b : ℕ}
    (x : PolyCost n a) (y : PolyCost u b) :
    PolyCost (fun i => rows (n i) (u i)) (a+b) := by
  exact ((x.mul y).add x).weaken (max_le le_rfl (Nat.le_add_right _ _))


theorem polyStep {k : ℕ → ℕ} (hk : PolyCost k d) :
    PolyCost (fun i => modStep (k i)) d :=
  (((((hk.add (PolyCost.const 1)).mul (PolyCost.const 5)).add
    ((hk.add (PolyCost.const 2)).mul (PolyCost.const 5))).add
      ((hk.add (PolyCost.const 1)).mul (PolyCost.const 4))).add
        ((hk.add (PolyCost.const 1)).mul (PolyCost.const 3))).weaken (by simp)

theorem polyAdd {k : ℕ → ℕ} (hk : PolyCost k d) :
    PolyCost (fun i => addCost (k i)) (2*d) :=
  (((hk.add (PolyCost.const 1)).mul (PolyCost.const 5)).add
    ((hk.add (PolyCost.const 1)).mul (polyStep hk))).weaken (by simp; omega)

theorem polyMul {k : ℕ → ℕ} (hk : PolyCost k d) :
    PolyCost (fun i => mulCost (k i)) (2*d) :=
  ((hk.mul ((hk.add hk).mul (PolyCost.const 8))).add ((hk.add hk).mul (polyStep hk))).weaken (by simp; omega)

theorem coeffPoly {B : ℕ → Noise.Config} {k : ℕ → ℕ}
    (hc : PolyCost (fun i => CDT.shift (Noise.params (B i))) d) (hk : PolyCost k d) :
    PolyCost (fun i => coeffCost (B i) (k i)) (2*d) := by
  have hw := hc.add (PolyCost.const 10)
  have hb := hw.add (PolyCost.const 3)
  have ht := (hw.add (PolyCost.const 65)).add (PolyCost.const 129)
  have hs := ((PolyCost.const (65*3)).add ((hw.add (PolyCost.const 65)).mul
    (PolyCost.const 5))).add ((hw.add (PolyCost.const 65)).mul (ht.mul (PolyCost.const 8)))
  have mass := (((ht.mul ((ht.add ht).mul (PolyCost.const 8))).add
    (PolyCost.const (70*CDT.fCost))).add (ht.mul (PolyCost.const 4))).add (PolyCost.const (64*3))
  have attempt := ((((((PolyCost.const CDT.tableCost).add (hw.mul (PolyCost.const 5))).add
    (hs.add mass)).add (PolyCost.const CDT.acceptCost)).add (PolyCost.const (2*3))).add
    (hb.mul (PolyCost.const 5))).add (hb.mul (PolyCost.const 3))
  have batch := (PolyCost.const 128).mul
    ((attempt.add (hb.mul (PolyCost.const 4))).add (hb.mul (PolyCost.const 3)))
  have hu : PolyCost (fun i => Noise.unitCost (B i)) (2*d) :=
    ((batch.add ((hb.mul (PolyCost.const 4)).add (hb.mul (PolyCost.const 3)))).weaken (b := 2*d) (by simp; omega)).mono
      fun i => by unfold Noise.unitCost; split; exact Nat.zero_le _; exact le_rfl
  have ms := polyStep hk
  have plus := polyAdd hk
  have times := polyMul hk
  exact ((((hu.add (hb.mul (PolyCost.const 4))).add (hb.mul ms)).add
    (times.add plus)).add (hk.mul (PolyCost.const 3))).weaken (by simp; omega)
theorem sub (k : PolyCost K d) : PolyCost (fun i => subN (K i)) d :=
  ((((k.add ((k.add (cn 1)).mul (cn 5))).add ((k.add (cn 2)).mul (cn 5))).add
    (k.mul (cn 4))).add (k.mul (cn 3))).weaken (by simp)

theorem add (k : PolyCost K d) : PolyCost (fun i => addI (K i)) d := by
  have a := k.add (cn 1)
  have b := a.mul (cn 5)
  exact ((b.add b).add ((sub a).add (sub a))).weaken (by simp)

theorem centered (k : PolyCost K d) : PolyCost (fun i => fromMod (K i)) d := by
  have a := k.add (cn 1)
  exact (((k.mul (cn 4)).add (a.mul (cn 3))).add ((sub a).add (sub a))).weaken (by simp)

theorem cast (k : PolyCost K d) (m : PolyCost M d) :
    PolyCost (fun i => toMod (K i) (M i)) (2*d) := by
  have a := k.mul (polyStep m)
  exact ((a.add a).add ((polyMul m).add (polyAdd m))).weaken (by omega)

theorem mul (k : PolyCost K d) (m : PolyCost M d) :
    PolyCost (fun i => mulI (K i) (M i)) (2*d) := by
  have a := k.mul ((k.add m).mul (cn 8))
  have b := (a.add a).add (((k.add m).add (cn 1)).mul (cn 5))
  exact (b.add b).weaken (by simp; omega)

theorem cmp (k : PolyCost K d) : PolyCost (fun i => cmpN (K i)) (2*d) := by
  have a := k.add (cn 1)
  exact ((a.mul ((a.add a).mul (cn 8))).add ((a.add a).mul (cn 4))).weaken (by simp; omega)

theorem quo (k : PolyCost K d) : PolyCost (fun i => quoI (K i)) (3*d) := by
  have a := k.add (cn 1)
  have b := (((cmp k).add (k.mul (cn 4))).add (a.mul (cn 4))).add (cn 2)
  have c := k.mul (((a.mul (cn 5)).add b).add (a.mul (cn 3)))
  have t := (c.add c).add (a.mul (cn 5))
  exact (t.add t).weaken (by simp; omega)

theorem root (k : PolyCost K d) : PolyCost (fun i => sqrtI (K i) 64) (3*d) := by
  have a := (cn 64).add k
  have b := a.add (cn 1)
  exact (a.mul (((b.mul (cn 5)).add (cmp a)).add (b.mul (cn 3)))).weaken (by simp; omega)

theorem scale (k : PolyCost K d) (m : PolyCost M d) :
    PolyCost (fun i => scaleC (K i) (M i)) (2*d) :=
  ((mul k m).add (mul k m)).weaken (by simp)
theorem times (k : PolyCost K d) (m : PolyCost M d) :
    PolyCost (fun i => timesC (K i) (M i)) (2*d) := by
  have a := (scale k m).add (add (k.add m))
  exact (a.add a).weaken (by simp; omega)
theorem plus (k : PolyCost K d) (m : PolyCost M d) :
    PolyCost (fun i => addC (K i) (M i)) d := by
  have a := add (k.max m)
  exact (a.add a).weaken (by simp)
theorem sum {a : ℕ} (n : PolyCost F 0) (k : PolyCost K d) (m : PolyCost M a) :
    PolyCost (fun i => sumC (F i) (K i) (M i)) (max a d) := by
  have b := n.mul ((cn 0).add (add (k.add n)))
  exact ((n.mul m).add (b.add b)).weaken (by simp)
theorem factors (k : PolyCost K d) (m : PolyCost M 0) :
    PolyCost (fun i => factorCost (K i) (M i)) (3*d) := by
  have a : PolyCost (fun i => divWidth (K i)) d := ((cn 64).add k).weaken (by simp)
  have b := (a.add k).weaken (b := d) (by simp)
  have c := ((b.add a).add (cn 1)).weaken (b := d) (by simp)
  have u := ((((cn 0).add (cn 0)).add (scale a k)).add (cn 0)).add (times b a)
  have e := ((cn 0).add u).add (plus k c)
  exact (m.mul ((m.mul ((quo a).add (quo a))).add (m.mul (m.mul e)))).weaken (by simp; omega)

end Bounds

end
end ExpLUTSaved.KeyNet

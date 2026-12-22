import PE.ExpLUT.Practical.CircuitUniformSamplerSize
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Portable
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 400000
set_option maxRecDepth 6000

open Batch Batch.Macro
open Turing.MultiTapeTM ComputableTidilyInPolyTime
open ExpLUTSaved.Recipe (Table)
open Assembler (Op truth)
variable {A B : Type} {E : A ↪ List Bool} {F : B ↪ List Bool}

namespace Size
variable {a b c d e : ℕ} {m n r u v : ℕ → ℕ}
local notation "cn" => PolyCost.const

open FinitePE
open ExpLUTSaved.Uniform.KeyNet ExpLUTSaved.Uniform.EncNet ExpLUTSaved.Uniform.RingNet
open ExpLUTSaved.KeyNet.Bounds
open Moving
variable {P : ℕ → Params} (H : ∀ i, FinitePE.Fits (P i))
  {K D : ℕ → ℕ} (k : PolyCost K d) (w : PolyCost D d)

def scale (x : ℚ) := CDT.shift (Noise.params ⟨x,FinitePE.factors,none⟩)
open Variable
open ExpLUTSaved.Uniform.SetupNet (small large singles doubles anchorsCost finalCost)
variable (trap : PolyCost (fun i => scale (P i).sigmaT) d)
  (err : PolyCost (fun i => scale (P i).sigmaChi) d)

include H
include trap in
theorem setup_work : PolyCost (fun i => 0+Setup.work (P i)+1) (2*d) := by
  have j := ExpLUTSaved.dimensions H
  have fee := gaussian (B := fun i => ⟨(P i).sigmaT,FinitePE.factors,none⟩)
    trap ((bounded H (fun p _ => small p)).weaken (Nat.zero_le d))
  have x := polyRows j.left (polyRows j.tau (polyRows j.n fee))
  have b := bounded H (fun p _ =>
    singles p p.mBar + (SetupNet.anchorsCost p + (singles p 2 +
      (doubles p (FinitePE.m p) + (doubles p (FinitePE.helpers p) +
        (singles p (p.ell*FinitePE.m p) + (SetupNet.finalCost p + 0 + 1) + 1) + 1) + 1) + 1) + 1) + 1)
  exact (((cn 0).add ((x.add b).add (cn 1))).add (cn 1)).weaken (by simp)

include err in
theorem enc_work : PolyCost (fun i => Encryption.work (H i)) (2*d) := by
  have j := ExpLUTSaved.dimensions H
  let B := fun i => EncNet.config (P i) FinitePE.factors
  have f := polyRows j.n (gaussian (B := B) err ((bounded H (fun p _ => small p)).weaken (Nat.zero_le d)))
  have g := polyRows j.n (gaussian (B := B) err ((bounded H (fun p _ => large p)).weaken (Nat.zero_le d)))
  have x := bounded H (fun p h => pkRead p+attrRead p+verifyCost (ExpLUTSaved.EncNet.input h).bits)
  have y := bounded H (fun p _ => ternaryCost p)
  have z := bounded H (fun p _ => EncNet.bodyCost p)
  have o := cn 1
  have b := ((polyRows j.companions g).add (cn 0)).add o
  have c := ((polyRows (j.ell.mul ((cn 2).mul j.tau)) f).add b).add o
  have t := ((polyRows j.helpers f).add c).add o
  have w := ((polyRows ((cn 2).mul j.tau) f).add t).add o
  have u := ((polyRows (j.left.add j.tau) g).add ((f.add w).add o)).add o
  have a := (y.add u).add o
  exact ((x.add ((a.add z).add o)).add o).weaken (by simp)

theorem coins_enc : PolyCost (fun i => FinitePE.encBits (P i)) 0 := by
  have y := bounded H (fun p _ => p.n*FinitePE.ub + (p.mB+1+FinitePE.m p+helpers p+
    p.ell*FinitePE.m p+companions p)*p.n*FinitePE.db)
  apply y.mono
  intro i
  change FinitePE.encBits (P i) ≤ (P i).n*FinitePE.ub +
    ((P i).mB+1+FinitePE.m (P i)+helpers (P i)+(P i).ell*FinitePE.m (P i)+companions (P i))*
       (P i).n*FinitePE.db
  unfold FinitePE.encBits
  split <;> omega

include trap in
theorem setup_size : Short encBlock
    (fun i => (⟨setupBits (P i),0,Setup.kernel (H i)⟩ : Block)) (2*(2*d)) := by
  have a : PolyCost (fun i => setupBits (P i)) 0 := bounded H (fun p _ => setupBits p)
  have k := bounded H (fun _ h => (masterCode h).bits)
  exact body (x := fun i => Setup.kernel (H i)) (a.weaken (Nat.zero_le _)) ((cn 0).weaken (Nat.zero_le _))
    (setup_work H trap) ((cn (70*64)).weaken (Nat.zero_le _)) (k.weaken (Nat.zero_le _))
    (fun i => limits_body (Setup.full (H i)) FinitePE.factors)

include err in
theorem enc_size : Short encBlock
    (fun i => (⟨FinitePE.encBits (P i),(ExpLUTSaved.EncNet.input (H i)).bits,
      Encryption.kernel (H i)⟩ : Block)) (2*(2*d)) := by
  have a := bounded H (fun _ h => (ExpLUTSaved.EncNet.input h).bits)
  have k := bounded H (fun _ h => (ctCode h).bits)
  exact body (x := fun i => Encryption.kernel (H i)) ((coins_enc H).weaken (Nat.zero_le _))
    (a.weaken (Nat.zero_le _)) (enc_work H err) ((cn (70*64)).weaken (Nat.zero_le _))
    (k.weaken (Nat.zero_le _)) (fun i => limits_body (Encryption.full (H i)) FinitePE.factors)

end Size
end ExpLUTSaved.Uniform.Portable

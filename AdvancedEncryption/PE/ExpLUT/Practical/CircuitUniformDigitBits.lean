import PE.ExpLUT.Practical.CircuitUniformSweep
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace RationalTape.Auto
open Turing.MultiTapeTM ComputableTidilyInPolyTime
open Tables
open PreimageSampling FixedPoint
open ExpLUTSaved.KeyNet (gpvWidth)
open ExpLUTSaved.CDT (U)
variable {A : Type} {E : A ↪ List Bool}
variable {p : Params} {n b d i j s : A → ℕ} {q : A → List ℕ}

def sh (u : ℕ) := if u/U < 8 then 0 else (u/U).log2

theorem sh_pt (hs : Bin E s) : Unary E (fun x => sh (s x)) := by
  have a := binary_div' hs (const U)
  simp only [sh,Nat.log2_eq_log_two]
  exact ite_decide (binary_lt' a (const 8)) (const 0) (binary_log_two.comp a)

def digits (qs : List ℕ) (d β s : ℕ) :=
  sweep qs.length fun i => sweep d fun j => sh (width β d (qs.getD i 0) j s)

theorem digits_pt (hq : ComputableTidilyInPolyTime q E (encList encNat))
    (hd : Unary E d) (hb : Bin E b) (hs : Bin E s) :
    Unary E (fun x => digits (q x) (d x) (b x) (s x)) := by
  unfold digits
  apply sweep_pt ((length_list _).comp hq)
  apply sweep_pt (hd.comp (fst _ _))
  have h := (listGetD (encA := encNat) 0).comp (prod (hq.comp (fst _ encUnary)) (snd _ _))
  exact sh_pt (width_pt (hb.comp (by fun_prop)) (hd.comp (by fun_prop))
    (h.comp (fst _ _)) (snd _ _) (hs.comp (by fun_prop)))

theorem sh_eq (x : ℚ) : sh (q64 (pair x)).toNat =
    CDT.shift (Noise.params ⟨x,fun _ => 0,none⟩) := by
  have e : (q64 (pair x)).toNat = ⌊x * U⌋₊ := by
    rw [sigma_eq,←Int.floor_toNat]; rfl
  rw [e]; rfl

theorem digits_eq (g : ℚ) (h : FinitePE.Fits p) :
    digits p.qPrimes p.digitsPerLimb p.betaG (q64 (pair g)).toNat =
      Finset.univ.sup (fun e => CDT.shift ⟨0,Tables.digit p g e,fun _ => 0⟩) := by
  unfold digits
  apply le_antisymm
  · rw [sweep_iff]
    intro i
    rw [sweep_iff]
    intro j
    let e : GPV.Event p := (i,⟨0,h.hn⟩,j)
    exact (congrArg sh (width_eq p g e)).le.trans (Finset.le_sup
      (f := fun u => CDT.shift ⟨0,Tables.digit p g u,fun _ => 0⟩) (Finset.mem_univ e))
  · apply Finset.sup_le
    intro e _
    change sh (Tables.digit p g e) ≤ _
    rw [←width_eq]
    let F := fun i j => sh (width p.betaG p.digitsPerLimb (p.qPrimes.getD i 0) j (q64 (pair g)).toNat)
    have a := (sweep_iff _ _ (fun i => sweep p.digitsPerLimb (F i))).mp le_rfl e.1
    exact (sweep_iff _ _ (F e.1)).mp a e.2.2

theorem rot_bits (h : FinitePE.Fits p) (i m : ℕ) (g r : ℚ) :
    (Tables.data p i g r m).rotBits = 65 := by
  refine le_antisymm (Finset.sup_le fun j _ => Finset.sup_le fun k _ => Binary.small_roots h i j k) ?_
  let j : Fin p.n := ⟨0,h.hn⟩
  have e : Binary.height (roots p i j j) = 65 := by
    rw [←Binary.coordinates_eq]
    simp only [Binary.coordinates,j,Nat.mul_zero,Nat.zero_mod,Nat.zero_div,turn,Binary.power,
      Function.iterate_zero_apply]
    decide
  rw [←e]
  change Binary.height (roots p i j j) ≤
    Finset.univ.sup fun x => Finset.univ.sup fun y => Binary.height (roots p i x y)
  exact (Finset.le_sup (f := fun y => Binary.height (roots p i j y)) (Finset.mem_univ j)).trans
    (Finset.le_sup (f := fun x => Finset.univ.sup fun y => Binary.height (roots p i x y)) (Finset.mem_univ j))

end RationalTape.Auto
end ExpLUTSaved.Uniform

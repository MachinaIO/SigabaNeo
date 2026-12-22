import PE.ExpLUT.Practical.CircuitUniformScaleBits

/-! The GPV sampler register matrix is computed from the actual prime
list and norm formula. There is no list of precomputed digit constants. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.RationalTape
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open Turing.MultiTapeTM ComputableTidilyInPolyTime
open Tables Binary
open Calibrated (Request Setting realPins scalePins choiceCount matrix spread)
open PreimageSampling FixedPoint
open Param (bits Rotation)
variable {A : Type} {E : A ↪ List Bool}

def cell (n b d β : ℕ) (qs : List ℕ) (s i : ℕ) :=
  let l := d * choiceCount b
  let q := qs.getD (i / (n*l)) 0
  let j := (i % (n*l)) % l
  slot (width β d q (j / choiceCount b) s) (j % choiceCount b)

def grid (n b d β : ℕ) (qs : List ℕ) (s : ℕ) :=
  (List.range (qs.length * (n * (d * choiceCount b)))).map (cell n b d β qs s)

variable {n b d β i s : A → ℕ} {qs : A → List ℕ}
theorem cell_pt (hn : Unary E n) (hb : Unary E b) (hd : Unary E d)
    (ha : Bin E β) (hq : ComputableTidilyInPolyTime qs E (encList encNat))
    (hs : Bin E s) (hi : Unary E i) :
    ComputableTidilyInPolyTime
      (fun x => cell (n x) (b x) (d x) (β x) (qs x) (s x) (i x)) E encBool := by
  have w : Unary E (fun x => choiceCount (b x)) := by unfold choiceCount Unary at *; fun_prop
  have l : Unary E (fun x => d x * choiceCount (b x)) := by unfold Unary at *; fun_prop
  have r : Unary E (fun x => n x * (d x * choiceCount (b x))) := by unfold Unary at *; fun_prop
  have q := (listGetD (encA := encNat) 0).comp (prod hq (div_u hi r))
  have j := mod_u (mod_u hi r) l
  exact slot_pt (width_pt ha hd q (div_u j w) hs) (mod_u j w)

theorem grid_pt (hn : Unary E n) (hb : Unary E b) (hd : Unary E d)
    (ha : Bin E β) (hq : ComputableTidilyInPolyTime qs E (encList encNat))
    (hs : Bin E s) :
    ComputableTidilyInPolyTime
      (fun x => grid (n x) (b x) (d x) (β x) (qs x) (s x)) E encBits := by
  have count : Unary E (fun x => (qs x).length) := (length_list encNat).comp hq
  unfold grid
  apply mapBits
  · unfold Num Unary choiceCount at *; fun_prop
  · exact cell_pt (hn.comp (fst _ _)) (hb.comp (fst _ _)) (hd.comp (fst _ _))
      (ha.comp (fst _ _)) (hq.comp (fst _ _)) (hs.comp (fst _ _)) (snd _ _)

variable {p : Params}
theorem cell_eq (b : ℕ) (g : ℚ) (x : GPV.Event p → CDT.Params)
    (e : ∀ a, (x a).sigma = digit p g a) (i : Fin (spread p b)) :
    cell p.n b p.digitsPerLimb p.betaG p.qPrimes (q64 (pair g)).toNat i.val =
      matrix p b x i := by
  let r := (finProdFinEquiv (m := p.qPrimes.length)
    (n := p.n * (p.digitsPerLimb * choiceCount b))).symm i
  let j := (finProdFinEquiv (m := p.n) (n := p.digitsPerLimb * choiceCount b)).symm r.2
  let t := (finProdFinEquiv (m := p.digitsPerLimb) (n := choiceCount b)).symm j.2
  let a : GPV.Event p := (r.1,j.1,t.1)
  change slot (width p.betaG p.digitsPerLimb (p.qPrimes.getD a.1.val 0)
      a.2.2.val (q64 (pair g)).toNat) t.2.val = scalePins b (x a) t.2
  rw [width_eq,←e,slot_eq]

theorem grid_eq (b : ℕ) (g : ℚ) (x : GPV.Event p → CDT.Params)
    (e : ∀ a, (x a).sigma = digit p g a) :
    grid p.n b p.digitsPerLimb p.betaG p.qPrimes (q64 (pair g)).toNat =
      bits (matrix p b) x := by
  apply List.ext_getElem
  · unfold grid Param.bits
    rw [List.length_map,List.length_range,List.length_ofFn]; rfl
  intro i h l
  unfold grid at h ⊢
  unfold Param.bits at l ⊢
  rw [List.getElem_map,List.getElem_range,List.getElem_ofFn]
  exact cell_eq b g x e ⟨i,by simpa only [List.length_ofFn] using l⟩

end ExpLUTSaved.Uniform.RationalTape

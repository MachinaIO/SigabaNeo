import PE.ExpLUT.Practical.FastWords.Descending
import PE.ExpLUT.Practical.FastWords.SampleG
import PE.ExpLUT.Practical.FastWords.Bytes
import PE.ExpLUT.Practical.FastWords.Lanes
import PE.ExpLUT.Practical.FastWords.Host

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
open BlockSampler BlockSampler.IntegerTable
variable {w : Inputs}

theorem SafeTable.draw_limit {x s : Q} {A : Parameters} (h : SafeTable x s A) {z : ℤ}
    (hz : some z ∈ (draw (table A h.valid)).support) : |z| < 2^61 := by
  refine ConcreteRange.draw_range A h.valid ?_ h.high hz
  have := h.bound
  norm_num [unit]
  rw [← Int.natCast_natAbs]
  omega

theorem seed_cast (g : Geometry P) {z : ℤ}
    (hz : some z ∈ (draw ((generated P factors g.initialized).seed)).support) :
    (z : ZMod (2*P.seedCut+1)).valMinAbs = z ∧ |z| ≤ 24*2^48 := by
  have h := ConcreteRange.seed_range _ g.initialized.seed hz
  have := g.initialized.seed_range
  let : NeZero (2*P.seedCut+1) := ⟨by omega⟩
  exact ⟨(ZMod.valMinAbs_spec _ _).mpr ⟨rfl,by rw [abs_le] at h;omega,
    by rw [abs_le] at h;omega⟩,h⟩

def flatCenters (d : ℕ) (w : Inputs) (I : Input p) (P : Profile p) (x : Seeds P) (i : Coordinate p) :=
  (flatOutput d w I.T P x i).re.val

structure FullCheck (d : ℕ) (w : Inputs) (I : Input p) (P : Profile p) : Prop where
  config : Config d I P w
  geometry : Geometry P
  finished : Finished d w I P
  roots : ∀ i < 2*p.n, (tableC p.n d i).valid
  packedTrap : ∀ (j : Fin p.n) k i, storeOK (sequential d false
    (fun l => realC (integer (I.T i k l).valMinAbs)) j)
  elimination : ∀ j, loopOK (startMatrix (p := p) w (trapBuffer d I.T) j)
  packedLower : ∀ j i k, k ≤ i →
    storeOK (factorLoop (startMatrix (p := p) w (trapBuffer d I.T) j) i k)
  seeds : ∀ x i j, (seedInput d P x i j).valid
  slots : ∀ x i j, (bySlot p w (trapBuffer d I.T) (lowerBuffer p w (trapBuffer d I.T))
    (seedInput d P x) i j).valid
  outputValid : ∀ x i, (flatOutput d w I.T P x i).valid
  equality : flatCenters d w I P = rawCenters d I P
  white : SafeTable q0 (Q.int (2^48)) (seedParams weightWords)
  round : ∀ x i, SafeTable (flatOutput d w I.T P x i).re (loadQ w.rounding)
    (roundParams P weightWords (rawCenters d I P x i))

theorem full (c : Config d I P w) (g : Geometry P) : FullCheck d w I P := by
  obtain ⟨_,a⟩ := c.fit
  have f := done c
  refine ⟨c,g,f,fun i _ => (table_rel c.hi a.length i).valid,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j k i
    have he (l) := integer_eq (I.T i k l).valMinAbs
      (by rw [← Int.natCast_natAbs];have := trap_int c i k l;omega)
    simp only [sequential_forward a.length,he]
    exact f.trap j k i
  · intro j
    rw [start_eq c]
    exact loop_ok (f.pivots j)
  · intro j i k _
    rw [start_eq c,factor_loop]
    exact f.packed j i k
  · intro x i j
    rw [seed_input c]
    exact f.white x i j
  · intro x i j
    rw [by_slot c]
    exact f.apply x i j
  · intro x i
    rw [flat_eq c]
    exact f.final x i
  · funext x i
    rw [flatCenters,flat_eq c]
    exact (f.emitted x i).val
  · rw [weights_loaded.2]
    exact white_table g.initialized
  · intro x i
    rw [flat_eq c,weights_loaded.2]
    exact rounding_table c x i g.initialized

theorem FullCheck.init (h : FullCheck d w I P) (x : Seeds P) (i : Coordinate p) :
    initPass q0 (Q.int (2^48)) weightWords ∧
    initPass (flatOutput d w I.T P x i).re (loadQ w.rounding) weightWords :=
  ⟨h.white.success,(h.round x i).success⟩

theorem Call.init {v : Compact.R p} {e : GPV.Event p} {D : Draws p} {x : Q}
    (h : Call P w v e D x) : initPass x (widthWord w e) weightWords := by
  rw [weights_loaded.2]
  exact SafeTable.success h

open Cslib SigabaNeo.Encode SigabaNeo.Tape.Reject FiniteSampler

def flatScheme (d : ℕ) (w : Inputs) (I : Input p) (P : Profile p) : Scheme p :=
  { rawScheme d I P with transform := flatCenters d w I P }

def flatColumn (d : ℕ) (w : Inputs) (I : Input p) (P : Profile p) (D : Tables p) : Draw (Option (Column p)) :=
  (FiniteSampler.perturb D (flatScheme d w I P)).attempt (FiniteSampler.width * (GPV.schedule p).length) fun y =>
    let v := syndrome I y
    ((steps D v (GPV.schedule p) ⟨0,0⟩).map
      (Option.map fun z => y + stack I.T (finish P.ok v z))).read

theorem flat_column (h : FullCheck d w I P) (D : Tables p) :
    flatColumn d w I P D = rawColumn d I P D := by
  have e : flatScheme d w I P = rawScheme d I P := by
    rw [flatScheme,h.equality]
    rfl
  rw [flatColumn,e,rawColumn]

theorem flat_exact [NeZero p.q] (h : FullCheck d w I P) (D : Tables p)
    (b : List Bool) (hb : b.length = (flatColumn d w I P D).size)
    {x : Column p} (hx : (flatColumn d w I P D).read b = some x) : row I x = I.u := by
  rw [flat_column h] at hb hx
  exact raw_exact h.config.bits h.geometry.initialized.grid h.config.bound D b hb hx

end
end AdvancedEncryption.ExpLUT.Practical.FastWords

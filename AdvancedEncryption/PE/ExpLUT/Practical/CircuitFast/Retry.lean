import PE.ExpLUT.Practical.CircuitFast.Preimage

open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.KeyNet.Fast
open EncNet Net RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
open FinitePE PreimageSampling SpectralSampler FixedPoint
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m q k r u v d : ℕ} {α β : Type}
variable {p : Params} {P : Profile p} {f : BlockSampler.Factors}
  {X : S → Seeds P} {A : S → Input p} {c : S → List Bool}
open CDT.Moving DecNet
variable (h : FinitePE.Fits p) (L : Limits P k) (W : WideEnough p k)
  (z : BlockSampler.Initialized P f) (d : ℕ)
open CoinLoader.Gates Cslib.Probability Reliability
variable {K : S → PK p} {T : S → Trap p} {F : S → BP p} {Y : S → Key p}
def readCost (p : Params) (k d r : ℕ) :=
  firstCost r (columnCost p k d+checkCost p p.mB+1) (selectCost p)
def rowCost (p : Params) (k d r : ℕ) :=
  evalCost p + rows p.W (targetCost p+readCost p k d r)

include h L W z
theorem read (a : InputW p G A) (tape : Bits G (r*columnBits p) c) :
    Build G (readCost p k d r) (Col p)
      (fun t => RadixTwo.read d P (BlockSampler.generated P f z) r (A t) (c t)) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  simp only [RadixTwo.read,Extension.layer]
  apply firstNet scol (fun _ => ⟨fun _ => 0,fun _ _ => zc 0,fun _ _ => zc 0⟩)
    (columnSelect h)
  intro i D e
  exact Retry.check h (preimageNet h L W z d (sinput e a) ((blockBits tape i).up e))

theorem retryRows (a : PublicW p G K) (t : TrapW p G T) (w : Program p G F)
    (x : KeyW p G Y) (tape : Bits G (ColumnRetry.region p r) c) :
    Build G (rowCost p k d r) (Vec p.W (Col p)) (fun s =>
      (RadixTwo.rows d P (BlockSampler.generated P f z) r (F s) (K s) (T s) (Y s)).read (c s)) := by
  obtain ⟨_,l,b⟩ := evaluateNet h a zeroCT w G (Set.Subset.refl _)
  apply before l
  unfold RadixTwo.rows
  apply drawFin scol (tape.up l.sub)
  intro i D e m u
  obtain ⟨_,s,y⟩ := targetNet h ((publicParser h).stable l.sub a)
    (sv _ (sv _ (sv _ sz)) l.sub t) b (sKey l.sub x) i D e
  exact before s (read h L W z d y (u.up s.sub))


end
end ExpLUTSaved.KeyNet.Fast

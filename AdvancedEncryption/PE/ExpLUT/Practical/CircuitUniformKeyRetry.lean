import PE.ExpLUT.Practical.CircuitUniformKeySlots

/-! Whole-column rejection and independent retries at the original
target. The projection and targets are shared across attempts. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.KeyNet
open ExpLUTSaved.Uniform.EncNet ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m q k r u v : ℕ} {α β : Type}
open FinitePE PreimageSampling SpectralSampler
open ExpLUTSaved.KeyNet (Static Limits WideEnough)
open ExpLUTSaved.Uniform.Moving
open ExpLUTSaved.EncNet (Frame)
variable {p : Params} {J : InputData p} {f : BlockSampler.Factors}
  {V : S → R p} {Y : S → Draws p} {c : S → List Bool}
variable (h : FinitePE.Fits p) (L : Limits J.profile k) (W : WideEnough p k)
  (z : BlockSampler.Initialized J.profile f) {A : S → Input p}
open ExpLUTSaved.Uniform.DecNet
open ExpLUTSaved.Uniform.SetupNet (small large)
variable {K : S → PK p} {T : S → Trap p} {F : S → BP p} {X : S → Key p}
open CoinLoader.Gates Cslib.Probability
variable {a : Extension.Profile}

namespace Retry

def readCost (p : Params) (k r : ℕ) :=
  firstCost r (columnCost p k+checkCost p p.mB+1) (selectCost p)
def rowCost (p : Params) (k r : ℕ) :=
  evalCost p + rows p.W (targetCost p+readCost p k r)

theorem check_eq (x : Option (Column p)) :
    ColumnRetry.check x = x.bind (fun c => by
      classical
      exact if Extension.boundedColumn c then some c else none) := by
  classical
  cases x with
  | none => exact (ColumnRetry.check_none _).2 (by simp [Extension.badColumn])
  | some c =>
    simp only [Option.bind_some]
    by_cases l : Extension.boundedColumn c
    · rw [ite_eq_left l]; exact ColumnRetry.check_some.mpr ⟨rfl,l⟩
    rw [ite_eq_right l]
    exact (ColumnRetry.check_none _).2 (by
      rintro ⟨y,e,h⟩
      exact l ((Option.some.inj e).symm ▸ h))

include h
@[macro_inline] def check {b : S → Option (Column p)} (l : Build G u (Col p) b) :
    Build G (u+checkCost p p.mB+1) (Col p) (fun t => ColumnRetry.check (b t)) := by
  classical
  simp only [check_eq]
  apply Build.bind l scol
  intro D _ y w
  obtain ⟨_,s,v⟩ := cutoffNet h (flatten w) D (Sub.refl _)
  refine ⟨_,s,?_,_,scol s.sub w,?_⟩
  · convert v using 1
    funext t
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    by_cases s : Extension.boundedColumn (y t)
    · simp only [ite_eq_left s]; exact iff_of_true rfl s
    simp only [ite_eq_right s]; exact iff_of_false (by simp) s
  intro t
  dsimp only
  split <;> simp

include L W z
def read (a : InputW p G A) (d : Bits G (r*columnBits p) c) :
    Build G (readCost p k r) (Col p)
      (fun t => ColumnRetry.read h J.profile (BlockSampler.generated J.profile f z) r (A t) (c t)) := by
  let : NeZero p.q := ⟨h.hq.ne'⟩
  simp only [ColumnRetry.read,Extension.layer]
  apply firstNet scol (fun _ => ⟨fun _ => 0,fun _ _ => zc 0,fun _ _ => zc 0⟩)
    (columnSelect h)
  intro i D e
  exact check h (preimageNet h L W z (sinput e a) ((blockBits d i).up e))

def retryRows (a : PublicW p G K) (t : TrapW p G T) (w : Program p G F)
    (x : KeyW p G X) (d : Bits G (ColumnRetry.region p r) c) :
    Build G (rowCost p k r) (Vec p.W (Col p)) (fun s =>
      (ColumnRetry.rows h J.profile (BlockSampler.generated J.profile f z) r (F s) (K s) (T s) (X s)).read (c s)) := by
  obtain ⟨_,l,b⟩ := evaluateNet h a zeroCT w G (Sub.refl _)
  apply before l
  unfold ColumnRetry.rows
  apply drawFin scol (d.up l.sub)
  intro i D e m u
  obtain ⟨_,s,y⟩ := targetNet h ((publicParser h).stable l.sub a)
    (sv _ (sv _ (sv _ sz)) l.sub t) b (sKey l.sub x) i D e
  exact before s (read h L W z y (u.up s.sub))

end Retry
end
end ExpLUTSaved.Uniform.KeyNet

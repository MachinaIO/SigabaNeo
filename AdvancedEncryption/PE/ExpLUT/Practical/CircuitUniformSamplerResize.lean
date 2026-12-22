import PE.ExpLUT.Practical.CircuitUniformResize
/-! Coefficientwise simulation under resizing, including every conditional
draw and the terminal GPV accumulator. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Depth
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 360000
set_option maxRecDepth 6000
open Batch FinitePE
open SigabaNeo.Tape.Reject (msbBits length_msbBits)
variable {i j m n a b z u v t r : ℕ} {s : Mem}

open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet ExpLUTSaved.Uniform.EncNet
open ExpLUTSaved.Uniform.DecNet
open Compact SigabaNeo.Lattices
variable {p : Params} {S : Type} {G H : Ctx S} {α β : Type}
variable (h : FinitePE.Fits p)

open SpectralSampler PreimageSampling BlockSampler
variable (H : FinitePE.Fits (atDepth p t)) (P : Profile p) (D : BlockSampler.Tables p)

def shrink (d : Draws (atDepth p t)) : Draws p := ⟨d.t,d.a⟩

theorem shrink_write (d : Draws (atDepth p t)) (e : GPV.Event p) (z : ℤ) :
    shrink (GPV.write (p := atDepth p t) e d z) = GPV.write e (shrink d) z := by
  unfold GPV.write
  dsimp only
  split <;> rfl

theorem step_eq (v : R p) (es : List (GPV.Event p)) (d : Draws (atDepth p t))
    (w : List Bool) :
    Option.map shrink ((FiniteSampler.steps (shifted D t) v es d).read w) =
      (FiniteSampler.steps D v es (shrink d)).read w := by
  induction es generalizing d w with
  | nil => rfl
  | cons e es ih =>
    let z := FiniteSampler.sample (D.gadget v e (shrink d)) (w.take FiniteSampler.width)
    let u := w.drop FiniteSampler.width
    change Option.map shrink (z.bind fun a =>
      (FiniteSampler.steps (shifted D t) v es (GPV.write (p := atDepth p t) e d a)).read u) =
      z.bind fun a => (FiniteSampler.steps D v es (GPV.write e (shrink d) a)).read u
    cases z with
    | none => rfl
    | some a =>
      have q := ih (GPV.write (p := atDepth p t) e d a) u
      rw [shrink_write] at q
      exact q

theorem transformed_eq (I : Input p) (x : Seeds P) (i : SpectralSampler.Row p) (j : Fin p.n) :
    transformed (convertInput I t) (resized H P) x i j = transformed I P x i j := by
  cases i <;> rfl

theorem centers_eq (I : Input p) (x : Seeds P) (i : Coordinate p) :
    centers (convertInput I t) (resized H P) x i = centers I P x i := by
  let sum := fun f : Fin p.n → ℂ =>
    FixedPoint.trunc ((∑ j, LDL.times (SpectralSampler.bits P) (star (P.roots j i.2)) (f j)).re /
      p.n * 2 ^ SpectralSampler.bits P)
  exact congrArg sum (funext (transformed_eq H P I x i.1))

theorem perturb_eq (I : Input p) :
    FiniteSampler.perturb (shifted D t) (scheme (convertInput I t) (resized H P)) =
      FiniteSampler.perturb D (scheme I P) := by
  have a : (scheme (convertInput I t) (resized H P)).transform = (scheme I P).transform :=
    funext fun x => funext (centers_eq H P I x)
  unfold FiniteSampler.perturb
  erw [a]
  rfl

theorem end_eq (v : R p) (d : Draws (atDepth p t)) :
    PreimageSampling.finish (p := atDepth p t) H.alg v d = PreimageSampling.finish P.ok v (shrink d) := by rfl

theorem column_eq (I : Input p) :
    (FiniteSampler.column (convertInput I t) (resized H P) (shifted D t)).read =
      (FiniteSampler.column I P D).read := by
  have e := perturb_eq H P D I
  let B := FiniteSampler.perturb D (scheme I P)
  let Z := FiniteSampler.perturb (shifted D t) (scheme (convertInput I t) (resized H P))
  let r (y : Column p) (w : List Bool) :=
    let v := syndrome I y
    Option.map (fun d => y + stack I.T (PreimageSampling.finish P.ok v d))
      ((FiniteSampler.steps D v (GPV.schedule p) ⟨0,0⟩).read w)
  let q (y : Column p) (w : List Bool) :=
    let v := syndrome I y
    Option.map (fun d => y + stack I.T (PreimageSampling.finish (p := atDepth p t) H.alg v d))
      ((FiniteSampler.steps (shifted D t) v (GPV.schedule p) ⟨0,0⟩).read w)
  have eq : q = r := by
    funext y w
    let v := syndrome I y
    let f := fun d => y + stack I.T (PreimageSampling.finish P.ok v d)
    have s := congrArg (Option.map f) (step_eq (t := t) D v (GPV.schedule p) ⟨0,0⟩ w)
    rw [Option.map_map] at s
    exact s
  change (Z.attempt (FiniteSampler.width*(GPV.schedule p).length) q).read =
    (B.attempt (FiniteSampler.width*(GPV.schedule p).length) r).read
  rw [eq,show Z = B from e]
  rfl

end ExpLUTSaved.Uniform.Depth

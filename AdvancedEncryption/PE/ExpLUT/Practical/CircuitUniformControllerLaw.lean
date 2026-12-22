import PE.ExpLUT.Practical.CircuitUniformInstalledCost
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 180000
set_option maxRecDepth 6000

namespace Tables
open Batch Turing.MultiTapeTM
open ExpLUTSaved.Uniform.KeyNet (InputData Matches)
open BlockSampler SpectralSampler PreimageSampling FinitePE
open RationalTape (Job describe encWork Work)
open Virtual (staged data Certified Charges)
open Portable (RationalCompiler)
variable {p : Params} {P : Profile p} {d k t : ℕ}
  (h : Fits p) (z : Initialized P factors) (a : Matches (profileData p d) P)
variable {S : Type} [Finite S] {tapes c e u v : ℕ} {tm : MultiTapeTM tapes Bool S}
  (w : RationalCompiler tm c e u v)

structure Result (mk : ℕ → Machine) (arg bits : List Bool) (s : Stage) : Prop where
  deterministic : ∀ n, (mk n).Deterministic
  build : ∀ n, arg.length ≤ n → (mk n).run arg = PMF.pure bits
  correct : Assembler.Implements bits s
  replay : ∀ y, let M := Assembler.compile bits
                M.run y = s.law y ∧ ∀ w : List Bool, w.length = M.time →
                  FiniteTM.replay M y w = pure (true,s.eval y (w.take s.coinCount))

include w in
theorem built (ht : 0 < t) {s : Schedule} (b : Admits k s) (j : StageId) :
    Result (staged tm c e (board h z a k)) (message p d t s j) (answer h z a k t s j)
      (select (protocol h z ht s) j) := by
  have r := (task z a ht b j).correct h (ready z a)
  rw [destination] at r
  exact ⟨fun _ => Machine.deterministic_ofTM _ _,
    fun n l => (Portable.installed h (ready z a) w (task z a ht b j) n l).2.1,r,r.law⟩

include w in
theorem build_stage {s : Schedule} (b : Admits k s) (j : StageId) :
    Result (staged tm c e (board h z a k)) (message p d p.tMax s j) (answer h z a k p.tMax s j)
      (select (wanted h z s) j) := by
  have x := built h z a w h.alg.2.2.2.2.2.2.2.1 b j
  rwa [protocol_eq] at x

theorem baseline : Admits 0 classical := ⟨by decide,by decide⟩

include w in
theorem original (j : StageId) :
    Result (staged tm c e (board h z a 0)) (message p d p.tMax classical j)
      (answer h z a 0 p.tMax classical j)
      (select (FinitePE.core h P factors (generated P factors z)) j) := by
  have r := build_stage h z a w baseline j
  have k : (fun i : Fin 70 => (Vector.ofFn factors)[i]) = factors := by
    funext i
    exact Vector.getElem_ofFn i.isLt
  have e : wanted h z classical = FinitePE.core h P factors (generated P factors z) := by
    unfold classical
    rw [wanted,k]
  rwa [e] at r

local notation "cn" => PolyCost.const
include w in
theorem scalable {T : ℕ → ℕ} {R : ℕ → Schedule} (H : ∀ i, 0 < T i)
    (b : ∀ i, Admits k (R i)) (J : ℕ → StageId) {g : ℕ}
    (depth : PolyCost T g) (raw : PolyCost (fun i => (R i).indexedParams.raw.size) g)
    (count : PolyCost (fun i => (R i).extra+(R i).retries) g) :
    let mk := staged tm c e (board h z a k)
    let args := fun i => message p d (T i) (R i) (J i)
    let bits := fun i => answer h z a k (T i) (R i) (J i)
    (∀ n, (mk n).descLen = (mk 0).descLen) ∧
    PolyCost (fun i => (args i).length) g ∧
    PolyCost (fun i => (mk (args i).length).cost) (g*e) ∧
    Assembler.Budget bits (g*v) ∧
    ∀ i, Result mk (args i) (bits i) (select (protocol h z (H i) (R i)) (J i)) := by
  let X := fun i => task z a (H i) (b i) (J i)
  have len := Job.size (X := X) (d := g) ⟨(cn d).weaken (Nat.zero_le _),depth,raw,count,
    (cn (Job.ratioBits ((p.betaG+1 : ℚ)*trapdoorStdDev))).weaken (Nat.zero_le _),
    (cn (Job.ratioBits trapdoorStdDev)).weaken (Nat.zero_le _)⟩
  let F := Portable.platform h (ready z a) k
  obtain ⟨constM,charge,fees⟩ := w.fixed F (fun i => (X i).args) len
  have eq : (fun i => Portable.generate (F,(X i).args)) =
      (fun i => answer h z a k (T i) (R i) (J i)) :=
    funext fun i => Portable.shape_eq h (ready z a) k _
  rw [eq] at fees
  exact ⟨constM,len,charge,fees,fun i => built h z a w (H i) (b i) (J i)⟩

end Tables
end ExpLUTSaved.Uniform

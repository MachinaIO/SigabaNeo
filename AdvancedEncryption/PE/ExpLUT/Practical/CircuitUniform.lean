import PE.ExpLUT.Practical.CircuitUniformSingle

/-! Uniformity across all permitted root and factor arrays. A single
transition table and a single clock polynomial work for every family.
The prefix and both specializations are costed independently. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 600000
set_option maxRecDepth 6000

open FinitePE SpectralSampler BlockSampler
open Param (Rotation)
namespace Public
variable (D : Public) (c : D.Certificate)

open Portable (Runtime shape encSource)
open Turing.MultiTapeTM

structure Growth (D : ℕ → Public) (g : ℕ) : Prop where
  step : PolyCost (fun i => (D i).schedule.indexedParams.step.size) g
  cutoff : PolyCost (fun i => (D i).schedule.indexedParams.cutoff.size) g
  bits : PolyCost (fun i => (D i).data.bits) g
  trap : PolyCost (fun i => RationalTape.Job.ratioBits (D i).p.sigmaT) g
  err : PolyCost (fun i => RationalTape.Job.ratioBits (D i).p.sigmaChi) g
  depth : PolyCost (fun i => (D i).p.tMax) g
  count : PolyCost (fun i => (D i).schedule.extra+(D i).schedule.retries) g

def Compiles (R : Runtime) (D : ℕ → Public) (c : ∀ i, (D i).Certificate)
    (U : ∀ i, (D i).Policy (c i)) (j : ℕ → StageId) (g : ℕ) :=
  let M := fun i => (U i).machine (j i)
  let X := fun i => (U i).pins (j i)
  let B := fun i => (U i).program (j i)
  let W := fun i => (U i).packet (j i)
  let A := fun i => (U i).command (j i)
  let N := fun i => (U i).installed R
  let S := fun i => select ((D i).target (c i)) (j i)
  PolyCost (fun i => (X i).length) g ∧
  PolyCost (fun i => (W i).length) (6*g) ∧
  PolyCost (fun i => (R.universal (W i).length).cost) (6*g*R.degree) ∧
  Virtual.Charges (fun i => N i (A i).length) (6*g) R.degree ∧
  Virtual.Charges M (15*g) 1 ∧ Assembler.Budget B (14*g) ∧
  ∀ i, Tables.Result R.universal (W i) (B i) (S i) ∧
       Tables.Result (N i) (A i) (B i) (S i) ∧
       Tables.Result (fun _ => M i) (X i) (B i) (S i)

theorem compile_family (R : Runtime) {D : ℕ → Public} (c : ∀ i, (D i).Certificate)
    (U : ∀ i, (D i).Policy (c i)) (j : ℕ → StageId) {g : ℕ} (b : Growth D g) :
    Compiles R D c U j g := by
  let Y := fun i => (U i).contents
  let Q := fun i => (D i).schedule.query (j i)
  have l : PolyCost (fun i => (D i).fieldWidth) g := (b.step.max b.cutoff).weaken (by simp)
  have e : PolyCost (fun i => (U i).layout.data.bits) g := b.bits
  have a := RationalTape.Auto.scale_size b.trap
  have d := RationalTape.Auto.scale_size b.err
  have x := Portable.Size.length (fun i => (c i).fits) (fun i => (U i).valid) l e a d Y Q b.depth b.count
  have z := Portable.Size.register_cost (fun i => (c i).fits) (fun i => (U i).valid) R.valid l e a d Y Q b.depth b.count
  have w := Wiring.sheet (fun i => (c i).fits) (fun i => (U i).valid) Y (T := fun i => (D i).p.tMax) (Q := Q) (g := g)
    (fun i => (c i).fits) ⟨l,e,a,d,b.depth,b.count⟩
  unfold Compiles
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact w.1
  · simp only [Policy.packet,Policy.board,Policy.args]
    dsimp only [Portable.Size.Short,Portable.source,Calibrated.Task,Y,Q] at x
    exact x
  · apply R.fees
    simp only [Policy.packet,Policy.board,Policy.args]
    dsimp only [Portable.Size.Short,Portable.source,Calibrated.Task,Y,Q] at x
    exact x
  · simp only [Policy.installed,Runtime.installed,Policy.command,Policy.board,Policy.args]
    have k := R.device.charges z.1
    dsimp only [Portable.direct,Y,Q] at k
    exact k
  · exact w.2.1
  · exact w.2.2.1
  · exact fun i => ⟨(U i).fixed R (j i),(U i).staged R (j i),(U i).correct (j i)⟩

theorem manufacture (R : Runtime) (F : Wiring.Factory) {D : ℕ → Public}
    (c : ∀ i, (D i).Certificate) (U : ∀ i, (D i).Policy (c i))
    (j : ℕ → StageId) {g : ℕ} (b : Growth D g) :
    let N := fun i => ((U i).packet (j i)).length
    Compiles R D c U j g ∧ PolyCost (fun i => (F.machine (N i)).cost) (6*g*F.e) ∧
    PolyCost (fun i => ((U i).package (j i)).length) (15*g) ∧
    ∀ i, (U i).Built (j i) (F.machine (N i)) := by
  have a := compile_family R c U j b
  have t := a.2.2.2.2.1.time
  have l := (((PolyCost.const 18).mul t).add (PolyCost.const 1)).add a.1
  exact ⟨a,F.cost a.2.1,(l.weaken (by simp; omega)).mono
    (fun i => ((U i).package_length (j i)).le),fun i => F.produces _ _ _ le_rfl⟩

theorem shared_family (A : Switch.Builder) {D : ℕ → Public} (c : ∀ i, (D i).Certificate)
    (U : ∀ i, (D i).Policy (c i)) {g : ℕ} (b : Growth D g) {N : ℕ → ℕ}
    (s : PolyCost N g) (ht : ∀ i, (D i).p.tMax ≤ N i)
    (hr : ∀ i, (D i).schedule.extra+(D i).schedule.retries ≤ N i) :
    let P := fun i => (U i).panel
    let M := fun i => (U i).controller (N i)
    let F := fun i => Switch.builderAt (P i) (N i) A
    PolyCost (fun i => (Switch.source P N i).length) (6*g) ∧
    PolyCost (fun i => (F i).cost) (6*g*A.e) ∧
    PolyCost (fun i => (Switch.output P N i).length) (17*g) ∧
    Virtual.Charges M (17*g) 1 ∧
    ∀ j : ℕ → StageId, let B := fun i => (U i).program (j i)
                       let X := fun i => (U i).request (j i)
                       PolyCost (fun i => (X i).length) g ∧ Assembler.Budget B (14*g) ∧
                       ∀ i, let m := (F i).run (Switch.source P N i)
                            PMF.map Switch.load m = PMF.pure (M i) ∧
                            m.bind (fun w => (Switch.load w).run (X i)) = PMF.pure (B i) ∧
                            Tables.Result (fun _ => M i) (X i) (B i) (select ((D i).target (c i)) (j i)) := by
  have l : PolyCost (fun i => (D i).fieldWidth) g := (b.step.max b.cutoff).weaken (by simp)
  have e : PolyCost (fun i => (U i).layout.data.bits) g := b.bits
  have a := RationalTape.Auto.scale_size b.trap
  have d := RationalTape.Auto.scale_size b.err
  have h (j : ℕ → StageId) := Switch.cost_sheet (fun i => (c i).fits) (fun i => (U i).valid)
    (fun i => (U i).contents) A (T := fun i => (D i).p.tMax)
    (Q := fun i => (D i).schedule.query (j i)) (g := g) (fun i => (c i).fits)
    ⟨l,e,a,d,b.depth,b.count⟩ s ht hr
  have w := h (fun _ => .setup)
  refine ⟨w.1,w.2.1,w.2.2.1,w.2.2.2.2.1,fun j => ⟨(h j).2.2.2.1,(h j).2.2.2.2.2.1,?_⟩⟩
  intro i
  have t := (U i).build A (N i) (ht i) (hr i)
  exact ⟨t.1,t.2 (j i)⟩

theorem end_to_end :
    ∃ R : Runtime, (∀ n, (R.universal n).Deterministic ∧
      (R.universal n).time = R.factor*(n+1)^R.degree ∧
      (R.universal n).descLen = (R.universal 0).descLen) ∧
    ∀ (D : ℕ → Public) (c : ∀ i, (D i).Certificate) (U : ∀ i, (D i).Policy (c i))
      (j : ℕ → StageId) (g : ℕ), Growth D g → Compiles R D c U j g := by
  obtain ⟨R⟩ := Portable.runtime_exists
  exact ⟨R,fun n => ⟨R.deterministic n,R.clock n,rfl⟩,
    fun _ c U j _ b => compile_family R c U j b⟩

end Public
end ExpLUTSaved.Uniform

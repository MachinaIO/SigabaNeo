import PE.ExpLUT.Practical.CircuitUniformSwitchFront

/-! The common capacity may be a public family bound independent of
each actual request. No selected branch is an input to the compiler. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Switch
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 600000
set_option maxRecDepth 6000

open Turing.MultiTapeTM
open Wiring (Tick Script Field get getCode send right left mark mark_read)
variable {i j n r m t k u : ℕ} {x y z o : List Bool}

open Batch (Query Mode encMode)
open Portable (Shape encShape)
open Wiring (script count pins)
open FinitePE BlockSampler

variable {p : Params} {J : KeyNet.InputData p} {f : Factors}
  (h : Fits p) (b : Initialized J.profile f) (d : Calibrated.Request J k)

def builderAt (B : Board) (n : ℕ) (A : Builder) :=
  let s := encSource (B,n)
  A.machine s.length

theorem compiled (A : Builder) (B : Board) (n : ℕ) (x : List Bool) :
    ((builderAt B n A).run (encSource (B,n))).bind (fun u => (load u).run x) =
      (generator B n).run x := by
  simp only [builderAt,Builder.machine,A.run _ _ le_rfl,PMF.pure_bind,load_ok]

open RationalTape.Auto (Sized publicWord)
open RationalTape (Job)

theorem combined (A : Builder) (D : Front) (a : Job J k) (v : Sized a)
    (ht : a.depth ≤ n) (hr : a.query.2.2 ≤ n) :
    let B := board h b k
    let w := publicWord a
    let g := (builderAt B n A).run (encSource (B,n))
    let x := (D.machine w.length).run w
    x.bind (fun y => g.bind (fun s => (load s).run y)) = PMF.pure (RationalTape.Auto.program h b a) ∧
    Tables.Result (fun _ => generator B n) (command a.d a.depth a.query)
      (RationalTape.Auto.program h b a) (a.target h) := by
  have u := registers h b a.d (Depth.resize h a.pos) a.query ht hr
  rw [Wiring.output_eq h b a v]
  refine ⟨?_,u⟩
  rw [Front.tape h D a v,PMF.pure_bind,compiled]
  exact u.build _ le_rfl

variable {P : ℕ → Params} (H : ∀ i, Fits (P i))
  {I : ∀ i, KeyNet.InputData (P i)} {F : ℕ → Factors} (Z : ∀ i, Initialized (I i).profile (F i))
  {L N T : ℕ → ℕ} {Q : ℕ → Query} {g : ℕ} (D : ∀ i, Calibrated.Request (I i) (L i))
local notation "cn" => PolyCost.const
def boards (L : ℕ → ℕ) (i : ℕ) := board (H i) (Z i) (L i)

theorem fit (v : Wiring.Growth P I L T Q g) (c : PolyCost N g) :
    Growth (boards H Z L) N g := by
  have a := Portable.Size.shape_size H Z v.limit v.precision v.trap v.err
  have l := Portable.Size.prefix_fee H v.limit v.precision
  exact ⟨a,((l.add (cn (70*64))).add (cn (70*64))).weaken (by simp),c⟩

include H in
theorem length (v : Wiring.Growth P I L T Q g) :
    PolyCost (fun i => (command (D i) (T i) (Q i)).length) g := by
  simp only [command,word_size,Wiring.pin_length]
  exact (((v.depth.add v.repeats).add (Wiring.count_charge H v)).add (cn 6)).weaken (by simp)

theorem cost_sheet (A : Builder) (a : ∀ i, Fits (Depth.atDepth (P i) (T i)))
    (v : Wiring.Growth P I L T Q g) (c : PolyCost N g)
    (ht : ∀ i, T i ≤ N i) (hr : ∀ i, (Q i).2.2 ≤ N i) :
    let B := boards H Z L
    let X := fun i => command (D i) (T i) (Q i)
    let M := family B N
    let W := fun i => Calibrated.generate (H i) (Z i) (L i)
      (Calibrated.input (T i) (D i) (Q i))
    PolyCost (fun i => (source B N i).length) (6*g) ∧
    PolyCost (fun i => (builderAt (B i) (N i) A).cost) (6*g*A.e) ∧
    PolyCost (fun i => (output B N i).length) (17*g) ∧
    PolyCost (fun i => (X i).length) g ∧
    Virtual.Charges M (17*g) 1 ∧ Assembler.Budget W (14*g) ∧
    ∀ i, PMF.map load ((builderAt (B i) (N i) A).run (source B N i)) = PMF.pure (M i) ∧
      Tables.Result (fun _ => M i) (X i) (W i) (Calibrated.target (a i) (D i) (Q i)) := by
  have w := fit H Z v c
  have y := w.construction A
  exact ⟨w.input,y.1,w.bits,length H D v,w.resources,(Wiring.sheet H Z D a v).2.2.1,
    fun i => ⟨y.2 i,registers (H i) (Z i) (D i) (a i) _ (ht i) (hr i)⟩⟩

end ExpLUTSaved.Uniform.Switch

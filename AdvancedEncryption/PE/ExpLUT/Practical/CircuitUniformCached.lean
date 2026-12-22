import PE.ExpLUT.Practical.CircuitUniformSwitchEval
import PE.ExpLUT.Practical.Scalar.Correspondence

/-! Batch each public word into one block. Roots are evaluated once
per complex matrix entry, and the digit grid shares a row across all
coefficients for a given limb. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Cached
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 600000
set_option maxRecDepth 6000

open Binary RationalTape
open Calibrated (choiceCount)

theorem blocks {A : Type} (n k : ℕ) (f : ℕ → ℕ → A) :
    ((List.range n).flatMap fun x => (List.range k).map (f x)) =
      (List.range (n*k)).map (fun i => f (i/k) (i%k)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,ih,Nat.succ_mul,List.range_add,
      List.map_append,List.map_map]
    apply congrArg
    apply List.map_congr_left
    intro i h
    have u := List.mem_range.mp h
    simp [Batch.off_add k n i u,Nat.mod_eq_of_lt u]

def point (k : ℕ) (z : Tables.Point) :=
  (List.range (2*(2*k))).map fun b =>
    (component z (b/(2*k)) ((b%(2*k))/k)).testBit ((b%(2*k))%k)

def roots (n d k : ℕ) :=
  (List.range (n*n)).flatMap fun i => point k (coordinates n d (i/n) (i%n))

theorem roots_eq (n d k : ℕ) : roots n d k = Binary.build n d k := by
  unfold roots point
  rw [blocks]
  rfl

open ExpLUTSaved.CDT (U)
def row (b s : ℕ) :=
  let r := U^2 / s
  let t := tag s
  (List.range (choiceCount b)).map fun i => if i < 129 then r.testBit i else decide (t = i-129)

def digits (b d β q s : ℕ) :=
  (List.range d).flatMap fun j => row b (RationalTape.width β d q j s)

theorem digits_eq (b d β q s : ℕ) :
    digits b d β q s = (List.range (d*choiceCount b)).map (fun j =>
      slot (RationalTape.width β d q (j / choiceCount b) s) (j % choiceCount b)) := by
  change ((List.range d).flatMap fun j =>
    (List.range (choiceCount b)).map (slot (RationalTape.width β d q j s))) = _
  rw [blocks]

def copy (n : ℕ) (w : List Bool) := (List.replicate n w).flatten

theorem copy_eq {A : Type} (n : ℕ) (w : List A) :
    (List.replicate n w).flatten = (List.range n).flatMap (fun _ => w) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ',List.flatten_append,ih,List.range_succ,
      List.flatMap_append,List.flatMap_singleton,List.flatten_singleton]

theorem limb_eq (n b d β q s : ℕ) : copy n (digits b d β q s) =
    (List.range (n*(d*choiceCount b))).map (fun i =>
      let j := i%(d*choiceCount b)
      slot (RationalTape.width β d q (j/choiceCount b) s) (j%choiceCount b)) := by
  rw [copy,copy_eq,digits_eq,blocks]

def grid (n b d β : ℕ) (qs : List ℕ) (s : ℕ) :=
  (List.range qs.length).flatMap fun i => copy n (digits b d β (qs.getD i 0) s)

theorem grid_eq (n b d β : ℕ) (qs : List ℕ) (s : ℕ) :
    grid n b d β qs s = RationalTape.grid n b d β qs s := by
  simp only [grid,limb_eq]
  rw [blocks]
  rfl

def render (u : Layout) (x : Choices) :=
  let b := u.2.2.1
  registers u.2.2.2 x.2.2 ++ roots u.1.1 x.2.1 b ++ cov b u.2.1 x.1.1 x.1.2 ++
    row b (q64 x.1.2).toNat ++
    grid u.1.1 b u.1.2.1 u.1.2.2.1 u.1.2.2.2 (q64 x.1.1).toNat

theorem render_eq (u : Layout) (x : Choices) : render u x = RationalTape.render u x := by
  simp only [render,roots_eq,grid_eq]
  rfl

open AdvancedEncryption.ExpLUT.ScalarCertificate
open Param (bits)
open Variable (bankPins)

/-- Use the project's linear representation of the same seventy words.
The equality is by the project's literal correspondence theorem. -/
def factors : BlockSampler.Factors := fun i =>
  ⟨FactorWords.factor i.val,by rw [←ConcreteTV.Scalar.factor_eq]; exact (FinitePE.factors i).isLt⟩

theorem factors_eq : factors = FinitePE.factors := by
  funext i
  exact Fin.ext (ConcreteTV.Scalar.factor_eq i).symm

def classical := Schedule.classical (Vector.ofFn factors)
theorem classical_eq : classical = Tables.classical := by rw [classical,factors_eq]; rfl

def weights : Schedule → Vector (Fin (2^64)) 70
  | .classical x => x
  | _ => Vector.ofFn factors

theorem weights_eq (s : Schedule) : weights s = s.weights := by
  cases s <;> simp only [weights,Schedule.weights,factors_eq]

def payload (p : Params) (d t : ℕ) (s : Schedule) (j : StageId) : Work :=
  (t,constants ((p.betaG+1 : ℚ)*trapdoorStdDev) trapdoorStdDev d s.indexedParams,
    bits bankPins factors,bits bankPins (fun i => (weights s)[i]),s.query j)

theorem payload_eq (p : Params) (d t : ℕ) (s : Schedule) (j : StageId) :
    payload p d t s j = Tables.payload p d t s j := by
  simp only [payload,weights_eq,factors_eq,Tables.payload]

def prepare (u : Layout) (x : Work) :=
  let q := x.2.2.2.2
  let fields :=
    if q.1.2 then
      if q.1.1 then [] else render u x.2.1 ++ x.2.2.1 ++ x.2.2.2.1
    else if q.2.1.1 then bits bankPins factors else x.2.2.2.1
  Switch.word q x.1 fields

theorem prepare_eq (u : Layout) (x : Work) :
    prepare u x = Switch.prepare (RationalTape.expand u x) := by
  simp only [prepare,render_eq,RationalTape.expand,Switch.prepare,Wiring.fields,Variable.active,
    Variable.concat,factors_eq,List.append_assoc]
  rfl

def front (x : Auto.Input) := prepare (Auto.layout x.1 x.2.2.1) x.2
theorem front_eq (x : Auto.Input) : front x = Switch.render x := prepare_eq _ _

theorem timed : Batch.Timed Auto.encInput front := by
  rw [show front = Switch.render from funext front_eq]
  exact Batch.timed Switch.render_pt

end ExpLUTSaved.Uniform.Cached

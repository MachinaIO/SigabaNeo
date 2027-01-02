import SigabaNeo.Trusted.Submission
import SigabaNeo.Trusted.Circuit.Controller
import SigabaNeoStd.GPU.Controller
import SigabaNeoStd.GPU.Native

/-!
# GPU certificates for submitted circuit families

The caller selects both the submission and the actual PTX images. The backend
cannot provide a different circuit, a parameter predicate or a preview index.
A controller must use the selected images on the path actually taken.
-/

namespace SigabaNeo.Hardware

open Fixed
set_option autoImplicit false

/-- Single launches, by-value native launches and compositions carry the same
obligation on every bit of every input and tape. -/
inductive Device (Γ Δ : List Ty) where
  | kernel {a o : ℕ} (k : Kernel a Γ Δ o) (order : ExecutionOrder)
  | native {a o : ℕ} (k : Kernel a Γ Δ o) (bind : Binding a o)
  | controller (c : Controller Γ Δ)

namespace Device

variable {Γ Δ : List Ty}

def coinBytes : Device Γ Δ → ℕ
  | .kernel k _ | .native k _ => k.coinBytes
  | .controller c => c.coinBytes

def run : Device Γ Δ → Env Γ → ByteArray → Env Δ
  | .kernel k _ | .native k _ => k.run
  | .controller c => c.run

def Executes (d : Device Γ Δ) (x : Env Γ) (b : ByteArray) (y : Env Δ) : Prop :=
  match d with
  | .kernel k order => ∃ p, PTX.decodePtx k.image = some p ∧
      (k.call x).Executes p b (k.encode y) order
  | .native k bind => ∃ p, PTX.decodeEntry k.image = some p ∧
      bind.Executes (k.call x) p b (k.encode y)
  | .controller c => (c.program x b).Executes y

/-- Every executed launch must use a registered image. A host-only result
or an unused device branch is insufficient. -/
def Correct (d : Device Γ Δ) (s : Subcircuit Γ Δ) (images : List Artifact) : Prop :=
  match d with
  | .kernel k order => k.image ∈ images ∧ k.Correct s order
  | .native k bind => k.image ∈ images ∧ k.NativeCorrect s bind
  | .controller c => c.Correct s ∧ ∀ x b, b.size = c.coinBytes →
      0 < (c.program x b).count (fun _ => 1) ∧
      (c.program x b).count (fun a => if a ∈ images then 0 else 1) = 0

variable {d : Device Γ Δ} {s : Subcircuit Γ Δ} {images : List Artifact}

theorem Correct.agreement (h : d.Correct s images) : Agreement s d.coinBytes d.run := by
  cases d with
  | kernel _ _ | native _ _ => exact h.2.agreement
  | controller _ => exact h.1

theorem Correct.execution (h : d.Correct s images) (x : Env Γ) (r : BitVec s.circuit.coins) :
    d.Executes x (tapeBytes (r.cast h.agreement.coins).toFin) (s.circuit.run x r) := by
  cases d with
  | kernel _ _ =>
    obtain ⟨p, hp, he⟩ := Kernel.Correct.execution h.2
    exact ⟨p, hp, he x r⟩
  | native _ _ =>
    obtain ⟨p, hp, he⟩ := Kernel.NativeCorrect.execution h.2
    exact ⟨p, hp, he x r⟩
  | controller _ => exact Controller.Correct.execution h.1 x r

theorem Correct.deterministic (h : d.Correct s images) (det : s.circuit.coins = 0)
    (x : Env Γ) : d.Executes x ByteArray.empty (s.circuit.run x 0) := by
  have hz : d.coinBytes = 0 := by have := h.agreement.coins; omega
  cases d with
  | kernel _ _ =>
    obtain ⟨p, hp, he⟩ := Kernel.Correct.deterministic h.2 hz
    exact ⟨p, hp, he x⟩
  | native _ _ =>
    obtain ⟨p, hp, he⟩ := Kernel.NativeCorrect.deterministic h.2 hz
    exact ⟨p, hp, he x⟩
  | controller _ => exact Controller.Correct.deterministic h.1 hz x

theorem Correct.distribution (h : d.Correct s images) (x : Env Γ) :
    (uniformCoinBytes d.coinBytes).map (d.run x) = s.circuit.law x :=
  h.agreement.distribution x

end Device

/-- A fixed-family backend is indexed by exactly the problem's own signature. -/
abbrev FixedBackend (p : Fixed.Problem) :=
  ∀ κ i, Device (p.sig κ i).inputs (p.sig κ i).outputs

def FixedCorrect {p : Fixed.Problem} (u : Fixed.Submission p)
    (backend : FixedBackend p) (images : List Artifact) : Prop :=
  ∀ κ i, (backend κ i).Correct (u.algorithm κ i).toSubcircuit images

theorem fixed_execution {p : Fixed.Problem} {u : Fixed.Submission p}
    {backend : FixedBackend p} {images : List Artifact}
    (h : FixedCorrect u backend images) (κ : ℕ) (i : Fin p.count) (x : Env (p.sig κ i).inputs)
    (r : BitVec (u.circuits κ i).coins) :
    (backend κ i).Executes x (tapeBytes (r.cast (h κ i).agreement.coins).toFin)
      ((u.circuits κ i).run x r) :=
  (h κ i).execution x r

theorem fixed_deterministic {p : Fixed.Problem} {u : Fixed.Submission p}
    {backend : FixedBackend p} {images : List Artifact}
    (h : FixedCorrect u backend images) (κ : ℕ) (i : Fin p.count)
    (det : (p.sig κ i).randomized = false) (x : Env (p.sig κ i).inputs) :
    (backend κ i).Executes x ByteArray.empty ((u.circuits κ i).run x 0) :=
  (h κ i).deterministic ((u.algorithm κ i).deterministic det) x

theorem fixed_distribution {p : Fixed.Problem} {u : Fixed.Submission p}
    {backend : FixedBackend p} {images : List Artifact}
    (h : FixedCorrect u backend images) (κ : ℕ) (i : Fin p.count) (x : Env (p.sig κ i).inputs) :
    (uniformCoinBytes (backend κ i).coinBytes).map ((backend κ i).run x) =
      (u.circuits κ i).law x :=
  (h κ i).distribution x

/-- A growing submission can interact with samplers and oracles. Each event
is encoded by a deterministic circuit on the entire framed transcript. -/
structure Driver where
  width : ℕ → ℕ
  step : ∀ n, Subcircuit [padded n] [padded (width n)]
  deterministic : ∀ n, (step n).circuit.coins = 0
  device : ∀ n, Device [padded n] [padded (width n)]

def Driver.logic (d : Driver) (ops : ℕ) : SigabaNeo.Circuit.Controller ops where
  width := d.width
  logic n := (d.step n).circuit
  deterministic := d.deterministic

/-- Read the event from the typed device output for the framed history. -/
def Driver.read (d : Driver) (history : List (List Bool)) : ℕ :=
  let bs := encodeTuple history
  let out := (d.device bs.length).run (framed (BitVec.ofBoolListLE bs)) ByteArray.empty
  (out.get .here).data.toNat

abbrev GrowingBackend := ℕ → String → Driver

variable {P : Primitive} {R : Registry}

/-- The submitted NAND plan determines the complete interaction tree,
including failure paths and all possible replies. There is no caller-supplied
validity hypothesis on the security index, the algorithm or its inputs. -/
def GrowingCorrect (u : SigabaNeo.Submission P R) (backend : GrowingBackend)
    (images : List Artifact) : Prop :=
  u.Realized ∧ ∀ κ name,
    let d := backend κ name
    (∀ n, (d.device n).Correct (d.step n) images) ∧
    ∀ x, (d.logic u.oracle.ops).Executes [x]
      ((u.network κ name).interact ⟨u.circuit, name, κ⟩ x)

theorem growing_implements {u : SigabaNeo.Submission P R}
    {backend : GrowingBackend} {images : List Artifact}
    (h : GrowingCorrect u backend images) (κ : ℕ) (name : String) :
    ((backend κ name).logic u.oracle.ops).Implements ⟨u.circuit, name, κ⟩ := by
  intro x
  have he := (h.2 κ name).2 x
  rw [show (u.network κ name).interact (ops := u.oracle.ops) ⟨u.circuit, name, κ⟩ =
      (Program.mk u.circuit name κ).runOracle from h.1 κ name] at he
  exact he

theorem growing_execution {u : SigabaNeo.Submission P R}
    {backend : GrowingBackend} {images : List Artifact}
    (h : GrowingCorrect u backend images) (κ : ℕ) (name : String) (n : ℕ)
    (x : Env [padded n]) :
    ((backend κ name).device n).Executes x ByteArray.empty
      (((backend κ name).step n).circuit.run x 0) :=
  ((h.2 κ name).1 n).deterministic ((backend κ name).deterministic n) x

/-- In particular, every output, draw request or oracle query observed on
the device is exactly the event required by the interaction certificate. -/
theorem growing_read {u : SigabaNeo.Submission P R}
    {backend : GrowingBackend} {images : List Artifact}
    (h : GrowingCorrect u backend images) (κ : ℕ) (name : String) (history : List (List Bool)) :
    (backend κ name).read history = ((backend κ name).logic u.oracle.ops).read history := by
  let d := backend κ name
  let n := (encodeTuple history).length
  have hz : (d.device n).coinBytes = 0 := by
    have he := ((h.2 κ name).1 n).agreement.coins
    rw [d.deterministic n] at he
    change 0 = 8 * (d.device n).coinBytes at he
    omega
  unfold Driver.read SigabaNeo.Circuit.Controller.read
  dsimp only
  rw [((h.2 κ name).1 n).agreement.noTape hz]
  rfl

/-- Equality of the joint law of the output and final oracle state. -/
theorem growing_joint {u : SigabaNeo.Submission P R}
    {backend : GrowingBackend} {images : List Artifact}
    (h : GrowingCorrect u backend images) (κ : ℕ) (name : String)
    {σ : Type} (o : Fin u.oracle.ops × List Bool → StateT σ PMF (List Bool))
    (x : List Bool) (s : σ) (a : SigabaNeo.Circuit.Process u.oracle.ops)
    (ha : ((backend κ name).logic u.oracle.ops).Executes [x] a) :
    Cslib.ProbOracleComp.runWith o a s =
      (Program.mk u.circuit name κ (ops := u.oracle.ops)).runWith o x s :=
  SigabaNeo.Circuit.Controller.joint (growing_implements h κ name) o x s a ha

end SigabaNeo.Hardware

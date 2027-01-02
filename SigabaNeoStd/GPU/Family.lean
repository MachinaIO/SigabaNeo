import SigabaNeo.Trusted.Submission
import SigabaNeoStd.Circuit.Staged.Transcript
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

/-- Each history selects a deterministic sequence of launches. The single-pass
transport also exposes the whole interaction before a handler is chosen. -/
structure Driver (ops : ℕ) where
  respond : List (List Bool) → LaunchPlan ℕ
  online : List Bool → SigabaNeo.Circuit.Process ops

open SigabaNeo.Circuit (eventCode)
open SigabaNeo.Circuit.Staged (history history_framed next signal)

def Driver.device {ops : ℕ} (d : Driver ops) (n : ℕ) (x : Env [padded n]) : LaunchPlan ℕ :=
  d.respond (history (x.get .here).data)

def Driver.read {ops : ℕ} (d : Driver ops) (xs : List (List Bool)) : ℕ :=
  let bs := encodeTuple xs
  (d.device bs.length (framed (BitVec.ofBoolListLE bs))).eval

abbrev GrowingBackend (ops : ℕ) := ℕ → String → Driver ops

variable {P : Primitive} {R : Registry}

/-- The NAND plan is the one submitted and charged by the project. The device
must produce its exact next event on every history, with at least one launch
and no unregistered launch. The online transport must realize the same tree. -/
def GrowingCorrect (u : SigabaNeo.Submission P R) (backend : GrowingBackend u.oracle.ops)
    (images : List Artifact) : Prop :=
  u.Realized ∧ ∀ κ name,
    let d := backend κ name
    let tree := (u.network κ name).interact (ops := u.oracle.ops) ⟨u.circuit,name,κ⟩
    (∀ xs, (d.respond xs).eval = eventCode (next (tree (xs.headD [])) xs.tail) ∧
      0 < (d.respond xs).count (fun _ => 1) ∧
      (d.respond xs).count (fun a => if a ∈ images then 0 else 1) = 0) ∧
    d.online = tree

variable {u : SigabaNeo.Submission P R} {backend : GrowingBackend u.oracle.ops}
  {images : List Artifact}

theorem growing_implements (h : GrowingCorrect u backend images) (κ : ℕ) (name : String) :
    (backend κ name).online = (Program.mk u.circuit name κ (ops := u.oracle.ops)).runOracle :=
  (h.2 κ name).2.trans (h.1 κ name)

/-- The launch result is the untruncated event code of the submitted network.
The length-indexed parser is total, including on malformed frames. -/
theorem growing_execution (h : GrowingCorrect u backend images) (κ : ℕ) (name : String) (n : ℕ)
    (x : Env [padded n]) :
    ((backend κ name).device n x).Executes (signal
      ((u.network κ name).interact (ops := u.oracle.ops) ⟨u.circuit,name,κ⟩) n
      (x.get .here).data) := by
  unfold Driver.device signal
  rw [← ((h.2 κ name).1 _).1]
  exact LaunchPlan.executes _

theorem growing_read (h : GrowingCorrect u backend images)
    (κ : ℕ) (name : String) (xs : List (List Bool)) :
    (backend κ name).read xs =
      eventCode (next ((u.network κ name).interact (ops := u.oracle.ops)
        ⟨u.circuit,name,κ⟩ (xs.headD [])) xs.tail) := by
  change ((backend κ name).respond
    (history ((BitVec.ofBoolListLE (encodeTuple xs)).setWidth ((encodeTuple xs).length+1)))).eval = _
  rw [history_framed]
  exact ((h.2 κ name).1 xs).1

theorem growing_joint (h : GrowingCorrect u backend images) (κ : ℕ) (name : String)
    {σ : Type} (o : Fin u.oracle.ops × List Bool → StateT σ PMF (List Bool))
    (x : List Bool) (s : σ) :
    Cslib.ProbOracleComp.runWith o ((backend κ name).online x) s =
      (Program.mk u.circuit name κ (ops := u.oracle.ops)).runWith o x s := by
  rw [growing_implements h]
  rfl

end SigabaNeo.Hardware

import SigabaNeoStd.Lattices.GPU.Runtime.Event
import SigabaNeoStd.Lattices.GPU.Runtime.GaussianTape
import SigabaNeoStd.Lattices.GPU.Runtime.Lookup

/-! Bind ring primitives to the component ports used in a circuit, with all
sizes read from the invocation. Coefficients are indexed once per port. -/

namespace SigabaNeo.Lattices.GPU.Runtime
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX SigabaNeo.Fixed PtxSym
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
open Cslib SigabaNeo.Circuit.RingOps SigabaNeo.Lattices SigabaNeo.Lattices.Algo NegaG
open SigabaNeo.Circuit.Ops

open SigabaNeo.Circuit (Component)
open SigabaNeo.Circuit.Staged (Ports)
open SigabaNeo.Hardware.Staged (Entry)

namespace Components

variable {l : List Artifact} (h : HasImages l)

private def elements (N K : ℕ) (xs : List ℕ) : Arrays.View (RR N K) :=
  let read := (Arrays.indexed xs 0).get
  ⟨fun r => Negacyclic.ofCoeffs fun i => (read (r*N+i) : ZMod (modQ K))⟩

private theorem elements_eq (N K : ℕ) (xs : List ℕ) :
    (elements N K xs).get = relems N K xs := by
  funext r
  apply Negacyclic.ext
  funext i
  simp only [elements,Arrays.indexed_eq,relems,relem,Negacyclic.coeffs_ofCoeffs,
    List.getD_eq_getElem?_getD,List.getElem?_drop]

/-- A primitive with one output port. -/
private def one (d : Component) (f : List ℕ → Ports → List Bool → Checked l (List ℕ))
    (proof : ∀ p xs cs, [(f p xs cs).value] = d.meaning p xs cs) : Entry l where
  component := d
  execute p xs cs := (f p xs cs).map (fun z => [z])
  correct p xs cs := by rw [Checked.value_map,proof]

def plus : Entry l :=
  one RAdd (fun p xs _ => Ring.add h (par p 0)
    (elements (par p 1) (par p 2) (port xs 0)).get (elements _ _ (port xs 1)).get) (by
    intro p xs cs; simp only [elements_eq,Ring.value_add]; rfl)

def minus : Entry l :=
  one RSub (fun p xs _ =>
    let x := (elements (par p 1) (par p 2) (port xs 0)).get
    let y := (elements (par p 1) (par p 2) (port xs 1)).get
    Ring.add h (par p 0) x (fun r => -y r)) (by
    intro p xs cs; simp only [elements_eq,Ring.value_add,RSub,sub_eq_add_neg])

def matmul : Entry l :=
  one MatMulT (fun p xs _ =>
    let cols := par p 2
    let terms := par p 1
    let x := (elements (par p 3) (par p 4) (port xs 0)).get
    let y := (elements (par p 3) (par p 4) (port xs 1)).get
    Ring.matrix h (par p 0*cols) terms
      (fun i j => x (i/cols*terms+j)) (fun i j => y (i%cols*terms+j))) (by
    intro p xs cs; simp only [elements_eq,Ring.value_matrix]; rfl)

def vector : Entry l :=
  one VecMat (fun p xs _ =>
    let x := (elements (par p 2) (par p 3) (port xs 0)).get
    let y := (elements (par p 2) (par p 3) (port xs 1)).get
    Ring.matrix h (par p 1) (par p 0) (fun _ => x) (fun i j => y (j*par p 1+i))) (by
    intro p xs cs; simp only [elements_eq,Ring.value_matrix]; rfl)

def auto : Entry l :=
  one Aut (fun p xs _ =>
    let W := par p 3
    Lookup.substitute h (par p 0) (gGen (par p 1) W ^ expOf W (par p 4) (par p 5))
      (elements (par p 1) (par p 2) (port xs 0)).get) (by
    intro p xs cs; simp only [elements_eq,Lookup.value_substitute]; rfl)

def decompose : Entry l :=
  one GDec (fun p xs _ => Route.digits h (par p 0) (par p 1) (par p 2) (port xs 0) id) (by
    intro p xs cs; rw [Route.value_digits]; rfl)

def inverse : Entry l :=
  one GInvT (fun p xs _ => Route.inverse h (par p 0) (par p 1) (par p 2) (port xs 0)) (by
    intro p xs cs; rw [Route.value_inverse]; rfl)

def scaled : Entry l :=
  one ScaleG (fun p xs _ => Route.scaled h (par p 0)
    (elements (par p 1) (par p 2) (port xs 0)).get (elements _ _ (port xs 1)).get) (by
    intro p xs cs; simp only [elements_eq,Route.value_scaled]; rfl)

def monomial : Entry l :=
  one MonoMul (fun p xs _ => Lookup.monomial h (par p 0) (par p 1) (par p 3*elem xs 0)) (by
    intro p xs cs; rw [Lookup.value_monomial]; rfl)

def lookup : Entry l :=
  one LutCoefs (fun p xs _ =>
    Lookup.lookup h (par p 0) (par p 1) (par p 2) (port xs 0) (elem xs 1)) (by
    intro p xs cs; rw [Lookup.value_lookup]; rfl)

def decode : Entry l :=
  one Decode (fun p xs _ => (Route.decode h (par p 1) ((port xs 0).getD 0 0)).map
    fun b => [b.toNat]) (by
    intro p xs cs; rw [Checked.value_map,Route.value_decode]; rfl)

def encode : Entry l :=
  one EncBit (fun p xs _ => Route.encodeBit h (par p 0) (par p 1) (elem xs 0)) (by
    intro p xs cs; rw [Route.value_encodeBit]; rfl)

def mask : Entry l :=
  one Mask (fun p xs _ => Route.mask h (par p 0) (par p 1) (elem xs 0) (port xs 1)) (by
    intro p xs cs; rw [Route.value_mask]; rfl)

def sampleU : Entry l :=
  one SampleU (fun p _ cs => Coins.uniform h (par p 0) (par p 1) (par p 2) (par p 2) cs) (by
    intro p xs cs; rw [Coins.value_uniform]; rfl)

def sampleBit : Entry l :=
  one SampleBit (fun p _ cs => Coins.bits h (par p 0) (par p 1) (par p 2) cs) (by
    intro p xs cs; rw [Coins.value_bits]; rfl)

def sampleCBD : Entry l :=
  one SampleCBD (fun p _ cs => Coins.cbd h (par p 0) (par p 1) (par p 2) (par p 3) cs) (by
    intro p xs cs; rw [Coins.value_cbd]; rfl)

def sampleFlood : Entry l :=
  one SampleFlood (fun p _ cs => Coins.uniform h (par p 0) (par p 1) (par p 2) (par p 3) cs) (by
    intro p xs cs; rw [Coins.value_uniform]; rfl)

def sampleGaussian : Entry l :=
  one SampleGaussian (fun p _ cs => GaussianTape.sample h (par p 0) (par p 1) (par p 2) (par p 3) cs) (by
    intro p xs cs; rw [GaussianTape.value_sample]; rfl)

def arithmetic : List (Entry l) :=
  [plus h,minus h,matmul h,vector h,auto h,decompose h,inverse h,scaled h,monomial h,
    lookup h,decode h,encode h,mask h,sampleU h,sampleBit h,sampleCBD h,sampleFlood h,sampleGaussian h]

end Components
end SigabaNeo.Lattices.GPU.Runtime

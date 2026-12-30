import SigabaNeoStd.Lattices.GPU.Circuit.Tiles.Ring
import SigabaNeoStd.Lattices.GPU.Circuit.Tiles.Layout
import SigabaNeoStd.Lattices.GPU.Circuit.Tiles.Proposal

namespace SigabaNeo.Lattices.GPU.Tiles
open Fixed Hardware Cslib
open Fixed.Unsigned (Word Context Flag)

set_option maxHeartbeats 1400000
set_option maxRecDepth 16384

/-! One attempt of mxx.preimage_sample. All ring products are issued
through the unmodified 256-lane digit entry. Empty and padded coordinates
are included in the fixed schedule. There is no retry on failure. -/

namespace Preimage
variable (p : Preimage)

abbrev MSK := p.Master → p.d.Poly
abbrev Public := p.Evaluated → p.d.Poly
abbrev Proposal := p.Short → p.d.Poly
abbrev Residual := p.Row → p.d.Poly
abbrev Secret := p.Key → p.d.Poly

def big := famBig p.d.q p.d.degree p.Short p.box p.bound
def small := famBall p.d.q p.d.degree p.Short p.radius
theorem big_nonempty : p.big.Nonempty := famBig_nonempty _ _

def residual (m : p.MSK) (f : p.Public) (v : p.Proposal) : p.Residual :=
  fun i => p.target p.host m i - ∑ j, p.matrix p.host m f i j * v j

def decompose (y : p.Residual) (ij : p.Gadget) := binaryDigit (y ij.1) ij.2.val

def correctShort (v : p.Proposal) (c : p.Row → p.Small → p.d.Poly) : p.Proposal
  | .inl (i,w) => v (.inl (i,w)) + c i w
  | .inr j => v (.inr j)

def shifted (m : p.MSK) (v : p.Proposal) (y : p.Residual) : p.Proposal :=
  p.correctShort v fun i w => ∑ j, p.trap p.host m i w j * p.decompose y (i,j)

def finish (x : p.Proposal) (y : p.Residual) : p.Secret :=
  if x ∈ p.small then p.assemble x (p.decompose y) else 0

def attempt (m : p.MSK) (f : p.Public) (v : p.Proposal) : p.Secret :=
  let y := p.residual m f v
  p.finish (p.shifted m v y) y

def attemptPlan (m : p.MSK) (f : p.Public) (v : p.Proposal) : LaunchPlan p.Secret :=
  (p.d.matVec (p.matrix p.host m f) v).bind fun u =>
    let y := p.target p.host m - u
    (LaunchPlan.batch fun i : p.Row =>
      p.d.matVec (p.trap p.host m i) (fun j => p.decompose y (i,j))).map fun c =>
        p.finish (p.correctShort v c) y

theorem attempt_exact (m : p.MSK) (f : p.Public) (v : p.Proposal) :
    (p.attemptPlan m f v).eval = p.attempt m f v := by
  rw [attemptPlan,LaunchPlan.eval,p.d.matVec_exact]
  simp only [LaunchPlan.eval_map,LaunchPlan.eval,p.d.matVec_exact]
  rfl

def products := Fintype.card p.Row * Fintype.card p.Short +
  Fintype.card p.Row * p.mb * p.d.k

theorem attempt_count (m : p.MSK) (f : p.Public) (v : p.Proposal) (w : Artifact → ℕ) :
    (p.attemptPlan m f v).count w = p.products*p.d.calls*w explutDigitArt := by
  rw [attemptPlan,LaunchPlan.count,p.d.matVec_count]
  simp only [LaunchPlan.count_map,LaunchPlan.count,p.d.matVec_count,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,products,Small,Digit,Fintype.card_fin]
  ring

def secret (e : Env p.ports) : p.MSK :=
  p.d.unpack (ι := p.Master) (e.get .here).data

def publicMatrix (e : Env p.ports) : p.Public :=
  p.d.unpack (ι := p.Evaluated) (e.get (.prev .here)).data

def encodeKey (z : p.Secret) : Env p.results := .cons ⟨p.d.pack z⟩ .nil

theorem encodeKey_injective : Function.Injective p.encodeKey := by
  intro a b h
  exact p.d.pack_injective (congrArg (fun e : Env p.results => (e.get .here).data) h)

def encodeInputs (m : p.MSK) (f : p.Public) : Env p.ports :=
  .cons ⟨p.d.pack m⟩ (.cons ⟨p.d.pack f⟩ .nil)

theorem secret_encode (m : p.MSK) (f : p.Public) : p.secret (p.encodeInputs m f) = m :=
  p.d.unpack_pack m

theorem public_encode (m : p.MSK) (f : p.Public) : p.publicMatrix (p.encodeInputs m f) = f :=
  p.d.unpack_pack f

def preimageSampleGPU : Controller p.ports p.results where
  coinBytes := bytesFor p.bits
  program e b := (drawBits p.bits b).bind fun t =>
    (p.attemptPlan (p.secret e) (p.publicMatrix e) (p.d.propose p.box t)).map p.encodeKey

theorem preimageSample_count (e : Env p.ports) (b : ByteArray) (w : Artifact → ℕ) :
    (p.preimageSampleGPU.program e b).count w = bytesFor p.bits*w explutCoinArt +
      p.products*p.d.calls*w explutDigitArt := by
  simp only [preimageSampleGPU,LaunchPlan.count,LaunchPlan.count_map,drawBits,readCoins_count,
    attempt_count]

theorem preimageSample_run (e : Env p.ports) (b : ByteArray) :
    p.preimageSampleGPU.run e b = p.encodeKey (p.attempt (p.secret e) (p.publicMatrix e)
      (p.d.propose p.box (drawBits p.bits b).eval)) := by
  rw [Controller.run,preimageSampleGPU]
  simp only [LaunchPlan.eval,LaunchPlan.eval_map,attempt_exact]

theorem preimageSample_law (m : p.MSK) (f : p.Public) :
    (uniformCoinBytes (bytesFor p.bits)).map (p.preimageSampleGPU.run (p.encodeInputs m f)) =
      (Probability.PMF.uniformOfFinset p.big p.big_nonempty).map
        (fun v => p.encodeKey (p.attempt m f v)) := by
  have hp : (Probability.PMF.uniformOfFintype (Tape p.bits)).map
      (p.d.propose (ι := p.Short) p.box) =
        Probability.PMF.uniformOfFinset p.big p.big_nonempty := p.d.propose_law p.bound
  rw [← hp,← drawBits_law]
  conv_rhs => erw [PMF.map_comp,PMF.map_comp]
  apply congrArg (fun g => (uniformCoinBytes (bytesFor p.bits)).map g)
  funext b
  rw [preimageSample_run,secret_encode,public_encode]
  rfl

end Preimage

end SigabaNeo.Lattices.GPU.Tiles

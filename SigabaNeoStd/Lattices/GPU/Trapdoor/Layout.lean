import SigabaNeoStd.Lattices.GPU.Trapdoor.Run
import SigabaNeoStd.Lattices.GPU.Circuit.UniformLaw

/-!
# Little-endian word layout for TrapGen and SamplePre

The buffer is the concatenation of all potential input tapes. Unused
proposals have no influence. This is a description of the coin space,
so a caller can refill a single physical device buffer as needed.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor

open Cslib Cslib.Probability SigabaNeo.Lattices.Trapdoor.MP12
open scoped ENNReal
noncomputable section

open SigabaNeo.Lattices.Trapdoor.MP12.Profile
open SigabaNeo.Lattices.Trapdoor.MP12.Stream Geometric Hardware
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile

namespace Layout

set_option synthInstance.maxSize 2048

variable {α β : Type} {b w n m : ℕ}

def pair (f : Words64 n ≃ α) (g : Words64 m ≃ β) : Words64 (n+m) ≃ α × β :=
  (Fin.appendEquiv n m).symm.trans (Equiv.prodCongr f g)

def rows (k : ℕ) (f : Words64 n ≃ α) : Words64 (k*n) ≃ (Fin k → α) :=
  (finProdFinEquiv.symm.arrowCongr (Equiv.refl _)).trans <|
    (Equiv.curry _ _ _).trans <| Equiv.piCongrRight fun _ ↦ f

def keyWords (w : ℕ) := 136*1024*5 + w*(136*1024)*3

/-- The left block comes first. In the short block the outermost index
is the gadget digit, then the left-row index, then the coefficient. -/
def key (w : ℕ) : Words64 (keyWords w) ≃ KeyTape 1024 136 w 5 3 :=
  let coeff := (finProdFinEquiv (m := 136) (n := 1024)).symm
  let col := (finProdFinEquiv (m := w) (n := 136*1024)).symm.trans
    (Equiv.prodCongr (Equiv.refl _) coeff)
  pair ((rows (136*1024) (Equiv.refl (Words64 5))).trans
    (coeff.arrowCongr (Equiv.refl _)))
    ((rows (w*(136*1024)) (Equiv.refl (Words64 3))).trans
      (col.arrowCongr (Equiv.refl _)))

/-- Candidate slots are ordered by round, then by lane. The second
word of a two-word prefix lies 32 words after the first. -/
def laneIndex (d : ℕ) : Fin 768 × Fin d ≃ Fin (24*d*32) :=
  (Equiv.prodCongr (finProdFinEquiv (m := 24) (n := 32)).symm (Equiv.refl _)).trans <|
    (Equiv.prodAssoc _ _ _).trans <|
    (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans <|
    (Equiv.prodAssoc _ _ _).symm.trans <|
    (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv

theorem laneIndex_val (d : ℕ) (i : Fin 768) (j : Fin d) :
    (laneIndex d (i,j)).val = (i.val / 32 * d + j.val)*32 + i.val % 32 := by
  change i.val % 32 + 32 * (j.val + d * (i.val / 32)) = _
  ring

def warpWords (b : ℕ) := 24 * stepWords (whiteHalf b) * 32 + 24*3

def warp (b : ℕ) : Words64 (warpWords b) ≃ WhiteTape b :=
  pair (((laneIndex (stepWords (whiteHalf b))).symm.arrowCongr (Equiv.refl _)).trans
    (Equiv.curry _ _ _)) (rows 24 (Equiv.refl (Words64 3)))

def perturbWords (b w : ℕ) := ((136+w)*8)*warpWords b + 3

def proposal (b w : ℕ) : Words64 (perturbWords b w) ≃ Run.Proposal b w :=
  pair (rows ((136+w)*8) (warp b)) (Equiv.refl _)

def onlineWords (b w : ℕ) := columnWords b w * 1024

/-- Word j of coefficient i lives at j*N+i. -/
def online (b w : ℕ) : Words64 (onlineWords b w) ≃ Run.Online b w :=
  let coeff := (Equiv.punitProd (Fin 1024)).symm.trans (Fintype.equivFin (Unit × Fin 1024))
  let e := (Equiv.prodCongr coeff.symm (Equiv.refl (Fin (columnWords b w)))).trans <|
    (Equiv.prodComm _ _).trans finProdFinEquiv
  (e.symm.arrowCongr (Equiv.refl _)).trans (Equiv.curry _ _ _)

theorem online_at (b w : ℕ) (v : Words64 (onlineWords b w)) (i : Fin 1024)
    (j : Fin (columnWords b w)) :
    online b w v (Fintype.equivFin _ ((),i)) j = v (finProdFinEquiv (j,i)) := by
  change v (finProdFinEquiv (j, ((Fintype.equivFin _).symm
    (Fintype.equivFin _ ((),i))).2)) = _
  rw [Equiv.symm_apply_apply]

def sampleWords (b w : ℕ) := 128*perturbWords b w + onlineWords b w

def sample (b w : ℕ) : Words64 (sampleWords b w) ≃ Run.Tape b w :=
  pair (rows 128 (proposal b w)) (online b w)

def words (n : ℕ) (v : ByteArray) : Words64 n :=
  fun i ↦ ⟨(PtxSym.wordAt v i).toNat, UInt64.toNat_lt _⟩

/-- Use the same little-endian 64-bit ABI as the shared IR samplers. -/
theorem bytes [Fintype α] [Nonempty α] (f : Words64 n ≃ α) (g : α → β) :
    (uniformCoinBytes (8*n)).map (g ∘ f ∘ words n) = (PMF.uniformOfFintype α).map g := by
  rw [← PMF.uniformOfFintype_map_equiv f, PMF.map_comp]
  refine Draws.law _ _ fun v r h ↦ ?_
  have he : words n v = r := funext fun i ↦ Fin.ext (h i)
  simp only [Function.comp_apply, he]

/-- Exact behavior of the finite `uniform<P, Trials>` reader. The threshold
uses UINT64_MAX because the word size itself does not fit in a word. -/
def uniform (q : ℕ) [NeZero q] : (k : ℕ) → Words64 k → Option (Fin q)
  | 0, _ => none
  | k+1, r =>
    if (r 0).val < ((2^64-1) / q) * q then some (Fin.ofNat q (r 0).val)
    else uniform q k (Fin.tail r)

private theorem uniform_eq (q : ℕ) [NeZero q] (h : (2^64-1) / q = 2^64 / q) (k : ℕ) :
    uniform q k = Algo.Rejection.first (2^64) q k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext r
    rw [uniform, Algo.Rejection.first, h, ih]
    rfl

/-- Any missing coefficient fails the whole key. Read the public and
secret polynomials back from the transformed buffers. -/
def trapGen (b w : ℕ) (v : ByteArray) : Option (Public w × Secret w) := do
  let r := key w (words (keyWords w) v)
  let a ← (collect fun i ↦ uniform 2013265921 5 (r.1 i)).map (leftEquiv 1024 136 2013265921)
  let x ← (collect fun i ↦ uniform 5 3 (r.2 i)).map (codeEquiv 1024 136 w 5)
  return Transform.readKey b a (SigabaNeo.Lattices.Trapdoor.MP12.decode 2 x)

theorem trapGen_eq (b : ℕ) (hw : w ≤ 60) :
    trapGen b w = keyGen b ∘ key w ∘ words (keyWords w) := by
  funext v
  simp only [trapGen, uniform_eq 2013265921 (by decide), uniform_eq 5 (by decide),
    Transform.readKey_eq b hw]
  rfl

theorem key_law (b : ℕ) (hw : w ≤ 60) :
    (uniformCoinBytes (8*keyWords w)).map (trapGen b w) =
      (PMF.uniformOfFintype (KeyTape 1024 136 w 5 3)).map (keyGen b) := by
  rw [trapGen_eq b hw]
  exact bytes (key w) (keyGen b)

/-- Key and failure together under the bit-tape convention of Fixed circuits. -/
theorem key_bits (b : ℕ) (hw : w ≤ 60) :
    SigabaNeo.Fixed.law (8*(8*keyWords w)) (fun r ↦ trapGen b w (tapeBytes r)) =
      (PMF.uniformOfFintype (KeyTape 1024 136 w 5 3)).map (keyGen b) := by
  rw [← tapeBytes_map _ (trapGen b w), key_law b hw]

theorem public_uniform (b : ℕ) (hw : w ≤ 60) :
    CloseTo (((uniformCoinBytes (8*keyWords w)).map (trapGen b w)).map
      (Option.map Prod.fst)) ((PMF.uniformOfFintype (Public w)).map some)
      (2^131 : ℝ≥0∞)⁻¹ := by
  rw [key_law b hw]
  exact keyGen_uniform b hw

theorem trapGen_correct (hb : 2 ≤ b) (hc : 2013265921 ≤ b^w) (hw : w ≤ 60)
    {v : ByteArray} {a : Public w} {t : Secret w} (hk : trapGen b w v = some (a,t)) :
    Generated b a t ∧ ∀ j i l, |(t j i).coeffs l| ≤ (2 : ℤ) := by
  rw [trapGen_eq b hw, Function.comp_apply] at hk
  exact ⟨⟨hb, hc, hw, _, hk⟩, (generated_row (η := 2) (b := b) hk).2⟩

variable {a : Public w} {t : Secret w} (h : Generated b a t) (u : Target)

def samplePre := Run.samplePre h u ∘ sample b w ∘ words (sampleWords b w)

/-- The transform implementation and the sequential coefficient calculation
agree for every tape, including every possible failure. -/
theorem samplePre_eq :
    samplePre h u = Run.reference h u ∘ sample b w ∘ words (sampleWords b w) := by
  rw [samplePre, Run.samplePre_eq]

theorem samplePre_distribution :
    (uniformCoinBytes (8*sampleWords b w)).map (samplePre h u) = samplePreLaw h u :=
  (bytes (sample b w) (Run.samplePre h u)).trans (Run.samplePre_law h u)

theorem samplePre_correct {v : ByteArray} {x : Generated.Coordinates w}
    (hx : samplePre h u v = some x) :
    (∑ i, a i * readMod (ι := Fin 136 ⊕ Fin w) (N := 1024) 2013265921 x i = u) ∧
      ∀ i, |x i| < 2^63 :=
  Run.samplePre_ok h u (r := sample b w (words (sampleWords b w) v)) hx

theorem hides {t' : Secret w} (h' : Generated b a t') :
    CloseTo ((uniformCoinBytes (8*sampleWords b w)).map (samplePre h u))
      ((uniformCoinBytes (8*sampleWords b w)).map (samplePre h' u))
      (ENNReal.ofReal (1/2^148)) := by
  rw [samplePre_distribution, samplePre_distribution]
  exact samplePre_hides h u h'

/-- Public output of the endpoint. Failure codes, counters and timings
belong to the caller. A failed sample exposes no partial coefficients. -/
structure Output (n : ℕ) where
  ok : Bool
  x : Fin n → Int64

def encode : Option (Generated.Coordinates w) → Output ((136+w)*1024)
  | none => ⟨false, fun _ ↦ 0⟩
  | some x => ⟨true, fun i ↦ Int64.ofInt (x (outputOrder w i))⟩

def Output.read (z : Output ((136+w)*1024)) : Option (Generated.Coordinates w) :=
  if z.ok then some fun i ↦ (z.x ((outputOrder w).symm i)).toInt else none

def output := encode ∘ samplePre h u

theorem read_output (v : ByteArray) : (output h u v).read = samplePre h u v := by
  rw [output, Function.comp_apply]
  cases e : samplePre h u v with
  | none => rfl
  | some x =>
    simp only [encode, Output.read, ↓reduceIte, Option.some.injEq, Equiv.apply_symm_apply]
    funext i
    have hi := abs_lt.mp ((samplePre_correct h u e).2 i)
    exact Int64.toInt_ofInt_of_le hi.1.le hi.2

theorem output_eq (v : ByteArray) :
    output h u v = encode (Run.reference h u (sample b w (words (sampleWords b w) v))) := by
  rw [output, samplePre_eq]
  rfl

theorem output_distribution :
    ((uniformCoinBytes (8*sampleWords b w)).map (output h u)).map Output.read =
      samplePreLaw h u := by
  rw [PMF.map_comp, show Output.read ∘ output h u = samplePre h u from funext (read_output h u)]
  exact samplePre_distribution h u

/-- The same joint distribution of status and signed coefficients on
the little-endian bit tape used by Fixed circuits. -/
theorem output_bits :
    SigabaNeo.Fixed.law (8*(8*sampleWords b w)) (fun r ↦ output h u (tapeBytes r)) =
      (samplePreLaw h u).map encode := by
  rw [← tapeBytes_map _ (output h u), ← samplePre_distribution, PMF.map_comp]
  rfl

theorem output_hides {t' : Secret w} (h' : Generated b a t') :
    CloseTo ((uniformCoinBytes (8*sampleWords b w)).map (output h u))
      ((uniformCoinBytes (8*sampleWords b w)).map (output h' u))
      (ENNReal.ofReal (1/2^148)) := by
  simpa only [output, PMF.map_comp] using (hides h u h').map encode

variable (hb : 2 ≤ b) (hc : 2013265921 ≤ b^w) (hw : w ≤ 60) (target : Public w → Target)

def observe := Run.observe hb hc hw target ∘ pair (key w) (sample b w) ∘
  words (keyWords w + sampleWords b w)

theorem observe_distribution :
    (uniformCoinBytes (8*(keyWords w + sampleWords b w))).map (observe hb hc hw target) =
      joint hb hc hw target :=
  (bytes (pair (key w) (sample b w)) (Run.observe hb hc hw target)).trans
    (Run.observe_law hb hc hw target)

theorem close :
    CloseTo ((uniformCoinBytes (8*(keyWords w + sampleWords b w))).map (observe hb hc hw target))
      (ideal b target) (ENNReal.ofReal (1/2^130)) := by
  rw [observe_distribution]
  exact joint_close hb hc hw target

end Layout

end
end SigabaNeo.Lattices.GPU.Trapdoor

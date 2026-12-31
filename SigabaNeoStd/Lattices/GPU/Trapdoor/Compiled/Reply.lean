import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Finish
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Read
import SigabaNeoStd.Lattices.GPU.Trapdoor.Layout

/-!
# Inputs to the last launch of each profile

The incoming state accounts separately for the product of the first
136 rows and for the `w` rows already written by the gadget kernel. The
product modulo the second prime is consumed only by a profile with two
corrections.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Finish
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 530000

open Cslib SigabaNeo.Lattices.Trapdoor.MP12 Profile Transform
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile

noncomputable section

variable {w : ℕ}

abbrev Position (w : ℕ) := Fin ((136+w)*1024)
abbrev Digits (w : ℕ) := ZV (flatRows (Fin w) 1024)

/-- Both the lift and the final launch read this proposal in physical order. -/
def proposalWord (x : Generated.Coordinates w) (i : ℕ) : ℤ :=
  x (outputOrder w (Fin.ofNat _ i))

theorem proposalWord_at (x : Generated.Coordinates w) (i : Position w) :
    proposalWord x i.val = x (outputOrder w i) := by
  rw [proposalWord,show Fin.ofNat _ i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)]

def product (key : Secret w) (z : Digits w) (r : Fin 136) (k : Fin 1024) :=
  mainTable.correctLimb (fun j ↦ key j r) (asPolys (ι := Fin w) (N := 1024) z) k

/-- The same product modulo the second prime. -/
def auxiliary (key : Secret w) (z : Digits w) (r : Fin 136) (k : Fin 1024) :=
  auxTable.correctLimb (fun j ↦ key j r) (asPolys (ι := Fin w) (N := 1024) z) k

def offset (i : Fin 136 ⊕ Fin w) (k : Fin 1024) : Position w :=
  finProdFinEquiv (finSumFinEquiv i,k)

theorem atOffset (i : Fin 136 ⊕ Fin w) (k : Fin 1024) :
    outputOrder w (offset i k) = Fintype.equivFin _ (i,k) := by
  simp [offset,outputOrder]

theorem upper_val (r : Fin 136) (k : Fin 1024) :
    (offset (w := w) (.inl r) k).val = k.val + 1024*r.val := by
  rw [offset,finProdFinEquiv_apply_val]
  rfl

theorem lower_val (j : Fin w) (k : Fin 1024) :
    (offset (.inr j) k).val = k.val + 1024*(136+j.val) := by
  rw [offset,finProdFinEquiv_apply_val]
  rfl

theorem at_upper (b : ℕ) (key : Secret w) (z : Digits w) (r : Fin 136) (k : Fin 1024) :
    Recovery.outputCorrection b key z (outputOrder w (offset (w := w) (.inl r) k)) =
      Recovery.finish b w (product key z r k) (auxiliary key z r k) := by
  simp only [atOffset, Recovery.outputCorrection, Equiv.symm_apply_apply]
  rfl

/-- The second residue does not affect a profile with one correction. -/
theorem finish_congr {b a x y : ℕ} (h : Recovery.corrections b w ≠ 1 → x = y) :
    Recovery.finish b w a x = Recovery.finish b w a y := by
  unfold Recovery.finish
  split
  · rfl
  · rw [h ‹_›]

theorem at_lower (b : ℕ) (key : Secret w) (z : Digits w) (j : Fin w) (k : Fin 1024) :
    Recovery.outputCorrection b key z (outputOrder w (offset (.inr j) k)) =
      z (Fintype.equivFin _ (j,k)) := by
  simp only [atOffset, Recovery.outputCorrection, Equiv.symm_apply_apply]

theorem position (i : Position w) : ∃ j k, offset j k = i := by
  obtain ⟨⟨u,k⟩,rfl⟩ := finProdFinEquiv.surjective i
  exact ⟨finSumFinEquiv.symm u,k,by rw [offset, Equiv.apply_symm_apply]⟩

/-- Signed rows written by the gadget kernel and preserved by the final launch. -/
def Lower (p : Generated.Coordinates w) (digits : Option (Digits w)) (out : Buffer)
    (m : Mem) : Prop :=
  ∀ z, digits = some z → ∀ j : Fin w, ∀ k : Fin 1024,
    out.initialized m 8 (offset (.inr j) k).val
      (((p (Fintype.equivFin _ (Sum.inr j,k)) + z (Fintype.equivFin _ (j,k))) % 2^64).toNat)

/-- Conditions on the actual launch operands. The gadget stage computes
the lower block before the product stage fills the upper scratch buffer. -/
structure Ready (b : ℕ) (key : Secret w) (p : Generated.Coordinates w)
    (digits : Option (Digits w)) (out : Buffer) (m : Mem) (f : Data) : Prop where
  status : f.status = 0 ↔ digits.isSome
  proposal : ∀ r k, f.proposal (offset (w := w) (.inl r) k).val =
    p (Fintype.equivFin _ (Sum.inl r,k))
  first : ∀ z, digits = some z → ∀ r k,
    (f.upper (offset (w := w) (.inl r) k).val).val = product key z r k
  second : Recovery.corrections b w ≠ 1 → ∀ z, digits = some z → ∀ r k,
    (f.aux (offset (w := w) (.inl r) k).val).val = auxiliary key z r k
  last : Lower p digits out m

/-- Only the boolean status and the signed coefficient bytes are public. -/
def Matches {n : ℕ} (out : Buffer) (m : Mem) (z : Layout.Output n) :=
  (∃ s, out.initialized m 4 (2*n) s ∧ (s = 0 ↔ z.ok)) ∧
  ∀ i : Fin n, out.initialized m 8 i.val (z.x i).toBitVec.toNat

variable {b : ℕ} {draw work out : Buffer} {heap : List Alloc} {f : Data} {s : State (Id w)}

private theorem stored (h : Output (machine b w draw work out heap) (writes out f)
    (out.image 8 (f.value b w)) s) {i : ℕ} (hi : i < (136+w)*1024)
    (go : f.status ≠ 0 ∨ i < 139264) :
    out.initialized s.mem 8 i (f.value b w i) := by
  apply h.read
  · unfold Data.value
    split <;> omega
  obtain ⟨t,he⟩ := covers (x := 4*(136+w)) (i := i) (by omega)
  exact ⟨t,fun _ e => ⟨he.symm ▸ go,he.symm ▸ e⟩⟩

private theorem read_status (ok : Input b w draw work out heap f)
    (h : Output (machine b w draw work out heap) (writes out f) (out.image 8 (f.value b w)) s) :
    out.initialized s.mem 4 (WorkLayout.ap w) f.status :=
  h.keep ok.status (fun t l e a => free t l a.2 (.inr e))

/-- The launch publishes the status and the signed preimage of the
profile. The upper rows are recovered with the number of residues
selected by `Recovery.corrections`. -/
theorem reply {key : Secret w} {p : Generated.Coordinates w} {ds : Option (Digits w)}
    (ok : Input b w draw work out heap f)
    (hr : Ready b key p ds out (machine b w draw work out heap).init f) :
    ∃ s, Result (machine b w draw work out heap) s ∧ Matches out s.mem
      (Layout.encode (ds.map (fun z ↦ p + Recovery.outputCorrection b key z))) := by
  obtain ⟨s,h⟩ := execute ok
  have hs := read_status ok h
  refine ⟨s,h.finished,⟨f.status,hs,?_⟩,?_⟩
  · rw [hr.status]
    cases ds <;> rfl
  intro i
  have hi : i.val < (136+w)*1024 := by have := i.isLt; omega
  cases ds with
  | none =>
    have hf : f.status ≠ 0 := fun e => by cases hr.status.mp e
    have hz := stored h hi (.inl hf)
    rw [Data.value,ite_eq_right hf] at hz
    exact hz
  | some z =>
    have hp := hr.status.mpr rfl
    simp only [Option.map_some,Layout.encode,Int64.toBitVec_ofInt,BitVec.toNat_ofInt,
      Pi.add_apply,Nat.cast_pow,Nat.cast_ofNat]
    obtain ⟨r|j,k,rfl⟩ := position i
    · have hem := upper_val (w := w) r k
      have hu := stored h hi (.inr (by omega))
      rw [Data.value,ite_eq_left hp,hr.proposal,hr.first z rfl,
        finish_congr (fun hc => hr.second hc z rfl r k)] at hu
      rw [at_upper,atOffset]
      exact hu
    · rw [at_lower,atOffset]
      apply h.keep (hr.last z rfl j k)
      intro t l e a
      have he := Buffer.unique e a.2
      have := a.1.resolve_left (not_not.mpr hp)
      have := lower_val j k
      omega

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Finish

import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.UniformOutput
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Key

/-!
# The decoded key and the bytes produced by uniform_kernel

The public left block and both small-secret limbs are still in coefficient
order. On exhaustion the status alone is observable to the caller.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open KeyLayout
open Maximum SigabaNeo.Lattices.Trapdoor.MP12.Stream


open Cslib Gates SigabaNeo.Lattices.Trapdoor.MP12 Profile
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile

noncomputable section
variable {b w : ℕ} {key coins : Buffer} {heap : List Alloc} {v : ByteArray} {m : Mem}

def leftDraw (w : ℕ) (v : ByteArray) (i : LeftIndex) :=
  Layout.uniform 2013265921 5 ((rawKey w v).1 i)

def shortDraw (w : ℕ) (v : ByteArray) (i : SecretIndex w) :=
  Layout.uniform 5 3 ((rawKey w v).2 i)

theorem leftDraw_eq (w : ℕ) (v : ByteArray) (i : LeftIndex) :
    leftDraw w v i = left (inputWords v) (finProdFinEquiv i).val := by
  unfold leftDraw left
  congr 1
  funext j
  unfold Tape.window
  rw [Nat.add_comm]
  rfl

theorem shortDraw_eq (w : ℕ) (v : ByteArray) (i : SecretIndex w) :
    shortDraw w v i = secret (inputWords v) (secretIndex w i).val := by
  unfold shortDraw secret
  congr 1
  funext j
  unfold Tape.window
  rw [Nat.add_assoc,Nat.add_comm _ j.val]
  rfl

theorem success (v : ByteArray) :
    limit w (inputWords v) = 0 ↔ (∀ i, (leftDraw w v i).isSome) ∧
      (∀ i, (shortDraw w v i).isSome) := by
  rw [exhausted]
  simp only [leftDraw_eq,shortDraw_eq]
  constructor
  · rintro ⟨l,s⟩
    refine ⟨fun i => l _ (finProdFinEquiv i).isLt,fun i => s _ ?_⟩
    have := offsets w
    have := (secretIndex w i).isLt
    omega
  · rintro ⟨l,s⟩
    constructor
    · intro j hj
      obtain ⟨i,e⟩ := (finProdFinEquiv (m := 136) (n := 1024)).surjective ⟨j,hj⟩
      simpa only [e] using l i
    · intro j hj
      have := offsets w
      obtain ⟨i,e⟩ := (secretIndex w).surjective ⟨j,by omega⟩
      simpa only [e] using s i

/-- The coefficient words of a key, without the status word. -/
def Payload (key : Buffer) (m : Mem) (a : Public w) (t : Secret w) : Prop :=
  (∀ i : LeftIndex, key.initialized m 4 (16400+(finProdFinEquiv i).val)
    ((a (.inl i.1)).coeffs i.2).val) ∧
  ∀ i : SecretIndex w,
    let v := (t i.1 i.2.1).coeffs i.2.2
    key.initialized m 4 (secretLo w+(secretIndex w i).val) (Recovery.residue v 2013265921) ∧
    key.initialized m 4 (secretHi w+(secretIndex w i).val) (Recovery.residue v 1811939329)

def Matches (key : Buffer) (m : Mem) : Option (Public w × Secret w) → Prop
  | none => key.initialized m 4 (flagIndex w) 1
  | some (a,t) => key.initialized m 4 (flagIndex w) 0 ∧ Payload key m a t

/-- The key whose coefficients the kernel stores on every tape. A failed
window contributes the zero candidate, which is the secret coefficient -2. -/
def drawn (b w : ℕ) (v : ByteArray) : Public w × Secret w :=
  Transform.readKey b (leftEquiv 1024 136 2013265921 fun i => result (leftDraw w v i))
    (SigabaNeo.Lattices.Trapdoor.MP12.decode 2
      (codeEquiv 1024 136 w 5 fun i => result (shortDraw w v i)))

theorem collect_result {ι : Type} [Fintype ι] {q : ℕ} [NeZero q] (f : ι → Option (Fin q)) :
    collect f = if ∀ i, (f i).isSome then some fun i => result (f i) else none := by
  unfold collect
  split
  · rename_i h
    exact congrArg some (funext fun i => Option.get_eq_getD (h := h i) (fallback := 0))
  · rfl

theorem limit_cases (f : Tape) : limit w f = 0 ∨ limit w f = 1 := by
  obtain ⟨t,ht⟩ := attained (w := w) f
  have := damage_le f (first t)
  omega

theorem trapGen_some (h : limit w (inputWords v) = 0) :
    Layout.trapGen b w v = some (drawn b w v) := by
  obtain ⟨l,s⟩ := (success (w := w) v).mp h
  change (do
    let a ← (collect (leftDraw w v)).map (leftEquiv 1024 136 2013265921)
    let x ← (collect (shortDraw w v)).map (codeEquiv 1024 136 w 5)
    pure (Transform.readKey b a (SigabaNeo.Lattices.Trapdoor.MP12.decode 2 x))) = _
  rw [collect_result,collect_result,ite_eq_left l,ite_eq_left s]
  rfl

theorem trapGen_none (h : limit w (inputWords v) ≠ 0) :
    Layout.trapGen b w v = none := by
  change (do
    let a ← (collect (leftDraw w v)).map (leftEquiv 1024 136 2013265921)
    let x ← (collect (shortDraw w v)).map (codeEquiv 1024 136 w 5)
    pure (Transform.readKey b a (SigabaNeo.Lattices.Trapdoor.MP12.decode 2 x))) = _
  rw [collect_result,collect_result]
  by_cases l : ∀ i, (leftDraw w v i).isSome
  · by_cases s : ∀ i, (shortDraw w v i).isSome
    · exact absurd ((success (w := w) v).mpr ⟨l,s⟩) h
    · rw [ite_eq_left l,ite_eq_right s]
      rfl
  · rw [ite_eq_right l]
    rfl

/-- Every coefficient word is stored on every tape, including a failed one. -/
theorem drawnPayload (hw : w ≤ 60) (h : fills w key (inputWords v) m) :
    Payload key m (drawn b w v).1 (drawn b w v).2 := by
  rw [drawn,Transform.readKey_eq b (by omega)]
  constructor
  · intro i
    have out := h.2.1 (finProdFinEquiv i).val (finProdFinEquiv i).isLt
    rw [← leftDraw_eq w] at out
    exact out
  · intro i
    have out := h.2.2 (secretIndex w i).val (by have := offsets w; have := (secretIndex w i).isLt; omega)
    rw [← shortDraw_eq w] at out
    exact out

theorem matchKey (hw : w ≤ 60) (h : fills w key (inputWords v) m) :
    Matches key m (Layout.trapGen b w v) := by
  rcases limit_cases (w := w) (inputWords v) with e|e
  · rw [trapGen_some e]
    exact ⟨e ▸ h.1,drawnPayload hw h⟩
  · rw [trapGen_none (w := w) (b := b) (by omega)]
    change key.initialized m 4 (flagIndex w) 1
    exact e ▸ h.1

/-- Unlike the subtraction stage, this result also applies to a failed key
tape. It uses the complete PTX body and the original 64-thread blocks. -/
theorem trapdoor (hb : 2 ≤ b) (hc : 2013265921 ≤ b^w) (hw : w ≤ 60)
    {art : Artifact} (decoded : decodeEntry art = some (kernel w))
    (x : SigabaNeo.Fixed.Env []) (r : BitVec (trapdoorSample b w).circuit.coins)
    (h : Input w key coins heap (inputWords (tapeBytes
      (r.cast (trapdoorSample_correct b hw).coins).toFin))) :
    ∃ d, decodeEntry art = some d ∧
      Maximum.Executes ((launch w key coins heap).prog d)
        (touches (writes (w := w) key) (status w key))
        (fun y => Matches key y.mem (readKeyOutput ((trapdoorSample b w).circuit.run x r))) := by
  refine ⟨_,decoded,?_⟩
  rw [trapdoorSample_read hb hc hw]
  exact (execute h).map fun _ hy => matchKey hw (filled hy.1 hy.2)

/-- The committed artifact decodes to the base-two member of the family. -/
theorem decoded : decodeEntry uniformArt = some (kernel 31) :=
  binary.symm ▸ uniform_ptx_decoded

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform

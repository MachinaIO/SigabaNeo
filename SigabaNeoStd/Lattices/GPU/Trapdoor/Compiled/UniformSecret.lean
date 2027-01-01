import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Uniform
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttPair
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixWords

/-!
# Forward transforms of the key written by uniform_kernel

The coefficient words of a generated key feed the actual forward NTT
launches. The two-limb grid stores both transformed planes of the short
secret and the one-limb grid stores the transformed left block. The only
hypothesis on the key is that it was generated, which bounds the secret
coefficients, so every stored word is the canonical residue.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform

open SigabaNeo.Lattices.RingMatrix (reduce)
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open KeyLayout
open Cslib Gates SigabaNeo.Lattices.Trapdoor.MP12 Profile Transform
open scoped SigabaNeo.Lattices.GPU.Trapdoor.Profile

noncomputable section

variable {w radix : ℕ} {key : Buffer} {M : Mem} {pub : Public w} {t : Secret w}

/-- The flat position of a secret coefficient in the order of the NTT rows. -/
theorem secretIndex_val {w : ℕ} (j : Fin w) (i : Fin 136) (k : Fin 1024) :
    (secretIndex w (j,i,k)).val = (j.val*136+i.val)*1024+k.val := by
  change k.val + 1024*i.val + 136*1024*j.val = _
  omega

/-- The flat position of a left coefficient in the order of the NTT rows. -/
theorem leftIndex_val (i : Fin 136) (k : Fin 1024) :
    (finProdFinEquiv ((i,k) : LeftIndex)).val = i.val*1024+k.val := by
  change k.val + 1024*i.val = _
  omega

/-- Every coefficient of a generated secret has absolute value at most two. -/
theorem secret_bound (gen : Generated radix pub t) (j : Fin w) (i : Fin 136) (k : Fin 1024) :
    |(t j i).coeffs k| ≤ 2 :=
  (generated_row (η := 2) (b := radix) gen.generated.choose_spec).2 j i k

/-- The word stored by `uniform_kernel` is the canonical residue of a short coefficient. -/
theorem residue_short {v : ℤ} (h : |v| ≤ 2) {p : ℕ} [NeZero p] (hl : 2 < p) (hu : p < 2^31) :
    Recovery.residue v p = (v : ZMod p).val := by
  rw [abs_le] at h
  apply Nat.cast_injective (R := ℤ)
  rw [Recovery.residue_eq hu (by omega) (by omega),ZMod.val_intCast]

/-- The forward two-limb grid on the secret words of a generated key stores
both transformed planes of the short secret. -/
theorem secretTransforms (gen : Generated radix pub t) (h : Payload key M pub t)
    (b : Ntt.Pair (w*136)) (r : b.Ready true)
    (lo : key.Feeds M b.lo.src (b.start true) 4 (w*136*1024) (secretLo w) 0)
    (hi : key.Feeds M b.hi.src (b.start true) 4 (w*136*1024) (secretHi w) 0) :
    ∃ s, Result (Ntt.machine (w*136) 2 b.packed b.heap true) s ∧
      SecretWords b.lo.dst s.mem mainTable t ∧ SecretWords b.hi.dst s.mem auxTable t := by
  obtain ⟨-,sec⟩ := h
  let col (u : Fin (w*136)) : Negacyclic ℤ 1024 :=
    t ⟨u.val/136,by have : u.val < w*136 := u.isLt; omega⟩ ⟨u.val%136,Nat.mod_lt _ (by decide)⟩
  have words (u : Fin (w*136)) (k : Fin 1024) :=
    sec (⟨u.val/136,by have : u.val < w*136 := u.isLt; omega⟩,⟨u.val%136,Nat.mod_lt _ (by decide)⟩,k)
  have place (u : Fin (w*136)) (k : Fin 1024) :
      (secretIndex w ((⟨u.val/136,by have : u.val < w*136 := u.isLt; omega⟩ : Fin w),
        (⟨u.val%136,Nat.mod_lt _ (by decide)⟩ : Fin 136),k)).val = u.val*1024+k.val := by
    rw [secretIndex_val]
    dsimp only
    omega
  have small (u : Fin (w*136)) (k : Fin 1024) : |(col u).coeffs k| ≤ 2 := secret_bound gen _ _ k
  obtain ⟨s,hs,outLo,outHi⟩ := Ntt.Pair.forward r
    (fun u => reduce 1024 2013265921 (col u)) (fun u => reduce 1024 1811939329 (col u))
    (fun u k => by
      have e := (words u k).1
      rw [place u k,residue_short (small u k) (by decide) (by decide)] at e
      exact lo.tail (by have : u.val < w*136 := u.isLt; have := k.isLt; omega) e)
    (fun u k => by
      have e := (words u k).2
      rw [place u k,residue_short (small u k) (by decide) (by decide)] at e
      exact hi.tail (by have : u.val < w*136 := u.isLt; have := k.isLt; omega) e)
  have back (j : Fin w) (i : Fin 136) :
      col ⟨j.val*136+i.val,by have := j.isLt; have := i.isLt; omega⟩ = t j i := by
    have hi := i.isLt
    have ej : (⟨(j.val*136+i.val)/136,by have := j.isLt; omega⟩ : Fin w) = j :=
      Fin.ext (by dsimp only; omega)
    have ei : (⟨(j.val*136+i.val)%136,Nat.mod_lt _ (by decide)⟩ : Fin 136) = i :=
      Fin.ext (by dsimp only; omega)
    change t _ _ = t j i
    rw [ej,ei]
  refine ⟨s,hs,fun j i k => ?_,fun j i k => ?_⟩
  · have e := outLo ⟨j.val*136+i.val,by have := j.isLt; have := i.isLt; omega⟩ k
    rwa [back j i] at e
  · have e := outHi ⟨j.val*136+i.val,by have := j.isLt; have := i.isLt; omega⟩ k
    rwa [back j i] at e

/-- The forward one-limb grid on the left words of a key stores the
transformed left block. -/
theorem leftTransforms (h : Payload key M pub t)
    (b : Ntt.Batch 136) (r : b.Ready true mainTable)
    (feeds : key.Feeds M b.ports.src (b.start true) 4 (136*1024) 16400 0) :
    ∃ s, Result (Ntt.machine 136 1 b.packed b.heap true) s ∧
      ∀ (i : Fin 136) (k : Fin 1024),
        b.ports.dst.initialized s.mem 4 (i.val*1024+k.val)
          (mainTable.transform (pub (.inl i)) k).val := by
  obtain ⟨left,-⟩ := h
  obtain ⟨s,hs,out,-⟩ := Ntt.Batch.forward r (fun i => pub (.inl i)) fun i k => by
    have e := left (i,k)
    rw [leftIndex_val] at e
    exact feeds.tail (by have := i.isLt; have := k.isLt; omega) e
  exact ⟨s,hs,out⟩

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform

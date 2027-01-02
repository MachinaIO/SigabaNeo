import SigabaNeoStd.GPU.PTX.Block.Reported

/-! # Preserving decoded words outside a kernel's write set -/

namespace PtxSym.Block.Word

open SigabaNeo.Hardware.PTX Lachesis.Exec

variable {M N : Mem} {k b w v i n a p seed : ℕ} {f : ℕ → List Edit}
  {es : List Edit} {report : ℕ → ℕ}

theorem At.agree (h : At M k b w v) (eq : ∀ l, bytes k b w l → M l = N l) : At N k b w v :=
  ⟨h.1,fun j hj => (eq _ ⟨j,hj,rfl⟩).symm.trans (h.2 j hj)⟩

theorem At.patch_of (h : At M k b w v) (miss : ∀ l, bytes k b w l → ¬touches es l) :
    At (patch M es) k b w v :=
  h.agree fun l hl => (patch_miss (miss l hl)).symm

theorem At.scatter_of (h : At M k b w v)
    (miss : ∀ l, bytes k b w l → ∀ i < n, ¬touches (f i) l) :
    At (scatter M n f) k b w v :=
  h.agree fun l hl => (scatter_miss (miss l hl)).symm

theorem At.put_of (h : At M k b w v) {width z : ℕ}
    (miss : ∀ l, bytes k b w l → ¬bytes a p width l) : At (put M a p width z) k b w v :=
  h.agree fun l hl => frame l (miss l hl)

theorem reported_at {e : Edit} (hi : i < n) (mem : e ∈ f i) (val : e.val < 2^(8*e.width))
    (unique : ∀ j < n, ∀ u ∈ f j, ∀ l, e.covers l → u.covers l → i = j ∧ e = u)
    (free : ∀ l, e.covers l → ¬bytes a p 4 l) :
    At (reported M n f a p seed report) e.slot e.start e.width e.val :=
  (scatter_at hi mem val unique).put_of free

end PtxSym.Block.Word

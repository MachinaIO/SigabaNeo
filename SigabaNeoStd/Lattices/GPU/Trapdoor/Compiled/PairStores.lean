import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Partials

/-! # Both 64-bit stores of a block total -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Digits

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

variable {s : Shape} {dst i b : ℕ} {ℓ : KLaunch} {d : KDecoded} {M : Mem}
  {W : Loc → Prop}

def bottom (s : Shape) (i : ℕ) (z : ℤ) (m : Mem) := Word.put m 3 (location s i) 8 (lo z)

theorem Buffer.access (placed : Placed ℓ.allocs) (buf : Buffer s dst ℓ.allocs)
    (adm : ℓ.Admits d) (ord : Ordinary d) (cluster : ℓ.cluster = (1,1,1))
    (c t : ℕ) (idx : i < planes*s.tiles)
    (addr : b = dst+16*(s.stride*s.n+i)) :
    let e := ℓ.env d c t
    e.elems .generic 8 1 (IntOp.disp b) = some [Word.heapBytes 3 (location s i) 8] ∧
    e.elems .generic 8 1 (ofInt 64 ((b:ℤ)+8)) = some [Word.heapBytes 3 (location s i+8) 8] := by
  have lt := buf.bounds placed idx
  have eq : IntOp.disp b = dst+16*(s.stride*s.n)+8*(2*i) := by rw [disp_eq (by omega)]; omega
  have eq' : ofInt 64 ((b:ℤ)+8) = dst+16*(s.stride*s.n)+8*(2*i+1) := by
    rw [show (b:ℤ)+8 = ↑(b+8 : ℕ) by simp,asNat,Nat.mod_eq_of_lt (by omega)]
    omega
  have low := Region.generic buf placed adm ord cluster c t (by decide)
    (i:=2*i) (by omega)
  have high := Region.generic buf placed adm ord cluster c t (by decide)
    (i:=2*i+1) (by omega)
  rw [← eq,show origin s+8*(2*i) = location s i by unfold location; omega] at low
  rw [← eq',show origin s+8*(2*i+1) = location s i+8 by unfold location; omega] at high
  exact ⟨low,high⟩

theorem stores (placed : Placed ℓ.allocs) (buf : Buffer s dst ℓ.allocs)
    (adm : ℓ.Admits d) (ord : Ordinary d) (cluster : ℓ.cluster = (1,1,1))
    (c t : ℕ) (idx : i < planes*s.tiles) (z : ℤ)
    (allow : ∀ l, Word.touches (halves s i z) l → W l)
    (addr : b = dst+16*(s.stride*s.n+i)) :
    let L := bottom s i z M
    let N := Word.patch M (halves s i z)
    let e := ℓ.env d c t
    Written W M L (Store e L .generic 8 (IntOp.disp b) (lo z)) ∧
    Written W L N (Store e N .generic 8 (ofInt 64 ((b:ℤ) + 8)) (hi z)) := by
  obtain ⟨low,high⟩ := Buffer.access placed buf adm ord cluster c t idx addr
  exact ⟨Word.store _ _ low (fun l h => allow l ⟨_,.head _,h⟩),
    Word.store _ _ high (fun l h => allow l ⟨_,.tail _ (.head _),h⟩)⟩

theorem follower {k : ℕ} (hk : k < 256) :
    taken (bit (Cmp.ne.on 32 true k 0)) = decide (k ≠ 0) := by
  rw [taken_bit,Bool.eq_iff_iff]
  simp only [Cmp.on,ite_true,Cmp.test,bne_iff_ne,decide_eq_true_eq]
  unfold Lachesis.toInt
  split_ifs <;> omega

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum

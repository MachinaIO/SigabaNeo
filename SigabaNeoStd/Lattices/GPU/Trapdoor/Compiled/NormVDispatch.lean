import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormVFree
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.PairStores

/-! # The two scalar stores performed by a reduction leader -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Digits

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

variable {s : Shape} {src dst i j : ℕ} {heap : List Alloc} {t : Lanes s}
  {f g : ℕ → ℕ} {v : ℕ → ℤ} {M N : Mem}


def address (s : Shape) (dst j c : ℕ) := dst+16*(s.stride*s.n+(s.tiles*j+c))

theorem outAddr {c : ℕ} (lt : address s dst j c + 8 < 2^64) :
    let idx := if j = 0 then (s.stride*s.n%2^64+c)%2^64
      else (((s.tiles*j%2^64+c)%2^64)+s.stride*s.n%2^64)%2^64
    ((idx <<< 4)%2^64+dst)%2^64 = address s dst j c := by
  dsimp only
  unfold address at *
  rw [Nat.shiftLeft_eq]
  split
  · subst j
    omega
  · omega

theorem permission {c : Fin (count s)} (l : Loc) (h : Word.Param l) : reads s c l :=
  .inr (.inl h)

theorem putTotal {v z : Thread} {rs before : Bindings} {pc p r q : ℕ} {x : ℤ}
    (placed : Placed heap) (buf : Layout s src dst heap)
    (adm : (call s src dst heap).Admits norm_v_kernel)
    (hj : j < passes s) (lead : t.2.val = 0)
    (out : signedPair N 3 (location s (s.tiles*j+t.1.val)) x)
    (go : Through (prog s src dst heap) t (reads s t.1) blank M v M (point pc before))
    (h0 : norm_v_kernel.body[pc]? =
      some (none,.st .weak .generic 8 (.disp p 64 0) [.reg r]))
    (h1 : norm_v_kernel.body[pc+1]? =
      some (none,.st .weak .generic 8 (.disp p 64 8) [.reg q]))
    (ha : (point pc before).val ((prog s src dst heap).env t) (.disp p 64 0) =
      some (IntOp.disp (address s dst j t.1)))
    (hb : (point (pc+1) before).val ((prog s src dst heap).env t) (.disp p 64 8) =
      some (ofInt 64 ((address s dst j t.1:ℤ)+8)))
    (hl : (point pc before).regs r = some (lo x)) (hh : (point pc before).regs q = some (hi x))
    (full : holds (point pc before).adv before)
    (reg : holds (point (pc+1) before).adv rs) (live : Live z v) :
    let P := prog s src dst heap
    ∃ u, Lane P t (reads s t.1) M N z u (writes s j t) ∧ Live u (point (pc+2) rs) := by
  obtain ⟨a,b⟩ := Buffer.access placed buf.part adm ordinary rfl t.1 t.2
    (row_lt hj t.1) (b:=address s dst j t.1) rfl
  rw [writes,leader,ite_eq_left lead]
  refine go.send (Sends.adjacent (k:=3) (w:=8) (b:=location s (s.tiles*j+t.1.val))
    (y:=point (pc+1) before) ?_ ?_) live
  · exact Sends.single (ptr:=.disp p 64 0) (val:=.reg r) h0 ha hl (out.1.store a) rfl full
  · exact Sends.single (ptr:=.disp p 64 8) (val:=.reg q) h1 hb hh (out.2.store b) rfl reg

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV

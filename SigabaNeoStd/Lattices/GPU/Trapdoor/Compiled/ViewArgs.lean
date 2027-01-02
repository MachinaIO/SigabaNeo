import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.PackedView

/-! # Field loads of the matrix view used by both CUDA operations -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym PtxSym.Block Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

abbrev Param (e : Env Reg Loc) (M : Mem) := Load e Word.Param M (.sp .param)

structure ViewArgs (e : Env Reg Loc) (M : Mem) (o a r c k w p : ℕ) : Prop where
  base : Param e M 8 (o+0) a
  row : Param e M 8 (o+8) r
  col : Param e M 8 (o+16) c
  step : Param e M 8 (o+24) k
  size : Param e M 4 (o+32) w
  modulus : Param e M 8 (o+40) p
  short : Param e M 4 (o+40) (p%2^32)

theorem viewArgs {q base size o a r c k w p tag : ℕ} {M : Mem} {e : Env Reg Loc}
    (win : Word.Window e M base size 8 q)
    (sl : Slice q o 48 (pack 64 [a,r,c,k,w+2^32*tag,p]))
    (aligned : o % 8 = 0) (len : o+48 ≤ size)
    (ha : a < 2^64) (hr : r < 2^64) (hc : c < 2^64) (hk : k < 2^64)
    (hw : w < 2^32) (hp : p < 2^64) :
    ViewArgs e M (base+o) a r c k w p := by
  let v := [a,r,c,k,w+2^32*tag,p]
  have f (j : ℕ) (lt : j < 6) : Slice q (o+8*j) 8 (v.getD j 0 % 2^64) :=
    sl.field (by omega) (Slice.packed 8 v j)
  have get (j : ℕ) (lt : j < 6) (x : ℕ) (eq : v.getD j 0 = x) (hx : x < 2^64) :
      Param e M 8 (base+o+8*j) x := by
    have u := f j lt
    rw [eq,Nat.mod_eq_of_lt hx] at u
    rw [Nat.add_assoc]
    exact u.load win (by decide) (by decide) (by omega) (by omega)
  refine ⟨get 0 (by decide) a rfl ha,get 1 (by decide) r rfl hr,get 2 (by decide) c rfl hc,
    get 3 (by decide) k rfl hk,?_,get 5 (by decide) p rfl hp,?_⟩
  · have u := (f 4 (by decide)).start (by decide : 4 ≤ 8)
    have eq : v.getD 4 0 % 2^64 % 2^(8*4) = w := by
      change (w+2^32*tag)%2^64%2^32 = w
      omega
    rw [eq] at u
    rw [Nat.add_assoc]
    exact u.load win (by decide) (by decide) (by omega) (by omega)
  · have u := (f 5 (by decide)).start (by decide : 4 ≤ 8)
    have eq : v.getD 5 0 % 2^64 % 2^(8*4) = p%2^32 := by
      change p%2^64%2^32 = _
      rw [Nat.mod_eq_of_lt hp]
    rw [eq] at u
    rw [Nat.add_assoc]
    exact u.load win (by decide) (by decide) (by omega) (by omega)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled

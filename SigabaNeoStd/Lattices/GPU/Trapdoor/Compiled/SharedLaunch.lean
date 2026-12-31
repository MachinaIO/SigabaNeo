import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Partials
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Landing
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Vector

/-!
# Native launches with a statically allocated reduction table
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 380000

def argsOnly : WriteSet
  | .byte _ none _ => True
  | _ => False

def array : Var := ⟨symbol,.shared,1024,128,16,[]⟩

theorem device {args : List ℕ} {heap : List Alloc} {x y : ℕ} {d : KDecoded}
    (h : (d.vars 0).vars.filter (·.space == .shared) = [array]) :
    Device (n := x*y*1) ((grid x y args heap).prog d) d.body where
  geom := ⟨fun _ => rfl,fun _ => rfl⟩
  code _ := rfl
  window t := Compiled.window (args := args) (heap := heap) (n := 256) (z := 1) (x := x) (y := y) d t
  table t := Shared.only (name := symbol) (c := t.1.val) (base := 1024) (size := 128)
    (ℓ := grid x y args heap) (d := d) (t := t.2.val)
    h rfl (by decide)

theorem source_pair {draw work : Buffer} (h : draw.slot ≠ work.slot)
    (j : ℕ) (l : Loc) (k : draw.field 8 j l) : source work l := by
  obtain ⟨_,_,rfl⟩ := k
  exact .inl h

theorem saved_vector {draw work : Buffer} {a : ℤ} {args : List ℕ} {d : KDecoded}
    {x y n : ℕ} {heap : List Alloc}
    (fits : draw.Fits heap (16*(85760+31744))) (ha : (grid x y args heap).Admits d)
    (hd : (d.vars 0).vars.filter (·.space == .global) = []) (al : draw.addr%16 = 0)
    (sep : draw.slot ≠ work.slot) (hlt : n < 31744) (t : Threads x y)
    (h : available draw ((grid x y args heap).init d) (85760+n) a) :
    ReadVector (((grid x y args heap).prog d).env t) (source work) ((grid x y args heap).init d)
      (.sp .global) 8 (u draw.addr + wide (u n) 16 + 1372160).toNat
      [u (lo a),u (hi a)] := by
  unfold available at h
  rw [← word_lo,← word_hi] at h
  have hr := Buffer.loadPair (v := u (lo a)) (w := u (hi a)) fits ha hd al
    (i := 85760+n) (by omega) t (source_pair sep) h.1 h.2
  rw [addPtr,show 16*(85760+n) = 16*n+1372160 by omega,
    show u (16*n+1372160) = u (16*n) + u 1372160 from UInt64.ofNat_add _ _,
    ← UInt64.add_assoc,← stride (by omega : n < 2^32) (by decide : 16 < 2^32)] at hr
  exact hr

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum

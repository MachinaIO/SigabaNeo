import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WorkLayout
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

open WorkLayout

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

theorem source_pair {start : ℕ} {draw work : Buffer} (h : draw.slot ≠ work.slot)
    (j : ℕ) (l : Loc) (k : draw.field 8 j l) : source start work l := by
  obtain ⟨_,_,rfl⟩ := k
  exact .inl h

theorem saved_vector {draw work : Buffer} {a : ℤ} {args : List ℕ} {d : KDecoded}
    {start w x y n : ℕ} {heap : List Alloc}
    (hw : w ≤ 60) (fits : draw.Fits heap (16*(imageIndex w+w*1024))) (ha : (grid x y args heap).Admits d)
    (hd : (d.vars 0).vars.filter (·.space == .global) = []) (al : draw.addr%16 = 0)
    (sep : draw.slot ≠ work.slot) (hlt : n < w*1024) (t : Threads x y)
    (h : available draw ((grid x y args heap).init d) (imageIndex w+n) a) :
    ReadVector (((grid x y args heap).prog d).env t) (source start work) ((grid x y args heap).init d)
      (.sp .global) 8 (off (u draw.addr + wide (u n) 16) (16*imageIndex w)).toNat
      [u (lo a),u (hi a)] := by
  unfold available at h
  rw [← word_lo,← word_hi] at h
  have hr := Buffer.loadPair (v := u (lo a)) (w := u (hi a)) fits ha hd al
    (i := imageIndex w+n) (by omega) t (source_pair (start := start) sep) h.1 h.2
  rw [addPtr,show 16*(imageIndex w+n) = 16*n+(16*imageIndex w) by omega,
    show u (16*n+(16*imageIndex w)) = u (16*n) + u (16*imageIndex w) from UInt64.ofNat_add _ _,
    ← UInt64.add_assoc,← stride (by omega : n < 2^32) (by decide : 16 < 2^32)] at hr
  rw [off_eq]
  exact hr

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum

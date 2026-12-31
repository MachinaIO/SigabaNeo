import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.InitLoad
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.InitTop
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Pair

/-!
# Full execution of the initializer on both limbs of the shifted image
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits.Init
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Recovery WorkLayout

variable {base w : ℕ} {draw work : Buffer} {heap : List Alloc} {v : ℕ → ℤ}

def row (i : ℕ) := low32 (low32 (shrw 32 (u i) 10 * 11264) ||| low32 (u i &&& 1023))

def dst (i j : ℕ) := low32 (row i + u (1024*j))

theorem dst_eq {i j : ℕ} (hi : i < 61440) (hj : j < 11) :
    dst i j = u (address i j) := by
  rw [dst,row,align hi]
  exact slot_eq hi hj

/- The three instructions following the vector load calculate either the
row alone or the row and the low half of the loaded word. All schedules
then write exactly the same eleven pairs in increasing plane order. -/
set_option maxHeartbeats 8000000 in
private theorem stores {s i : ℕ} (hs : s ≤ 30) (e : Env Reg Loc) (M : Mem)
    (p₀ : Pair base w e work (initial s v) i 0 (row i) 0 0)
    (low : ∀ j < 10, Pair base w e work (initial s v) i j (dst i j) (piece (v i) s j) (piece (v i) s j))
    (high : Pair base w e work (initial s v) i 10 (dst i 10)
      (encode (lastPiece (v i) s) (negative (v i) s) 2013265921)
      (encode (lastPiece (v i) s) (negative (v i) s) 1811939329)) :
    let c := (program s base w).body
    let xs := (c.drop 13).take (c.length-15)
    check e work.outside M (work.image 4 (values base w (initial s v))) xs
      (fetched work v i) [] (regions base w work i 11) (fun σ => Live σ []) := by
  have write {j : ℕ} {d y z : UInt64} (p : Pair base w e work (initial s v) i j d y z)
      {rest : Prop} (next : rest) := And.intro p.low (And.intro p.high next)
  have all := write p₀ <| write (low 1 (by decide)) <| write (low 2 (by decide)) <|
    write (low 3 (by decide)) <| write (low 4 (by decide)) <| write (low 5 (by decide)) <|
    write (low 6 (by decide)) <| write (low 7 (by decide)) <| write (low 8 (by decide)) <|
    write (low 9 (by decide)) <| write high trivial
  interval_cases s <;> exact all

private theorem lane (h : Input base w draw work heap v) (t : Id w) :
    Done (machine base w draw work heap) t work.outside (writes base work)
      (work.image 4 (values base w (initial (Decision.shift base) v))) := by
  let P := machine base w draw work heap
  let s := Decision.shift base
  let M := work.image 4 (values base w (initial s v))
  let i := index t
  have hi : i < 61440 := index_limit h.width t
  have hs : s ≤ 30 := Decision.shift_le base
  let c := (program s base w).body
  have hc : (P.env t).code = c := rfl
  have hw : (P.env t).window = 0 :=
    window (args := [draw.addr,work.addr]) (heap := heap) (kernel base w) t
  have first (p : ℕ) : (0 : UInt64).toNat = residue (initial s v i 0) p := by
    rw [← piece_eq hs v i p (by decide : 0 < 10),piece,ite_eq_left (by omega)]
  have p₀ := pair (base := base) h.width h.target le_rfl h.admit rfl (initial s v) t
    (by decide : 0 < 11) (show row i = _ from align hi) (first _) (first _)
  have low (j : ℕ) (hj : j < 10) :=
    pair (base := base) h.width h.target le_rfl h.admit rfl (initial s v) t (by omega : j < 11)
      (dst_eq hi (by omega)) (piece_eq hs v i _ hj) (piece_eq hs v i _ hj)
  have high := pair (base := base) h.width h.target le_rfl h.admit rfl (initial s v) t
    (by decide : 10 < 11) (dst_eq hi (by decide))
    (highest hs v i (by decide)) (highest hs v i (by decide))
  obtain ⟨a,run,ha⟩ := boot h t M
  have apart : ∀ l, written (regions base w work i 11) l → ¬work.outside l := by
    rw [written_regions]
    exact free
  have ends (k : ℕ) (hk : k ≤ 30) :
      let body := (program k base w).body
      body[13+(body.length-15)]? = some (none,.exit) := by
    interval_cases k <;> rfl
  have len : ((c.drop 13).take (c.length-15)).length = c.length-15 := by
    rw [List.length_take,List.length_drop,Nat.min_eq_left (by omega)]
  obtain ⟨z,out,hz⟩ := block (P := P) (t := t) (M := P.init) (N := M)
    ha hc hw (c.length-15) [] (regions base w work i 11) [] len apart (stores hs _ _ p₀ low high)
  rw [written_regions] at out
  exact done (run.before out) hz hc (ends s hs) (fun _ => Or.inl)

theorem execute (h : Input base w draw work heap v) :
    Completed (machine base w draw work heap) (writes base work)
      (work.image 4 (values base w (initial (Decision.shift base) v))) := by
  have clean (s : ℕ) (hs : s ≤ 30) : independent (program s base w).body := by
    interval_cases s <;> rfl
  exact complete (C := (kernel base w).body) (fun _ => rfl)
    (clean _ (Decision.shift_le base)) (fun _ => free) unique (lane h)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits.Init

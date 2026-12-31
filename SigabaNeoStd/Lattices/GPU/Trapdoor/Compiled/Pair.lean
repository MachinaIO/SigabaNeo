import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Digits

/-!
# Stores to the two residue arrays
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Recovery WorkLayout

variable {base w : ℕ}

def ptr (work : Buffer) (slot : UInt64) := u work.addr + wide slot (u 4)

def slot (i j : ℕ) := low32 (u (address i 0) + u (1024*j))

variable {work : Buffer} {heap : List Alloc} {args : List ℕ} {d : KDecoded} {n : ℕ}

theorem slot_eq {i j : ℕ} (hi : i < 61440) (hj : j < 11) :
    slot i j = u (address i j) := by
  rw [slot,← UInt64.ofNat_add,show address i 0 + 1024*j = address i j by unfold address; omega,
    low32_ofNat (by unfold address; omega)]

structure Pair (base w : ℕ) (env : Env Reg Loc) (work : Buffer) (a : Data) (i j : ℕ) (r v z : UInt64) : Prop where
  low : Store env (work.image 4 (values base w a)) (.sp .global) 4
    (ptr work r).toNat v.toNat (work.field 4 (address i j))
  high : Store env (work.image 4 (values base w a)) (.sp .global) 4
    (off (ptr work r) (4*pitch base w)).toNat z.toNat (work.field 4 (address i j+pitch base w))

theorem pair (hwid : w ≤ 60) (h : work.Fits heap n) (hn : 4*(2*pitch base w) ≤ n)
    (ha : (grid (4*w) 1 args heap).Admits d)
    (hd : (d.vars 0).vars.filter (·.space == .global) = [])
    (a : Data) (t : Id w) {j : ℕ} (hj : j < 11) {r v z : UInt64}
    (hr : r = u (address (index t) j))
    (hv : v.toNat = residue (a (index t) j) 2013265921)
    (hw : z.toNat = residue (a (index t) j) 1811939329) :
    Pair base w (((grid (4*w) 1 args heap).prog d).env t) work a (index t) j r v z := by
  have hi := WorkLayout.index_lt t
  have size := pitch_le base hwid
  have hm := address_pitch base hi hj
  have l := Buffer.store (i := address (index t) j) h ha hd (.inl rfl) (by omega) t (values base w a)
  have upper : 4*(address (index t) j+pitch base w)+4 ≤ n :=
    le_trans ((show ∀ k < pitch base w, 4*(k+pitch base w)+4 ≤ 4*(2*pitch base w) by omega) _ hm) hn
  have u' := Buffer.store (i := address (index t) j+pitch base w) h ha hd (.inl rfl) upper t (values base w a)
  rw [values_low base _ hi hj,← hv] at l
  rw [values_high base _ hi hj,← hw,Nat.mul_add,addPtr,
    show u (4*address (index t) j+4*pitch base w) = u (4*address (index t) j) + u (4*pitch base w) from
      UInt64.ofNat_add _ _,← UInt64.add_assoc] at u'
  rw [hr]
  constructor <;> rw [ptr,stride (by omega) (by decide)]
  · exact l
  · rw [off_eq]
    exact u'

def fields (base w : ℕ) (work : Buffer) (i j : ℕ) :=
  [work.field 4 (address i j), work.field 4 (address i j+pitch base w)]

def regions (base w : ℕ) (work : Buffer) (i : ℕ) : ℕ → List WriteSet
  | 0 => []
  | j+1 => regions base w work i j ++ fields base w work i j

theorem written_fields (base w : ℕ) (work : Buffer) (i j : ℕ) :
    written (fields base w work i j) = cells base w work i j := by
  funext l
  simp [fields,written,cells,blank]

theorem written_regions (base w : ℕ) (work : Buffer) (i n : ℕ) :
    written (regions base w work i n) = span base w work i n := by
  have cat (xs ys : List WriteSet) (l : Loc) :
      written (xs++ys) l ↔ written xs l ∨ written ys l := by
    induction xs with
    | nil => simp [written,blank]
    | cons x xs ih => simp only [List.cons_append,written,ih,or_assoc]
  induction n with
  | zero => rw [span_zero];rfl
  | succ n ih =>
    rw [span_succ,regions]
    funext l
    simp only [cat,ih,written_fields]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits

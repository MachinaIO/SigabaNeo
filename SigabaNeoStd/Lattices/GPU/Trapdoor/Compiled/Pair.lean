import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Digits

/-!
# Stores to the two residue arrays
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Recovery

def ptr (work : Buffer) (slot : UInt64) := u work.addr + wide slot (u 4)

def slot (i j : ℕ) := low32 (u (address i 0) + u (1024*j))

variable {work : Buffer} {heap : List Alloc} {args : List ℕ} {d : KDecoded} {n : ℕ}

theorem slot_eq {i j : ℕ} (hi : i < 31744) (hj : j < 11) :
    slot i j = u (address i j) := by
  rw [slot,← UInt64.ofNat_add,show address i 0 + 1024*j = address i j by unfold address; omega,
    low32_ofNat ((address_lt hi hj).trans (by decide))]

structure Pair (env : Env Reg Loc) (work : Buffer) (a : Data) (i j : ℕ) (r v w : UInt64) : Prop where
  low : Store env (work.image 4 (values a)) (.sp .global) 4
    (ptr work r).toNat v.toNat (work.field 4 (address i j))
  high : Store env (work.image 4 (values a)) (.sp .global) 4
    (ptr work r + 1396736).toNat w.toNat (work.field 4 (address i j+349184))

theorem pair (h : work.Fits heap n) (hn : 4*698368 ≤ n)
    (ha : (grid 124 1 args heap).Admits d)
    (hd : (d.vars 0).vars.filter (·.space == .global) = [])
    (a : Data) (t : Id) {j : ℕ} (hj : j < 11) {r v w : UInt64}
    (hr : r = u (address (index t) j))
    (hv : v.toNat = residue (a (index t) j) 2013265921)
    (hw : w.toNat = residue (a (index t) j) 1811939329) :
    Pair (((grid 124 1 args heap).prog d).env t) work a (index t) j r v w := by
  have hi : index t < 31744 := index_bound (by decide) t
  have hm := address_lt hi hj
  have l := Buffer.store (i := address (index t) j) h ha hd (.inl rfl) (by omega) t (values a)
  have upper : 4*(address (index t) j+349184)+4 ≤ n :=
    le_trans ((show ∀ k < 349184, 4*(k+349184)+4 ≤ 4*698368 by omega) _ hm) hn
  have u' := Buffer.store (i := address (index t) j+349184) h ha hd (.inl rfl) upper t (values a)
  rw [values_low _ hi hj,← hv] at l
  rw [values_high _ hi hj,← hw,Nat.mul_add,addPtr,
    show u (4*address (index t) j+4*349184) = u (4*address (index t) j) + u (4*349184) from
      UInt64.ofNat_add _ _,← UInt64.add_assoc] at u'
  rw [hr]
  constructor <;> rw [ptr,stride (by omega) (by decide)]
  · exact l
  · exact u'

def fields (work : Buffer) (i j : ℕ) :=
  [work.field 4 (address i j), work.field 4 (address i j+349184)]

def regions (work : Buffer) (i : ℕ) : ℕ → List WriteSet
  | 0 => []
  | j+1 => regions work i j ++ fields work i j

theorem written_fields (work : Buffer) (i j : ℕ) :
    written (fields work i j) = cells work i j := by
  funext l
  simp [fields,written,cells,blank]

theorem written_regions (work : Buffer) (i n : ℕ) :
    written (regions work i n) = span work i n := by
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

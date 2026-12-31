import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Tree
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Masks
import SigabaNeoStd.GPU.PTX.Block.SharedPair

/-!
# The eight shared 128-bit partial sums

The warp leader writes both halves of its value into one aligned slot.
After the CTA barrier, lanes 0 through 7 of the first warp read those slots.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 500000

def symbol := "_ZZN6sigaba4mp129sum_blockEnbE6totals"
abbrev Table (e : Env Reg Loc) (c : ℕ) := Shared e symbol c 1024 128
abbrev slot := Shared.adjacent symbol

def area (c : ℕ) (l : Loc) := ∃ w : Fin 8, slot c w l
def cells (x : ℕ → ℤ) (j : ℕ) : UInt64 :=
  let a := Reduction.totals x (j/2)
  u (if j%2 = 0 then lo a else hi a)

def install (x : ℕ → ℕ → ℤ) (m : Mem) : Mem
  | l@(.byte name (some (c,none)) i) =>
    if name = symbol ∧ i < 128 then .num (bits (cells (x c) (i/8)).toNat (8*(i%8)) 8)
    else m l
  | l => m l

def Snapshot (c : ℕ) (x : ℕ → ℤ) (m : Mem) := Shared.holds symbol c 16 (cells x) m

variable {c d i j : ℕ} {l : Loc} {e : Env Reg Loc} {m : Mem} {x : ℕ → ℤ}

theorem installed (v : ℕ → ℕ → ℤ) (m : Mem) (c : ℕ) :
    Snapshot c (v c) (install v m) := by
  intro i hi j hj
  simp [install,sharedLoc,show 8*i+j < 128 by omega,show (8*i+j)/8 = i by omega,
    show (8*i+j)%8 = j by omega]

theorem owns (h : slot c i l) :
    ∃ k, k/16 = i ∧ l = sharedLoc symbol c k := by
  rcases h with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩ <;> exact ⟨_,by omega,rfl⟩

theorem distinct (h : slot c i l) (k : slot d j l) : c = d ∧ i = j := by
  obtain ⟨p,hp,rfl⟩ := owns h
  obtain ⟨q,hq,e⟩ := owns k
  obtain ⟨_,h₁,rfl⟩ := Loc.byte.inj e
  exact ⟨congrArg Prod.fst (Option.some.inj h₁),hp.symm.trans hq⟩

theorem no_heap (h : area c l) {s b : ℕ} : l ≠ .heap s b := by
  obtain ⟨w,t⟩ := h
  obtain ⟨_,_,rfl⟩ := owns t
  intro a
  cases a

theorem low_cell (i : ℕ) : cells x (2*i) = u (lo (Reduction.totals x i)) := by
  simp [cells,show 2*i/2 = i by omega]

theorem high_cell (i : ℕ) : cells x (2*i+1) = u (hi (Reduction.totals x i)) := by
  simp [cells,show (2*i+1)/2 = i by omega,show (2*i+1)%2 = 1 by omega]

theorem Snapshot.read (h : Snapshot c x m) (table : Table e c) (hi' : i < 8) :
    ReadVector e (area c) m (.sp .shared) 8 (1024+8*(2*i))
      [u (lo (Reduction.totals x i)),u (hi (Reduction.totals x i))] := by
  rw [← low_cell,← high_cell]
  exact Shared.holds.read2 h table (by omega) (by omega) fun _ h => ⟨⟨i,hi'⟩,h⟩

theorem Snapshot.write (h : Snapshot c x m) (table : Table e c) (hi' : i < 8) :
    WriteVector e m (.sp .shared) 8 (1024+8*(2*i))
      [u (lo (Reduction.totals x i)),u (hi (Reduction.totals x i))] (slot c i) := by
  rw [← low_cell,← high_cell]
  exact Shared.holds.write2 h table (by omega) (by omega)

def valueTest (i : ℕ) : UInt64 :=
  if (low32 (u i &&& 31)).toNat % 2^32 = (0:UInt64).toNat % 2^32 then 0 else 1

theorem valueTest_eq (i : ℕ) (h : i < 256) :
    valueTest i = if i%32 = 0 then 0 else 1 := by
  unfold valueTest low32
  rw [UInt64.toNat_and,toNat_ofNat_lt (by omega : i < 2^64)]
  rw [show (31:UInt64).toNat = 2^5-1 by rfl,show (0:UInt64).toNat = 0 by rfl]
  rw [Nat.and_two_pow_sub_one_eq_mod]
  simp only [UInt64.toNat_ofNat']
  split_ifs <;> first | rfl | omega

def putAt (i : ℕ) :=
  low32 (low32 (1024 + low32 (shrw 32 (u i) 1 &&& 2147483632)))
def readAt (i : ℕ) := low32 (low32 (1024 + shl32 (u i) 4))

theorem readAt_eq (h : i < 8) : (readAt i).toNat = 1024+8*(2*i) := by
  unfold readAt shl32
  rw [toNat_ofNat_lt (by omega : i < 2^64)]
  change (low32 (low32 (u 1024 + u ((i <<< 4) % 2^32)))).toNat = _
  rw [Nat.shiftLeft_eq,← UInt64.ofNat_add,low32_ofNat (by omega),
    low32_ofNat (by omega),toNat_ofNat_lt (by omega)]
  omega

theorem putAt_eq (h : i < 8) : (putAt (32*i)).toNat = 1024+8*(2*i) := by
  have eq : shrw 32 (u (32*i)) 1 = shl32 (u i) (u 4) := by
    unfold shrw shl32
    rw [toNat_ofNat_lt (by omega : 32*i < 2^64),toNat_ofNat_lt (by omega : i < 2^64)]
    change u ((32*i%2^32) >>> 1) = u ((i <<< 4)%2^32)
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
    exact congrArg u (by omega)
  unfold putAt
  rw [eq]
  have z := Digits.shiftMask (m := 27) (n := 4) (by decide) (by decide) (u i)
  change low32 (shl32 (u i) (u 4) &&& 2147483632) = _ at z
  rw [z,toNat_ofNat_lt (by omega)]
  change (low32 (low32 (u 1024 + u (i%2^27*2^4)))).toNat = _
  rw [← UInt64.ofNat_add,low32_ofNat (by omega),low32_ofNat (by omega),
    toNat_ofNat_lt (by omega)]
  omega

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum

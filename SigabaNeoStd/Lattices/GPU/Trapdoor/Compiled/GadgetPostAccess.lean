import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetPostLayout
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetDigitStore

/-!
# Scalar accesses of the output loop of `gadget_kernel`

The output loop addresses three rows of a group with negative displacements
from the pointers of the fourth. This file holds the register lookups, the
backward addresses, and one load and one store of a word of any buffer on
arbitrary memories.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Post
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open Entry (Params Id machine launch)
variable {p : Params} {t : Id p} {s : Thread} {ρ : SymRegs} {R W : WriteSet} {M N : Mem}
  {q : Buffer} {n w i pc r c dst b m k v : ℕ} {x y : UInt64} {a : Src ℕ} {sp : Win}

/-! ## Register lists -/

theorem look_head : look ((r,x)::ρ) r = some x := by
  have e : Nat.beq r r = true := Nat.beq_refl r
  rw [look,e]
  rfl

theorem look_tail (h : c ≠ r) : look ((c,x)::ρ) r = look ρ r := by
  have e : Nat.beq c r = false := by
    cases hb : Nat.beq c r
    · rfl
    · exact (h (Nat.eq_of_beq_eq_true hb)).elim
  rw [look,e]
  rfl

/-! ## Backward addresses -/

/-- A 64-bit displacement of `-m` subtracts `m` from the pointer. At `m = 0` the decoded
displacement is the plain pointer. -/
theorem src_back (h : look ρ r = some x) (hm : m < 2^64) :
    src ρ (.disp r 64 (-(m : ℤ))) = some (x - u m) := by
  cases m with
  | zero =>
    change (look ρ r).map (fun x => off x 0) = _
    rw [h,Option.map_some,off_eq]
    exact congrArg some ((UInt64.add_zero x).trans (UInt64.sub_zero x).symm)
  | succ k =>
    change (if k+1 < 2^64 then (look ρ r).map (fun x => x - UInt64.ofNat (k+1)) else none) = _
    rw [ite_eq_left hm,h]
    rfl

/-- Stepping back from word offset `m+k` by `k`. -/
theorem rewind (base m k : ℕ) : addPtr base (m+k) - u k = addPtr base m := by
  unfold addPtr
  change u base + UInt64.ofNat (m+k) - UInt64.ofNat k = u base + UInt64.ofNat m
  rw [UInt64.ofNat_add,← UInt64.add_assoc,UInt64.add_sub_cancel]

/-- The sum of two words as the word of their sum modulo `2^64`. -/
theorem sum_word (hm : m < 2^64) (hk : k < 2^64) : u m + u k = u ((m+k) % 2^64) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add,toNat_ofNat_lt hm,toNat_ofNat_lt hk,
    toNat_ofNat_lt (Nat.mod_lt _ (by decide))]

/-! ## Memory certificates on arbitrary memories -/

/-- The physical load of word `i` of a buffer from a memory that holds `v` there. -/
theorem read (fit : q.Fits p.heap n) (admit : (launch p).Admits gadget_kernel)
    (hw : w = 4 ∨ w = 8) (hi : w*i+w ≤ n) (t : Id p) (hr : ∀ l, q.field w i l → R l)
    (mem : q.initialized M w i v) :
    Load ((machine p).env t) R M (.sp .global) w (addPtr q.addr (w*i)).toNat v :=
  Load.of_map (Buffer.address fit admit Entry.globals hw hi t) (fun j hj => hr _ ⟨j,hj,rfl⟩)
    mem.1 mem.2

/-- The physical store of `v` to word `i` of a buffer, into a memory that holds `v` there. -/
theorem write (fit : q.Fits p.heap n) (admit : (launch p).Admits gadget_kernel)
    (hw : w = 4 ∨ w = 8) (hi : w*i+w ≤ n) (t : Id p) (mem : q.initialized N w i v) :
    Store ((machine p).env t) N (.sp .global) w (addPtr q.addr (w*i)).toNat v (q.field w i) := by
  refine Store.of_map (Buffer.address fit admit Entry.globals hw hi t) ?_ (fun _ => Iff.rfl) ?_
  · intro a b e
    exact Nat.add_left_cancel (Loc.heap.inj e).2
  · intro j hj
    rw [Nat.mod_eq_of_lt mem.1]
    exact mem.2 j hj

/-! ## Single instructions on an arbitrary register list -/

/-- One scalar load of a word `v`. -/
theorem load (hc : gadget_kernel.body[pc]? = some (none,.ld .weak sp w [dst] a))
    (hx : src ρ a = some x) (hv : v < 2^64)
    (ld : Load ((machine p).env t) R M sp w x.toNat v) (hs : Abs s pc ρ) :
    ∃ z, Lane (machine p) t R M N s z blank ∧ Abs z (pc+1) ((dst,u v)::ρ) := by
  have line : ((machine p).env t).code[s.pc]? = some (none,.ld .weak sp w [dst] a) := by
    rw [Entry.code t,hs.2.1]
    exact hc
  have next := hs.set dst (u v)
  rw [toNat_ofNat_lt hv] at next
  exact ⟨_,Lane.load hs.1 line (src_ok hs (Entry.window t) hx) ld,next⟩

/-- One scalar store of the word `v` held by register `b`. -/
theorem store (hc : gadget_kernel.body[pc]? = some (none,.st .weak sp w a [.reg b]))
    (hx : src ρ a = some x) (value : look ρ b = some (u v)) (hv : v < 2^64)
    (st : Store ((machine p).env t) N sp w x.toNat v W) (hs : Abs s pc ρ) :
    ∃ z, Lane (machine p) t R M N s z W ∧ Abs z (pc+1) ρ := by
  have line : ((machine p).env t).code[s.pc]? = some (none,.st .weak sp w a [.reg b]) := by
    rw [Entry.code t,hs.2.1]
    exact hc
  have hb : src ρ (.reg b) = some (u v) := value
  have val := src_ok (P := machine p) (t := t) hs (Entry.window t) hb
  rw [toNat_ofNat_lt hv] at val
  exact ⟨_,Lane.store hs.1 line (src_ok hs (Entry.window t) hx) val st,
    hs.1,congrArg (·+1) hs.2.1,hs.2.2⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Post

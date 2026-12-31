import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillBoot

/-!
# Loading one 124-tile plane at the head of the reduction loop
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

open PtxSym.Block.Warp

open DecisionFirst (Request stable stable_field stable_ext args_stable)
variable {key draw work : Buffer} {k : ℕ} {heap : List Alloc} {a : Request}
    {f : Data} {t : Id} {s : Thread} {M N : Mem} {R : WriteSet} {j x : ℕ}

theorem Input.loads (h : Input key draw work k heap f a) (hj : j < 11)
    (same : ∀ l, stable l → (machine key draw work k heap).init l = M l)
    (t : Id) {i : ℕ} (hi : i < 124) :
    let P := machine key draw work k heap
    Load (P.env t) stable M (.sp .global) 8
      (u work.addr + wide (u j) 1984 + shl64 (u i) 4 + 5586952).toNat (u (Sum.hi (f.parts j i))).toNat ∧
    Load (P.env t) stable M (.sp .global) 8
      (u work.addr + wide (u j) 1984 + shl64 (u i) 4 + 5586944).toNat (u (Sum.lo (f.parts j i))).toNat := by
  intro P
  obtain ⟨l,r⟩ := h.partials j hj i hi
  have low := Buffer.load h.target h.admit rfl (.inr rfl) (by omega) t stable_field l
  have high := Buffer.load h.target h.admit rfl (.inr rfl) (by omega) t stable_field r
  have w := stride (by omega : j < 2^32) (by decide : 1984 < 2^32)
  have d : shl64 (u i) 4 = u (16*i) := by
    change u (((u i).toNat <<< 4) % 2^64) = _
    rw [toNat_ofNat_lt (by omega),Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega),Nat.mul_comm]
  have join (x y : ℕ) : u (x+y) = u x + u y := UInt64.ofNat_add _ _
  rw [addPtr,show 8*(2*(349184+(124*j+i))) = 1984*j+16*i+5586944 by omega,
    join,join,← UInt64.add_assoc,← UInt64.add_assoc,← w,← d,
    ← word_lo] at low
  rw [addPtr,show 8*(2*(349184+(124*j+i))+1) = 1984*j+16*i+5586952 by omega,
    join,join,← UInt64.add_assoc,← UInt64.add_assoc,← w,← d,
    ← word_hi] at high
  exact ⟨high.transport (fun _ => id) same,low.transport (fun _ => id) same⟩

theorem Input.load (h : Input key draw work k heap f a) (hj : j < 11)
    (same : ∀ l, stable l → (machine key draw work k heap).init l = M l)
    (t : Id) (hs : Abs s 43 (list (frame (u work.addr) j x) t.2.val)) :
    let P := machine key draw work k heap
    ∃ b, Lane P t stable M M s b blank ∧
      Abs b 52 (liveAt Refill.partials (f.parts j t.2.val) (frame (u work.addr) j x) t.2.val) := by
  intro P
  have dev := layout key draw work k heap
  have ht : t.2.val < 256 := t.2.isLt
  by_cases hi : t.2.val < 124
  · have flag : (if 123 < (u t.2.val).toNat % 2^32 then (1:UInt64) else 0) = 0 := by
      rw [toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega),ite_eq_right (by omega)]
    obtain ⟨high,low⟩ := h.loads hj same t hi
    exact straight (P := P) (t := t) (R := stable) (M := M) (N := M)
      hs (dev.code t) (dev.window t) 9
      [u (Sum.hi (f.parts j t.2.val)),u (Sum.lo (f.parts j t.2.val))] _ rfl
      ⟨congrArg some flag,high,low,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  · have flag : (if 123 < (u t.2.val).toNat % 2^32 then (1:UInt64) else 0) = 1 := by
      rw [toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega),ite_eq_left (by omega)]
    rw [h.pad j _ (by omega)]
    obtain ⟨b,p,hb⟩ := straight (R := stable) (M := M) (N := M)
      hs (dev.code t) (dev.window t) 3 []
      ((32,1)::liveAt Refill.partials 0 (frame (u work.addr) j x) t.2.val) rfl
      ⟨congrArg some flag,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    obtain ⟨z,q,hz⟩ := taken (R := stable) (M := M) (N := M) (p := 32) (dest := 52)
      (v := 1) hb (dev.code t) rfl rfl (by decide)
    exact ⟨z,p.before q,hz.tail rfl⟩

theorem Input.firstPlane (h : Input key draw work k heap f a) :
    let P := machine key draw work k heap
    Source P zero stable (initial P).thread P.init (u work.addr) 0 f.sum (f.parts 0) := by
  intro P w
  refine ⟨_,(Segment.refl P (warpOf zero w) (initial P)).inputs (fun _ e => e.elim),?_⟩
  intro t _
  obtain ⟨s,p,hs⟩ := h.boot (N := P.init) t
  obtain ⟨b,q,hb⟩ := h.load (j := 0) (M := P.init) (by decide) (fun _ _ => rfl) t hs
  exact ⟨b,p.before q,hb⟩


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill

import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillBoot

/-!
# Loading one plane of `4*w` tiles at the head of the reduction loop
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

open PtxSym.Block.Warp

open WorkLayout

open DecisionFirst (Request stable stable_field stable_ext args_stable)
variable {σ : Shape} {base w : ℕ} {key draw work : Buffer} {k : ℕ} {heap : List Alloc} {a : Request}
    {f : Data} {t : Id} {s : Thread} {M N : Mem} {R : WriteSet} {j x : ℕ}

theorem Shape.Input.loads (h : σ.Input base w key draw work k heap f a) (hj : j < 11)
    (same : ∀ l, stable l → (σ.machine base w key draw work k heap).init l = M l)
    (t : Id) {i : ℕ} (hi : i < 4*w) :
    let P := σ.machine base w key draw work k heap
    Load (P.env t) stable M (.sp .global) 8
      (off (u work.addr + wide (u j) (u (64*w)) + shl64 (u i) 4) (16*pitch base w+8)).toNat
      (u (Sum.hi (f.parts j i))).toNat ∧
    Load (P.env t) stable M (.sp .global) 8
      (off (u work.addr + wide (u j) (u (64*w)) + shl64 (u i) 4) (16*pitch base w)).toNat
      (u (Sum.lo (f.parts j i))).toNat := by
  intro P
  obtain ⟨hp,hs,hw,hw'⟩ := h.sizes
  obtain ⟨l,r⟩ := h.partials j hj i hi
  have fit : 4*w*j+i < 44*w := by nlinarith
  have low := Buffer.load h.target h.admit (σ.heapOnly base w) (.inr rfl)
    (by unfold sumIndex coinIndex; omega) t stable_field l
  have high := Buffer.load h.target h.admit (σ.heapOnly base w) (.inr rfl)
    (by unfold sumIndex coinIndex; omega) t stable_field r
  have wd := stride (by omega : j < 2^32) (by omega : 64*w < 2^32)
  have d : shl64 (u i) 4 = u (16*i) := by
    change u (((u i).toNat <<< 4) % 2^64) = _
    rw [toNat_ofNat_lt (by omega),Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega),Nat.mul_comm]
  have join (x y : ℕ) : u (x+y) = u x + u y := UInt64.ofNat_add _ _
  rw [addPtr,show 8*(2*(pitch base w+(4*w*j+i))) = 64*w*j+16*i+16*pitch base w by ring,
    join,join,← UInt64.add_assoc,← UInt64.add_assoc,← wd,← d,← off_eq,
    ← word_lo] at low
  rw [addPtr,show 8*(2*(pitch base w+(4*w*j+i))+1) = 64*w*j+16*i+(16*pitch base w+8) by ring,
    join,join,← UInt64.add_assoc,← UInt64.add_assoc,← wd,← d,← off_eq,
    ← word_hi] at high
  exact ⟨high.transport (fun _ => id) same,low.transport (fun _ => id) same⟩

theorem Shape.Input.load (h : σ.Input base w key draw work k heap f a) (hj : j < 11)
    (same : ∀ l, stable l → (σ.machine base w key draw work k heap).init l = M l)
    (t : Id) (hs : Abs s 43 (list (frame (u work.addr) j x) t.2.val)) :
    let P := σ.machine base w key draw work k heap
    ∃ b, Lane P t stable M M s b blank ∧
      Abs b (σ.pc 52)
        (liveAt (Refill.partials (.refill σ)) (f.parts j t.2.val) (frame (u work.addr) j x) t.2.val) := by
  intro P
  obtain ⟨hp,hs',hw,hw'⟩ := h.sizes
  have ht : t.2.val < 256 := t.2.isLt
  have lane : (u t.2.val).toNat % 2^32 = t.2.val := by
    rw [toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  have top : (u (4*w-1)).toNat % 2^32 = 4*w-1 := by
    rw [toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  have count : (u (4*w)).toNat % 2^32 = 4*w := by
    rw [toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  by_cases hi : t.2.val < 4*w
  · obtain ⟨high,low⟩ := h.loads hj same t hi
    cases σ
    · have flag : (if (u (4*w-1)).toNat % 2^32 < (u t.2.val).toNat % 2^32 then (1:UInt64) else 0)
          = 0 := by
        rw [lane,top,ite_eq_right (by omega)]
      have dev := Shape.binary.layout base w key draw work k heap
      exact straight (P := P) (t := t) (R := stable) (M := M) (N := M)
        hs (dev.code t) (dev.window t) 9
        [u (Sum.hi (f.parts j t.2.val)),u (Sum.lo (f.parts j t.2.val))] _ rfl
        (Immediate.step (k := 4*w-1) (by omega) rfl rfl
          ⟨congrArg some flag,Immediate.step (k := 64*w) (by omega) rfl rfl
            ⟨high,low,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩)
    · have flag : (if (u (4*w)).toNat % 2^32 ≤ (u t.2.val).toNat % 2^32 then (1:UInt64) else 0)
          = 0 := by
        rw [lane,count,ite_eq_right (by omega)]
      have dev := Shape.split.layout base w key draw work k heap
      exact straight (P := P) (t := t) (R := stable) (M := M) (N := M)
        hs (dev.code t) (dev.window t) 10
        [u (Sum.hi (f.parts j t.2.val)),u (Sum.lo (f.parts j t.2.val))] _ rfl
        (Immediate.alu (by rw [Immediate.imm (by omega)]; rfl)
          ⟨congrArg some flag,Immediate.step (k := 64*w) (by omega) rfl rfl
            ⟨high,low,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩)
  · rw [h.pad j _ (by omega)]
    cases σ
    · have flag : (if (u (4*w-1)).toNat % 2^32 < (u t.2.val).toNat % 2^32 then (1:UInt64) else 0)
          = 1 := by
        rw [lane,top,ite_eq_left (by omega)]
      have dev := Shape.binary.layout base w key draw work k heap
      obtain ⟨b,p,hb⟩ := straight (R := stable) (M := M) (N := M)
        hs (dev.code t) (dev.window t) 3 []
        ((32,1)::liveAt (Refill.partials (.refill .binary)) 0 (frame (u work.addr) j x) t.2.val) rfl
        (Immediate.step (k := 4*w-1) (by omega) rfl rfl
          ⟨congrArg some flag,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
      obtain ⟨z,q,hz⟩ := taken (R := stable) (M := M) (N := M) (p := 32) (dest := 52)
        (v := 1) hb (dev.code t) rfl rfl (by decide)
      exact ⟨z,p.before q,hz.tail rfl⟩
    · have flag : (if (u (4*w)).toNat % 2^32 ≤ (u t.2.val).toNat % 2^32 then (1:UInt64) else 0)
          = 1 := by
        rw [lane,count,ite_eq_left (by omega)]
      have dev := Shape.split.layout base w key draw work k heap
      obtain ⟨b,p,hb⟩ := straight (R := stable) (M := M) (N := M)
        hs (dev.code t) (dev.window t) 4 []
        ((33,1)::liveAt (Refill.partials (.refill .split)) 0 (frame (u work.addr) j x) t.2.val) rfl
        (Immediate.alu (by rw [Immediate.imm (by omega)]; rfl)
          ⟨congrArg some flag,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
      obtain ⟨z,q,hz⟩ := taken (R := stable) (M := M) (N := M) (p := 33) (dest := 53)
        (v := 1) hb (dev.code t) rfl rfl (by decide)
      exact ⟨z,p.before q,hz.tail rfl⟩

theorem Shape.Input.firstPlane (h : σ.Input base w key draw work k heap f a) :
    let P := σ.machine base w key draw work k heap
    Source (.refill σ) P zero stable (initial P).thread P.init (u work.addr) 0 f.sum (f.parts 0) := by
  intro P w
  refine ⟨_,(Segment.refl P (warpOf zero w) (initial P)).inputs (fun _ e => e.elim),?_⟩
  intro t _
  obtain ⟨s,p,hs⟩ := h.boot (N := P.init) t
  obtain ⟨b,q,hb⟩ := h.load (j := 0) (M := P.init) (by decide) (fun _ _ => rfl) t hs
  exact ⟨b,p.before q,hb⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill

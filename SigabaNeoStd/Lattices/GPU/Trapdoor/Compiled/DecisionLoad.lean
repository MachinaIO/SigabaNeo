import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionInput
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillBarrier

/-!
# A valid key starts the plane loop and each lane loads a signed tile sum
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 5200000

open PtxSym.Block.Warp
open WorkLayout
open Refill (list initialFrame liveAt Source)

variable {base w j x : ℕ} {key draw work coins : Buffer} {heap : List Alloc} {f : Data}
  {s : Thread} {M : Mem}

/-- Address used for the high word of lane zero. The low word is eight bytes earlier. -/
def plane (base w : ℕ) (work : Buffer) (j : ℕ) :=
  u work.addr + u (16*pitch base w+8+64*w*j)

abbrev regs (base w : ℕ) (work : Buffer) (j x : ℕ) :=
  initialFrame (count base) (plane base w work j) j x

abbrev pass (base : ℕ) := Refill.Pass.initial (count base)

theorem count_range (base : ℕ) : 0 < count base ∧ count base ≤ 3 := by
  have := count_cases base
  omega

theorem Input.prepare (h : Input base w key draw work coins heap f) (ok : f.status = 0) (t : Id) :
    let P := machine base w key draw work coins heap
    ∃ z, Lane P t stable P.init P.init (P.env t).start z blank ∧
      Abs z 46 (list (regs base w work 0 0) t.2.val) := by
  intro P
  have dev := layout base w key draw work coins heap
  have ht : t.2.val < 256 := t.2.isLt
  have hp := pitch_le base h.width
  obtain ⟨s,r,hs⟩ := boot h t P.init
  have init : Lane P t stable P.init P.init (P.env t).start s blank :=
    Block.Spec.inputs r (fun l e => e.elim (args_stable l) (stable_field l))
  rw [checked,ok] at hs
  obtain ⟨a,p,ha⟩ := taken (R := stable) (M := P.init) (N := P.init)
    (p := 10) (dest := 18) (v := 1) hs (dev.code t) rfl rfl (by decide)
  have flag : eval (.setp .eq 32 true) [u (count base),u 0] = some 0 := by
    rcases count_cases base with e|e <;> rw [e] <;> rfl
  have n := count_range base
  have eq : u work.addr + shl64 (wide (u t.2.val) (u 4)) 2 + u (16*pitch base w+8) =
      plane base w work 0 + u (16*t.2.val) := by
    rw [stride (by omega : t.2.val < 2^32) (by decide : 4 < 2^32)]
    have shift : shl64 (u (4*t.2.val)) 2 = u (16*t.2.val) := by
      change u (((u (4*t.2.val)).toNat <<< 2) % 2^64) = _
      rw [toNat_ofNat_lt (by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
      congr 1
      omega
    rw [shift,plane,Nat.mul_zero,Nat.add_zero,UInt64.add_assoc,UInt64.add_comm (u (16*t.2.val)),← UInt64.add_assoc]
  have cleared (k : ℕ) : some (0:UInt64) =
      some (if t.2.val = 0 then u (Fixed.word 0 k) else 0) := by
    simp [Fixed.word]
  obtain ⟨z,q,hz⟩ := straight (R := stable) (M := P.init) (N := P.init)
    ha (dev.code t) (dev.window t) 28 [] (list (regs base w work 0 0) t.2.val) rfl
    (Immediate.alu (v := u (count base)) (by rw [Immediate.imm (by omega)]; rfl)
      (Immediate.step (by decide) rfl flag
        ⟨rfl,Immediate.add (k := 16*pitch base w+8) (by omega) rfl
          ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,congrArg some eq,
           cleared 0,cleared 1,cleared 2,cleared 3,cleared 4,cleared 5,cleared 6,cleared 7,
           cleared 8,cleared 9,cleared 10,trivial⟩⟩))
  exact ⟨z,init.before (p.before q),hz⟩

theorem Input.loads (h : Input base w key draw work coins heap f) (hj : j < count base)
    (same : ∀ l, stable l → (machine base w key draw work coins heap).init l = M l)
    (t : Id) {i : ℕ} (hi : i < 4*w) :
    let P := machine base w key draw work coins heap
    Load (P.env t) stable M (.sp .global) 8 (plane base w work j + u (16*i)).toNat
        (u (Sum.hi (f.parts j i))).toNat ∧
    Load (P.env t) stable M (.sp .global) 8 (plane base w work j + u (16*i) - u 8).toNat
        (u (Sum.lo (f.parts j i))).toNat := by
  intro P
  obtain ⟨l,r⟩ := h.partials j hj i hi
  have n := count_range base
  have fit : 4*w*j+i < 44*w := by nlinarith
  have low := Buffer.load h.target h.admit rfl (.inr rfl)
    (by unfold sumIndex coinIndex; omega) t stable_field l
  have high := Buffer.load h.target h.admit rfl (.inr rfl)
    (by unfold sumIndex coinIndex; omega) t stable_field r
  have join (x y : ℕ) : u (x+y) = u x + u y := UInt64.ofNat_add _ _
  have e : plane base w work j + u (16*i) =
      addPtr work.addr (8*(2*(pitch base w+(4*w*j+i))+1)) := by
    rw [plane,addPtr,UInt64.add_assoc,← join]
    congr 2
    ring
  have p : plane base w work j + u (16*i) - u 8 =
      addPtr work.addr (8*(2*(pitch base w+(4*w*j+i)))) := by
    rw [e,addPtr,addPtr,Nat.mul_succ,join,← UInt64.add_assoc,UInt64.add_sub_cancel]
  rw [p,e,word_lo,word_hi]
  exact ⟨high.transport (fun _ => id) same,low.transport (fun _ => id) same⟩

theorem Input.load (h : Input base w key draw work coins heap f) (hj : j < count base)
    (same : ∀ l, stable l → (machine base w key draw work coins heap).init l = M l)
    (t : Id) (hs : Abs s 46 (list (regs base w work j x) t.2.val)) :
    let P := machine base w key draw work coins heap
    ∃ b, Lane P t stable M M s b blank ∧
      Abs b 53 (liveAt (Refill.partials (pass base)) (f.parts j t.2.val)
        (regs base w work j x) t.2.val) := by
  intro P
  have dev := layout base w key draw work coins heap
  have ht : t.2.val < 256 := t.2.isLt
  have hw := h.width
  have flag : (if (u (4*w)).toNat % 2^32 ≤ (u t.2.val).toNat % 2^32 then (1:UInt64) else 0)
      = if t.2.val < 4*w then 0 else 1 := by
    rw [toNat_ofNat_lt (by omega),toNat_ofNat_lt (by omega),
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    split_ifs <;> first | rfl | omega
  by_cases hi : t.2.val < 4*w
  · obtain ⟨high,low⟩ := h.loads hj same t hi
    rw [ite_eq_left hi] at flag
    exact straight (P := P) (t := t) (R := stable) (M := M) (N := M)
      hs (dev.code t) (dev.window t) 7
      [u (Sum.hi (f.parts j t.2.val)),u (Sum.lo (f.parts j t.2.val))] _ rfl
      (Immediate.alu (v := u (4*w)) (by rw [Immediate.imm (by omega)]; rfl)
        ⟨congrArg some flag,high,low,by live⟩)
  · rw [h.pad j _ (by omega)]
    rw [ite_eq_right hi] at flag
    obtain ⟨b,p,hb⟩ := straight (R := stable) (M := M) (N := M) hs (dev.code t) (dev.window t) 4 []
      ((42,1)::liveAt (Refill.partials (pass base)) 0 (regs base w work j x) t.2.val) rfl
      (Immediate.alu (v := u (4*w)) (by rw [Immediate.imm (by omega)]; rfl)
        ⟨congrArg some flag,by live⟩)
    obtain ⟨z,q,hz⟩ := taken (R := stable) (M := M) (N := M) (p := 42) (dest := 53)
      (v := 1) hb (dev.code t) rfl rfl (by decide)
    exact ⟨z,p.before q,hz.tail rfl⟩

theorem Input.firstPlane (h : Input base w key draw work coins heap f) (ok : f.status = 0) :
    let P := machine base w key draw work coins heap
    Source (pass base) P zero stable (initial P).thread P.init (plane base w work 0) 0 0
      (f.parts 0) := by
  intro P q
  refine ⟨_,(Segment.refl P (warpOf zero q) (initial P)).inputs (fun _ e => e.elim),?_⟩
  intro t _
  obtain ⟨s,p,hs⟩ := h.prepare ok t
  obtain ⟨b,r,hb⟩ := h.load (M := P.init) (count_range base).1 (fun _ _ => rfl) t hs
  exact ⟨b,p.before r,hb⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst

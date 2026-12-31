import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillInput
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillSave

/-!
# Status and saved words used by the refinement leader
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

open DecisionFirst (externalByte word_small word_nat)
variable {X : ℕ}

def arrived (work : Buffer) (X : ℕ) := list (frame (u work.addr) 11 X) 0

theorem Input.ready (h : Input key draw work k heap f a) :
    Save.Ready key draw work k heap := ⟨h.admit,h.proposal,h.target,h.separate,h.round.2⟩

/-- Only heap and argument bytes are read from a previous stage. -/
def Intact (key draw work : Buffer) (k : ℕ) (heap : List Alloc) (m : Mem) :=
  ∀ l, stable l → (machine key draw work k heap).init l = m l

theorem Intact.args (hm : Intact key draw work k heap M) : Save.Launched key draw work k heap M :=
  fun l e => hm l (args_stable l e)

theorem Input.status (h : Input key draw work k heap f a) (hm : Intact key draw work k heap M) :
    let P := machine key draw work k heap
    Load (P.env headLane) stable M (.sp .global) 4
      (u draw.addr + 1880064).toNat (u a.status).toNat := by
  have ha : a.status < 2^32 := h.current.1
  rw [toNat_ofNat_lt (by omega)]
  exact (Buffer.load h.proposal h.admit rfl (.inl rfl) (by decide) headLane
    stable_field h.current).transport (fun _ => id) hm

theorem Input.row (h : Input key draw work k heap f a) (hm : Intact key draw work k heap M) :
    let P := machine key draw work k heap
    Load (P.env headLane) stable M (.sp .global) 8
      (u key.addr + 43159616).toNat (u a.row).toNat := by
  rw [toNat_ofNat_lt h.bound.1]
  exact (Buffer.load h.secret h.admit rfl (.inr rfl) (by decide) headLane
    stable_field h.bound).transport (fun _ => id) hm

theorem Input.boundWord (h : Input key draw work k heap f a) (hm : Intact key draw work k heap M)
    (i : ℕ) (hi : i < 8) :
    let P := machine key draw work k heap
    Load (P.env headLane) stable M (.sp .global) 4
      (addPtr work.addr (4*(DecisionFirst.Save.sumIndex+11+i))).toNat
      (u (Fixed.word f.tail i)).toNat := by
  rw [word_nat]
  exact (Buffer.load h.target h.admit rfl (.inl rfl)
    (by unfold DecisionFirst.Save.sumIndex; omega) headLane stable_field
    (h.previous.bound i hi)).transport (fun _ => id) hm

theorem Input.inspect (h : Input key draw work k heap f a)
    (hm : Intact key draw work k heap M) (hs : Abs s 525 (arrived work X)) :
    let P := machine key draw work k heap
    ∃ z, Lane P headLane stable M N s z blank ∧
      Abs z (if a.status = 5 then 531 else 4110) (arrived work X) := by
  intro P
  have dev := layout key draw work k heap
  have ha : a.status < 2^32 := h.current.1
  have flag : (if (u a.status).toNat % 2^32 = 5 then (0:UInt64) else 1) =
      if a.status = 5 then 0 else 1 := by
    rw [toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt ha]
  have arg := (h.param headLane (i := 1) (by decide)).transport (S := stable) (fun _ => id) hm
  obtain ⟨u,r,hu⟩ := straight (R := stable) (M := M) (N := N)
    hs (dev.code headLane) (dev.window headLane) 5 [u draw.addr,u a.status]
    ((496,if a.status = 5 then 0 else 1)::arrived work X) rfl
    ⟨arg,h.status hm,congrArg some flag,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  by_cases eq : a.status = 5
  · rw [ite_eq_left eq] at hu ⊢
    obtain ⟨z,q,hz⟩ := fall (R := stable) (M := M) (N := N) (p := 496) (dest := 4110)
      hu (dev.code headLane) rfl rfl
    exact ⟨z,r.before q,hz.tail rfl⟩
  · rw [ite_eq_right eq] at hu ⊢
    obtain ⟨z,q,hz⟩ := taken (R := stable) (M := M) (N := N) (p := 496) (dest := 4110) (v := 1)
      hu (dev.code headLane) rfl rfl (by decide)
    exact ⟨z,r.before q,hz.tail rfl⟩


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill

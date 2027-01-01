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

open WorkLayout

open DecisionFirst (Request stable stable_field stable_ext args_stable)
variable {σ : Shape} {base w : ℕ} {key draw work : Buffer} {k : ℕ} {heap : List Alloc} {a : Request}
    {f : Data} {t : Id} {s : Thread} {M N : Mem} {R : WriteSet} {j x : ℕ}

open DecisionFirst (externalByte word_small word_nat)
variable {X : ℕ}

def arrived (work : Buffer) (X : ℕ) := list (frame (u work.addr) 11 X) 0

theorem Shape.Input.ready (h : σ.Input base w key draw work k heap f a) :
    Save.Ready σ base w key draw work k heap :=
        ⟨h.width,h.admit,h.proposal,h.target,h.separate,h.round.2⟩

/-- Only heap and argument bytes are read from a previous stage. -/
def Intact (σ : Shape) (base w : ℕ) (key draw work : Buffer) (k : ℕ) (heap : List Alloc)
    (m : Mem) :=
  ∀ l, stable l → (σ.machine base w key draw work k heap).init l = m l

theorem Intact.args (hm : Intact σ base w key draw work k heap M) : Save.Launched σ base w key draw
    work k heap M :=
  fun l e => hm l (args_stable l e)

theorem Shape.Input.status (h : σ.Input base w key draw work k heap f a)
    (hm : Intact σ base w key draw work k heap M) :
    let P := σ.machine base w key draw work k heap
    Load (P.env headLane) stable M (.sp .global) 4
      (off (u draw.addr) (4*drawStatus w)).toNat (u a.status).toNat := by
  have ha : a.status < 2^32 := h.current.1
  rw [toNat_ofNat_lt (by omega),off_eq]
  exact (Buffer.load h.proposal h.admit (σ.heapOnly base w) (.inl rfl) (by omega) headLane
    stable_field h.current).transport (fun _ => id) hm

theorem Shape.Input.row (h : σ.Input base w key draw work k heap f a)
    (hm : Intact σ base w key draw work k heap M) :
    let P := σ.machine base w key draw work k heap
    Load (P.env headLane) stable M (.sp .global) 8
      (off (u key.addr) (8*Norm.rowIndex w)).toNat (u a.row).toNat := by
  rw [toNat_ofNat_lt h.bound.1,off_eq]
  exact (Buffer.load h.secret h.admit (σ.heapOnly base w) (.inr rfl)
    (by have := (Norm.sizes w).2.1; omega) headLane
    stable_field h.bound).transport (fun _ => id) hm

theorem Shape.Input.boundWord (h : σ.Input base w key draw work k heap f a)
    (hm : Intact σ base w key draw work k heap M) (i : ℕ) (hi : i < 8) :
    let P := σ.machine base w key draw work k heap
    Load (P.env headLane) stable M (.sp .global) 4
      (off (u work.addr) (4*(sumIndex base w+(11+i)))).toNat
      (u (Fixed.word f.tail i)).toNat := by
  rw [word_nat,off_eq,← Nat.add_assoc]
  exact (Buffer.load h.target h.admit (σ.heapOnly base w) (.inl rfl)
    (by omega) headLane stable_field
    (h.previous.bound i hi)).transport (fun _ => id) hm

theorem Shape.Input.inspect (h : σ.Input base w key draw work k heap f a)
    (hm : Intact σ base w key draw work k heap M) (hs : Abs s (σ.pc 525) (arrived work X)) :
    let P := σ.machine base w key draw work k heap
    ∃ z, Lane P headLane stable M N s z blank ∧
      Abs z (if a.status = 5 then σ.pc 531 else σ.pc 4110) (arrived work X) := by
  shapes σ <;>
  · intro P
    have dev := σ.layout base w key draw work k heap
    have ha : a.status < 2^32 := h.current.1
    have flag : (if (u a.status).toNat % 2^32 = 5 then (0:UInt64) else 1) =
        if a.status = 5 then 0 else 1 := by
      rw [toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt ha]
    have arg := (h.param headLane (i := 1) (by decide)).transport (S := stable) (fun _ => id) hm
    have fit : 4*drawStatus w < 2^64 := by
      have := h.width
      unfold drawStatus imageIndex
      omega
    have st := h.status hm
    obtain ⟨u,r,hu⟩ := straight (R := stable) (M := M) (N := N)
      hs (dev.code headLane) (dev.window headLane) 5 [u draw.addr,u a.status]
      ((σ.reg 496,if a.status = 5 then 0 else 1)::arrived work X) rfl
      ⟨arg,Immediate.add (k := 4*drawStatus w) fit rfl
        ⟨st,congrArg some flag,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩
    by_cases eq : a.status = 5
    · rw [ite_eq_left eq] at hu ⊢
      obtain ⟨z,q,hz⟩ := fall (R := stable) (M := M) (N := N) (p := σ.reg 496)
        (dest := σ.pc 4110) hu (dev.code headLane) rfl rfl
      exact ⟨z,r.before q,hz.tail rfl⟩
    · rw [ite_eq_right eq] at hu ⊢
      obtain ⟨z,q,hz⟩ := taken (R := stable) (M := M) (N := N) (p := σ.reg 496)
          (dest := σ.pc 4110) (v := 1)
        hu (dev.code headLane) rfl rfl (by decide)
      exact ⟨z,r.before q,hz.tail rfl⟩


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill

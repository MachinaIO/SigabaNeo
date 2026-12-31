import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionLocal
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionBounds
import SigabaNeoStd.Lattices.GPU.Trapdoor.Fields

/-!
# Global inputs of the first decision after the block reduction
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- The status left by the proposal sampler, the row bound from the key,
and the comparison coin in transmission order. -/
structure Request where
  status : ℕ
  row : ℕ
  tape : Word64 × Word64 × Word64

def Request.word (a : Request) : ℕ → ℕ
  | 0 => a.tape.1.val
  | 1 => a.tape.2.1.val
  | _ => a.tape.2.2.val

def Request.coin (a : Request) := coin3 a.tape

theorem Request.fits (a : Request) (i : ℕ) : a.word i < 2^64 := by
  unfold word
  split <;> exact Fin.isLt _

theorem Request.prefix (a : Request) : a.word 0 / 2^38 = (highBits a.coin).val := by
  have hb := a.tape.2.1.isLt
  have hc := a.tape.2.2.isLt
  simp only [highBits,coin,coin3,word]
  omega

def rowIndex := 5394952

structure Controls (key draw work coins : Buffer) (heap : List Alloc) (a : Request) : Prop where
  radius : a.row ≤ 2^35
  tape : coins.Fits heap 24
  separate : draw.slot ≠ work.slot
  distinct : coins.slot ≠ work.slot
  distinctStatus : coins.slot ≠ draw.slot
  current : draw.initialized (machine key draw work coins heap).init 4 drawStatus a.status
  bound : key.initialized (machine key draw work coins heap).init 8 rowIndex a.row
  bits : ∀ i < 3, coins.initialized (machine key draw work coins heap).init 8 i (a.word i)

structure Prepared (key draw work coins : Buffer) (heap : List Alloc) (f : Data) (a : Request)
    : Prop extends Input key draw work coins heap f, Controls key draw work coins heap a where
  keyOk : f.status = 0

variable {key draw work coins : Buffer} {heap : List Alloc} {f : Data}
variable {a : Request}

/-- Globals and the parameter table survive both the shared reduction and
the leader's local stores. -/
def stable : WriteSet
  | .heap _ _ | .byte _ none _ => True
  | _ => False

theorem args_stable (l : Loc) (k : argsOnly l) : stable l := by
  cases l with
  | byte _ r _ => cases r <;> trivial
  | _ => trivial

theorem stable_ext (l : Loc) (e : stable l) : externalByte l := by
  cases l with
  | byte _ p _ =>
    cases p
    · trivial
    · exact False.elim e
  | _ => trivial

theorem stable_field {p : Buffer} {w i : ℕ} (l : Loc) (e : p.field w i l) : stable l := by
  obtain ⟨_,_,rfl⟩ := e
  trivial

abbrev start (key draw work coins : Buffer) (heap : List Alloc) (f : Data) :=
  install f.terms (machine key draw work coins heap).init

theorem stable_start (key draw work coins : Buffer) (heap : List Alloc) (f : Data)
    (l : Loc) (e : stable l) :
    (machine key draw work coins heap).init l = start key draw work coins heap f l :=
  outside (stable_ext l e) _ _

theorem paramAt (h : Prepared key draw work coins heap f a) {i : ℕ} (hi : i < 4) :
    Load ((machine key draw work coins heap).env threadZero) argsOnly
      (start key draw work coins heap f) (.sp .param) 8 (262144*(i+1))
      (u (bufferAt key draw work coins i).addr).toNat := by
  have hd : (bufferAt key draw work coins i).addr < 2^64 := by
    interval_cases i
    · exact h.secret.ptr h.admit (by decide)
    · exact h.proposal.ptr h.admit (by decide)
    · exact h.target.ptr h.admit (by decide)
    · exact h.tape.ptr h.admit (by decide)
  apply (readArg key draw work coins heap threadZero hi hd).transport (fun _ => id)
  intro l e
  cases l with
  | byte _ idx _ => cases idx <;> first | rfl | exact False.elim e
  | _ => exact False.elim e

theorem readStatus (h : Prepared key draw work coins heap f a) :
    Load ((machine key draw work coins heap).env threadZero) stable
      (start key draw work coins heap f) (.sp .global) 4
      (u draw.addr + 1880064).toNat (u a.status).toNat := by
  have hs : a.status < 2^32 := h.current.1
  rw [toNat_ofNat_lt (by omega)]
  exact (Buffer.load h.proposal h.admit rfl (.inl rfl) (by decide) threadZero
    stable_field h.current).transport (fun _ => id) (stable_start _ _ _ _ _ _)

theorem readRow (h : Prepared key draw work coins heap f a) :
    Load ((machine key draw work coins heap).env threadZero) stable
      (start key draw work coins heap f) (.sp .global) 8
      (u key.addr + 43159624 - 8).toNat (u a.row).toNat := by
  rw [toNat_ofNat_lt h.bound.1,UInt64.sub_eq_add_neg,UInt64.add_assoc]
  exact (Buffer.load h.secret h.admit rfl (.inr rfl) (by decide) threadZero
    stable_field h.bound).transport (fun _ => id) (stable_start _ _ _ _ _ _)

theorem readCoin (h : Prepared key draw work coins heap f a) {i : ℕ} (hi : i < 3)
    {R : WriteSet} (fromTape : ∀ l, coins.field 8 i l → R l) :
    Load ((machine key draw work coins heap).env threadZero) R
      (start key draw work coins heap f) (.sp .global) 8
      (addPtr coins.addr (8*i)).toNat (u (a.word i)).toNat := by
  rw [toNat_ofNat_lt (a.fits i)]
  exact (Buffer.load (R := coins.field 8 i) h.tape h.admit rfl (.inr rfl) (by omega) threadZero
    (fun _ => id) (h.bits i hi)).transport fromTape
      (fun _ k => stable_start _ _ _ _ _ _ _ (stable_field _ k))

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst

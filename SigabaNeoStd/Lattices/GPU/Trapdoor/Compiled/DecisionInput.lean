import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionParams
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionWord
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillFrame

/-!
# Reading the key status and preparing the first decision
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open WorkLayout

/-- The key status and the planes of signed tile sums from the norm kernel. -/
structure Data where
  status : ℕ
  parts : ℕ → ℕ → ℤ

/-- Value of the unscaled square, before placing it in the 352-bit accumulator. -/
def Data.total (f : Data) (base : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (count base), Reduction.block (f.parts j) * 2^(j*Decision.shift base)

def scaled (base : ℕ) (v : ℤ) := v.toNat * 2^(208-Decision.shift base)

structure Access (base w : ℕ) (key draw work coins : Buffer) (heap : List Alloc) (flag : ℕ) : Prop where
  width : w ≤ 60
  tiles : 0 < w
  admit : (launch key draw work coins heap).Admits (kernel base w)
  secret : key.Fits heap (4*KeyLayout.flagIndex w+4)
  proposal : draw.Fits heap (4*drawStatus w+4)
  target : work.Fits heap (4*(sumIndex base w+19)+4)
  apart : key.slot ≠ draw.slot
  status : key.initialized (machine base w key draw work coins heap).init 4 (KeyLayout.flagIndex w) flag

structure Input (base w : ℕ) (key draw work coins : Buffer) (heap : List Alloc) (f : Data)
    : Prop extends Access base w key draw work coins heap f.status where
  partials : ∀ j < count base, ∀ i < 4*w,
    available work (machine base w key draw work coins heap).init (pitch base w+(4*w*j+i))
      (f.parts j i)
  pad : ∀ j i, 4*w ≤ i → f.parts j i = 0
  small : ∀ j < count base, |Reduction.block (f.parts j)| < 2^127

variable {base w : ℕ} {key draw work coins : Buffer} {heap : List Alloc} {f : Data}

def head (w : ℕ) (key : Buffer) (l : Loc) := argsOnly l ∨ key.field 4 (KeyLayout.flagIndex w) l

def externalByte : WriteSet
  | .byte _ (some (_, none)) _ => False
  | _ => True

abbrev zero : Group := ⟨0,by decide⟩
abbrev threadZero : Id := (zero,⟨0,by decide⟩)

theorem outside {l : Loc} (e : externalByte l) (v : Terms) (m : Mem) :
    m l = install v m l := by
  cases l with
  | byte _ idx _ =>
    rcases idx with _|⟨_,_|_⟩
    · rfl
    · exact e.elim
    · rfl
  | _ => rfl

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

theorem layout (base w : ℕ) (key draw work coins : Buffer) (heap : List Alloc) :
    Device (n := 1*1*1) (machine base w key draw work coins heap) (kernel base w).body :=
  device (d := (kernel base w)) (x := 1) (y := 1)
    (args := [key.addr,draw.addr,work.addr,coins.addr,0]) (heap := heap) rfl

theorem initialRegs (base w : ℕ) (key draw work coins : Buffer) (heap : List Alloc) (t : Id) :
    Abs (((machine base w key draw work coins heap).env t).start) 0 [(0,u t.2.val)] := by
  have hl : t.2.val < 256 := t.2.isLt
  refine ⟨rfl,rfl,?_⟩
  intro r v h
  match r with
  | 0 =>
    have he : u t.2.val = v := Option.some.inj h
    rw [← he,toNat_ofNat_lt (by omega)]
    conv_rhs => rw [← Nat.mod_eq_of_lt hl]
    rfl
  | _+1 => cases h

def valid (x : ℕ) : UInt64 := if x = 0 then 1 else 0

/-- At the status branch r9 holds the key status and r12 the destination. -/
def checked (w : ℕ) (draw work : Buffer) (f : Data) (t : Id) : SymRegs :=
  [(10,valid f.status),(9,u f.status),(5,u work.addr),(0,u t.2.val),(6,1572864),(7,1572896),
   (12,u draw.addr + u (4*drawStatus w))]

theorem statusTest {s : ℕ} (hs : s < 2^32) :
    (if (u s).toNat % 2^32 = 0 then (1:UInt64) else 0) = valid s := by
  rw [toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt hs]
  rfl

/-- A store of a 32-bit value into `Proposal::status`. -/
theorem putStatus (h : Input base w key draw work coins heap f) (t : Id) (v : ℕ) (hv : v < 2^32) :
    Store ((machine base w key draw work coins heap).env t) (draw.image 4 fun _ => v) (.sp .global) 4
      (u draw.addr + u (4*drawStatus w)).toNat (u v).toNat (draw.field 4 (drawStatus w)) := by
  rw [toNat_ofNat_lt (by omega)]
  exact Buffer.store (i := drawStatus w) h.proposal h.admit rfl (.inl rfl) (by omega) t
    (fun _ => v)

theorem boot (h : Input base w key draw work coins heap f) (t : Id) (N : Mem) :
    let P := machine base w key draw work coins heap
    ∃ s, Lane P t (head w key) P.init N (P.env t).start s blank ∧
      Abs s 12 (checked w draw work f t) := by
  intro P
  let args := [key.addr,draw.addr,work.addr,coins.addr,0]
  have h₀ := (readArg base w key draw work coins heap t (i := 0) (by decide)
    (h.secret.ptr h.admit (by omega))).transport (S := head w key) (N := P.init)
    (fun _ e => .inl e) (fun _ _ => rfl)
  have h₁ := (readArg base w key draw work coins heap t (i := 1) (by decide)
    (h.proposal.ptr h.admit (by omega))).transport (S := head w key) (N := P.init)
    (fun _ e => .inl e) (fun _ _ => rfl)
  have h₂ := (readArg base w key draw work coins heap t (i := 2) (by decide)
    (h.target.ptr h.admit (by omega))).transport (S := head w key) (N := P.init)
    (fun _ e => .inl e) (fun _ _ => rfl)
  have hc : (P.env t).code = (kernel base w).body := rfl
  have hw : (P.env t).window = 0 := window (args := args) (heap := heap) (kernel base w) t
  have hv : f.status < 2^32 := h.status.1
  have hr := Buffer.load (R := head w key) h.secret h.admit rfl (.inl rfl) (by omega)
    t (fun _ e => .inr e) h.status
  rw [← toNat_ofNat_lt (by omega : f.status < 2^64), addPtr, ← off_eq] at hr
  have fit : 4*drawStatus w < 2^64 := by
    have := h.width
    unfold drawStatus imageIndex
    omega
  exact straight (P := P) (t := t) (R := head w key) (M := P.init) (N := N)
    (initialRegs base w key draw work coins heap t) hc hw 12
    [u key.addr,u draw.addr,u work.addr,u f.status] (checked w draw work f t) rfl
    ⟨h₀,h₁,h₂,hr,Immediate.add fit rfl ⟨congrArg some (statusTest hv),by live⟩⟩

def planeMem (f : Data) (j : ℕ) (m : Mem) := install (fun _ => f.parts j) m

abbrev last (base : ℕ) := count base - 1

abbrev start (base w : ℕ) (key draw work coins : Buffer) (heap : List Alloc) (f : Data) :=
  planeMem f (last base) (machine base w key draw work coins heap).init

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst

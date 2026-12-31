import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionParams

/-!
# Launch of the first decision kernel and its key status test

The single CTA of `decision_kernel<true>` receives the key, the proposal, the
workspace, the comparison coins and round zero. Instructions 0 to 13 load the
three pointers used before the reduction and the key status. Instruction 14
branches on that status.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

/-- The key status and the first plane of block sums left by `norm_v_kernel`. -/
structure Data where
  status : ℕ
  partials : ℕ → ℤ

/-- Threads beyond the 124 tiles contribute zero to the reduction. -/
def Data.terms (f : Data) : Terms := fun _ i => if i < 124 then f.partials i else 0

/-- The status words are 32-bit fields at fixed offsets of `Key` and `Proposal`. -/
def keyStatus := 10789906
def drawStatus := 470016

structure Access (key draw work coins : Buffer) (heap : List Alloc) (flag : ℕ) : Prop where
  admit : (launch key draw work coins heap).Admits decision_first_kernel
  secret : key.Fits heap 43159628
  proposal : draw.Fits heap 1880068
  target : work.Fits heap 5608872
  apart : key.slot ≠ draw.slot
  status : key.initialized (machine key draw work coins heap).init 4 keyStatus flag

structure Input (key draw work coins : Buffer) (heap : List Alloc) (f : Data)
    : Prop extends Access key draw work coins heap f.status where
  partials : ∀ i < 124,
    available work (machine key draw work coins heap).init (349184+i) (f.partials i)

variable {key draw work coins : Buffer} {heap : List Alloc} {f : Data}

/-- Bytes read up to the status branch: the arguments and the key status. -/
def head (key : Buffer) (l : Loc) := argsOnly l ∨ key.field 4 keyStatus l

/-- Bytes read before the reduction on a valid key. No thread writes any of them. -/
def reads (key work : Buffer) (l : Loc) :=
  head key l ∨ ∃ i < 248, work.field 8 (698368+i) l

/-- The four registers that survive the reduction and the word conversion. -/
def keep (a b c d : UInt64) : SymRegs := [(6,a),(7,b),(9,c),(14,d)]

/-- Stack addresses and the two status pointers that stay live across the reduction. -/
def pointers (key draw : Buffer) : SymRegs :=
  keep 1572864 1572896 (u key.addr + 43159624) (u draw.addr + 1880064)

theorem layout (key draw work coins : Buffer) (heap : List Alloc) :
    Device (n := 1*1*1) (machine key draw work coins heap) decision_first_kernel.body :=
  device (d := decision_first_kernel) (x := 1) (y := 1)
    (args := [key.addr,draw.addr,work.addr,coins.addr,0]) (heap := heap) rfl

theorem initialRegs (key draw work coins : Buffer) (heap : List Alloc) (t : Id) :
    Abs (((machine key draw work coins heap).env t).start) 0 [(0,u t.2.val)] := by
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

/-- Registers at the status branch. Register 10 still holds the loaded status. -/
def checked (key draw work : Buffer) (f : Data) (t : Id) : SymRegs :=
  [(11,valid f.status),(10,u f.status),(5,u work.addr),(12,u t.2.val)] ++ pointers key draw

theorem statusTest {s : ℕ} (hs : s < 2^32) :
    (if (u s).toNat % 2^32 = 0 then (1:UInt64) else 0) = valid s := by
  rw [toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt hs]
  rfl

/-- A store of a 32-bit value into `Proposal::status`. -/
theorem putStatus (h : Input key draw work coins heap f) (t : Id) (v : ℕ) (hv : v < 2^32) :
    Store ((machine key draw work coins heap).env t) (draw.image 4 fun _ => v) (.sp .global) 4
      (u draw.addr + 1880064).toNat (u v).toNat (draw.field 4 drawStatus) := by
  rw [toNat_ofNat_lt (by omega)]
  exact Buffer.store (i := drawStatus) h.proposal h.admit rfl (.inl rfl) (by decide) t
    (fun _ => v)

theorem boot (h : Input key draw work coins heap f) (t : Id) (N : Mem) :
    let P := machine key draw work coins heap
    ∃ s, Lane P t (head key) P.init N (P.env t).start s blank ∧
      Abs s 14 (checked key draw work f t) := by
  intro P
  let args := [key.addr,draw.addr,work.addr,coins.addr,0]
  have h₀ := (readArg key draw work coins heap t (i := 0) (by decide)
    (h.secret.ptr h.admit (by decide))).transport (S := head key) (N := P.init)
    (fun _ e => .inl e) (fun _ _ => rfl)
  have h₁ := (readArg key draw work coins heap t (i := 1) (by decide)
    (h.proposal.ptr h.admit (by decide))).transport (S := head key) (N := P.init)
    (fun _ e => .inl e) (fun _ _ => rfl)
  have h₂ := (readArg key draw work coins heap t (i := 2) (by decide)
    (h.target.ptr h.admit (by decide))).transport (S := head key) (N := P.init)
    (fun _ e => .inl e) (fun _ _ => rfl)
  have hc : (P.env t).code = decision_first_kernel.body := rfl
  have hw : (P.env t).window = 0 := window (args := args) (heap := heap) decision_first_kernel t
  have hv : f.status < 2^32 := h.status.1
  have hr := Buffer.load (R := head key) h.secret h.admit rfl (.inl rfl) (by decide)
    t (fun _ e => .inr e) h.status
  rw [← toNat_ofNat_lt (by omega : f.status < 2^64)] at hr
  exact straight (P := P) (t := t) (R := head key) (M := P.init) (N := N)
    (initialRegs key draw work coins heap t) hc hw 14
    [u key.addr,u draw.addr,u work.addr,u f.status] (checked key draw work f t) rfl
    ⟨h₀,h₁,h₂,hr,congrArg some (statusTest hv),rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst

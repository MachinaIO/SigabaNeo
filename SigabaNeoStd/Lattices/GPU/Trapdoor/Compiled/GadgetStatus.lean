import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetStatusSteps
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.AtomicWord
import SigabaNeoStd.GPU.PTX.Block.MaximumGroup

/-!
# The atomic status update of `gadget_kernel`

Instruction 5036 raises the 32-bit status word of the output, at byte 1368064
behind the output pointer, to the status that a failed leader reports. The
word is common to all coefficients, so the old value that the instruction
returns in register 4506 is arbitrary. Every statement below holds for each
old value.

On each tape a lane that arrives at instruction 5019 does one of three
things. A lane other than the first of its coefficient exits. A leader with
verdict zero continues at instruction 5069. A leader with verdict one issues
the atomic maximum and continues at instruction 5037.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Status
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Entry (Params Id machine launch lane Input statusIndex)
open Maximum (Word Path)

variable {p : Params} {t : Id p} {s : Thread} {ρ σ : SymRegs} {R W : WriteSet} {N : Mem}
  {tgt ap : ℕ → ℕ} {st n a v : ℕ} {c : UInt64} {H : Thread → Prop}

/-- Index of the status word of the output in 32-bit words. -/
def outIndex := 342016

/-- Bytes of the output up to the end of its status word. -/
def outBytes := 4*outIndex+4

/-- The 32-bit status word of the output. -/
def status (p : Params) : Word := p.out.maximum 4 outIndex (.inl rfl)

theorem status_owns (l : Loc) : (status p).owns l ↔ p.out.field 4 outIndex l :=
  Buffer.maximum_owns l

theorem status_has (m : Mem) (v : ℕ) :
    (status p).Has m v ↔ p.out.initialized m 4 outIndex v :=
  Buffer.maximum_has m v

/-- The bytes that the atomic instruction addresses are the status word. -/
theorem word (fit : p.out.Fits p.heap n) (admit : (launch p).Admits gadget_kernel)
    (hn : outBytes ≤ n) (t : Id p) :
    ((machine p).env t).bytes (.sp .global) (status p).n (status p).n
      (u p.out.addr + UInt64.ofNat 1368064).toNat = some (status p).locs :=
  Buffer.atomicAddress (Buffer.address (i := outIndex) (w := 4) fit admit Entry.globals
    (.inl rfl) hn t)

/-- The decoded instruction 5036 is the unsigned maximum on the status word. -/
theorem atomLine (hs : Abs s 5036 σ) :
    ((machine p).env t).code[s.pc]? =
      some (none,(status p).instr 4506 (.disp 4505 64 0) (.reg 4497)) := by
  rw [Entry.code t,hs.2.1]
  exact atomCode

theorem atomPointer (hs : Abs s 5036 σ) (k : Armed p ρ σ a) :
    s.val ((machine p).env t) (.disp 4505 64 0) =
      some (u p.out.addr + UInt64.ofNat 1368064).toNat :=
  src_ok hs (Entry.window t) (by
    change (look σ 4505).map (fun x => off x 0) = _
    rw [k.address]
    rfl)

theorem atomValue (hs : Abs s 5036 σ) (k : Armed p ρ σ a) (ha : a < 2^32) :
    s.val ((machine p).env t) (.reg 4497) = some a := by
  have e := src_ok (P := machine p) (t := t) hs (Entry.window t) (a := .reg 4497) k.value
  rwa [toNat_ofNat_lt (by omega)] at e

/-- The register file after the atomic instruction returned `old`. -/
theorem returned (hs : Abs s 5036 σ) (k : Armed p ρ σ a) {old : ℕ} (ho : old < 2^32) :
    Abs (s.set 4506 old).adv 5037 ((4506,u old)::σ) ∧ Keeps ρ ((4506,u old)::σ) := by
  have set := hs.set 4506 (u old)
  rw [toNat_ofNat_lt (by omega)] at set
  exact ⟨set,k.keeps.push (by decide) _⟩

/-- Instruction 5036 as a single step of the interleaving semantics. Whatever
status `old` the word holds, the lane can issue the atomic maximum, and every
step that it can take there returns `old` in register 4506 and leaves
`max old a` in the word. -/
theorem atomic (fit : p.out.Fits p.heap n) (admit : (launch p).Admits gadget_kernel)
    (hn : outBytes ≤ n) (hs : Abs s 5036 σ) (k : Armed p ρ σ a) (ha : a < 2^32)
    {m : Mem} {old : ℕ} (has : (status p).Has m old) :
    Valid ((machine p).env t) s ((status p).event a (.num old)) (s.set 4506 old).adv ∧
      ∀ r z m', Valid ((machine p).env t) s r z → Transfer m r m' →
        r = (status p).event a (.num old) ∧ z = (s.set 4506 old).adv ∧
          m' = upd m (status p).locs (max old a) :=
  Word.execute hs.1 (atomLine hs) (atomPointer hs k) (atomValue hs k ha) ha
    (word fit admit hn t) has

/-- Instruction 5036 as an update of a maximum path. The continuation has to
handle every old status, with the registers of the lane kept and the old
status in register 4506. -/
theorem update (fit : p.out.Fits p.heap n) (admit : (launch p).Admits gadget_kernel)
    (hn : outBytes ≤ n) (hs : Abs s 5036 σ) (k : Armed p ρ σ a) (ha : a < 2^32)
    (rest : ∀ old < 2^32, ∀ z τ, Abs z 5037 τ → Keeps ρ τ →
      look τ 4506 = some (u old) →
      Path (machine p) t (status p) R (machine p).init N H z W v) :
    Path (machine p) t (status p) R (machine p).init N H s W (max a v) := by
  refine Path.update (dest := 4506) (ptr := .disp 4505 64 0) (src := .reg 4497) hs.1
    (atomLine hs) (atomPointer hs k) (atomValue hs k ha) ha (word fit admit hn t) ?_
  intro old
  obtain ⟨set,keeps⟩ := returned hs k old.isLt
  exact rest old.val old.isLt _ _ set keeps rfl

/-! ## The three ways through the block -/

/-- A lane other than the first of its coefficient exits. It touches no
memory and issues no atomic instruction. -/
theorem retire (hs : Abs s 5019 ρ) (tid : look ρ 2 = some (u t.2.val)) (ne : lane t ≠ 0) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧
      Maximum.halt (machine p) t z := by
  obtain ⟨a,first,ha⟩ := follower (R := R) (N := N) hs tid ne
  have line : ((machine p).env t).code[a.pc]? = some (none,.exit) := by
    rw [Entry.code t,ha.2.1]
    exact Entry.exit_code
  exact ⟨_,first.before (Lane.exit ha.1 line),rfl,ha.1⟩

/-- The same lane as a path with contribution zero to the status word. -/
theorem retired (hs : Abs s 5019 ρ) (tid : look ρ 2 = some (u t.2.val)) (ne : lane t ≠ 0) :
    Path (machine p) t (status p) R (machine p).init N (Maximum.halt (machine p) t) s
      blank 0 := by
  obtain ⟨z,run,hz⟩ := retire (R := R) (N := N) hs tid ne
  exact .plain run hz

/-- A leader with verdict zero reaches instruction 5069 with every register
below 4493 kept. It touches no memory and issues no atomic instruction. -/
theorem pass (hs : Abs s 5019 ρ) (tid : look ρ 2 = some (u t.2.val)) (lead : lane t = 0)
    (flag : look ρ 27 = some 0) :
    ∃ z σ, Lane (machine p) t R (machine p).init N s z blank ∧ Abs z 5069 σ ∧
      Keeps ρ σ := by
  obtain ⟨z,run,hz⟩ := success (R := R) (N := N) hs tid lead flag
  exact ⟨z,_,run,hz,judged_keeps t 0 ρ⟩

/-- A leader with verdict one raises the status word of the output to at
least `verdict c st` and continues at instruction 5037, where `c` is the range
flag in register 25 and `st` the status of the proposal. The continuation
receives every old status. -/
theorem report (h : Input p tgt st ap) (ro : ∀ n i, R (.byte n none i))
    (fit : p.out.Fits p.heap n) (hn : outBytes ≤ n)
    (hs : Abs s 5019 ρ) (tid : look ρ 2 = some (u t.2.val)) (lead : lane t = 0)
    (flag : look ρ 27 = some 1) (range : look ρ 25 = some c)
    (hr : c = 0 → ∀ l, p.draw.field 4 statusIndex l → R l)
    (rest : ∀ old < 2^32, ∀ z τ, Abs z 5037 τ → Keeps ρ τ →
      look τ 4506 = some (u old) →
      Path (machine p) t (status p) R (machine p).init N H z W v) :
    Path (machine p) t (status p) R (machine p).init N H s W (max (verdict c st) v) := by
  obtain ⟨a,σ,run,ha,armed⟩ := arm (R := R) (N := N) h ro hs tid lead flag range hr
  exact .before run (update fit h.admit hn ha armed (verdict_lt c (Entry.status_lt h)) rest)

/-- The registers that the stores after the atomic instruction and the
epilogue read survive the block: `tid.x` in register 2 and the address of the
output word in register 23. -/
theorem Keeps.live {x y : UInt64} {τ : SymRegs} (k : Keeps ρ τ) (tid : look ρ 2 = some x)
    (ptr : look ρ 23 = some y) : look τ 2 = some x ∧ look τ 23 = some y :=
  ⟨k.get (by decide) tid,k.get (by decide) ptr⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Status

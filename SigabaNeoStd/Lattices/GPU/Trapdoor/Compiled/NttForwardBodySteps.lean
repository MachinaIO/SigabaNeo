import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttForwardControl
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttTransition

/-!
# Shared accesses and register lists of the body of `ntt_forward_kernel`

`PtxSym.Block.straight` and `PtxSym.Block.block` return only the registers that
their caller lists, so they cannot keep an arbitrary tail of registers. The two
access steps below execute one `ld.shared.u32` and one `st.shared.u32` with the
same rules `Lane.load` and `Lane.store` and leave every other register in place.

The register lists name the values of group `g` in pass `s` on the data `x`, on
`y` after the layer of half 1 and on `z` after the layer of half 0.

| list | instructions | new registers |
| --- | --- | --- |
| `addressRegs` | 345..360 | base, positions, addresses, twiddle of lane 0 |
| `sumRegs` | 363..376 | sum and difference of lanes 0 and 2, table addresses |
| `lowRegs` | 378 | low product |
| `pairRegs` | 380..387 | lane 2 of `y`, twiddle of lane 1 |
| `nextRegs` | 390..403 | sum and difference of lanes 1 and 3, table addresses |
| `secondRegs` | 405 | low product |
| `midRegs` | 407..412 | the four lanes of `y` |
| `crossRegs` | 413..428 | lane 0 of `z`, difference of lanes 0 and 1 |
| `crossLow` | 430 | low product |
| `lastRegs` | 432..453 | lanes 1 and 2 of `z`, difference of lanes 2 and 3 |
| `lastLow` | 455 | low product |
| `outRegs` | 457..462 | the four lanes of `z` |
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Forward
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Transform

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {T : Type} {P : Machine T} {t : T} {R W : WriteSet} {M N : Mem}
  {pc i d r b : ℕ} {σ : SymRegs} {C : List PInstr} {v : UInt64}

/-! ## Accesses to the shared tile -/

/-- One `ld.shared.u32` through a register that holds the address of slot `i`. -/
theorem load (hc : (P.env t).code = C) (hw : (P.env t).window = 0)
    (hi : C[pc]? = some (none,.ld .weak (.sp .shared) 4 [d] (.disp r 32 (Int.ofNat 0))))
    (hr : look σ r = some (u (1024+4*i)))
    (hl : Load (P.env t) R M (.sp .shared) 4 (atSlot i) v.toNat) :
    Go P t R M N pc σ (pc+1) ((d,v)::σ) := by
  intro a ha
  have hx : src σ (.disp r 32 (Int.ofNat 0)) = some (low32 (off (u (1024+4*i)) 0)) := by
    change (look σ r).map (fun x => low32 (off x 0)) = _
    rw [hr]
    rfl
  have now : (P.env t).code[a.pc]? =
      some (none,.ld .weak (.sp .shared) 4 [d] (.disp r 32 (Int.ofNat 0))) := by
    rw [hc,ha.2.1,hi]
  exact ⟨_,Lane.load ha.1 now (src_ok ha hw hx) hl,ha.set d v⟩

/-- One `st.shared.u32` of a register to the address of slot `i`. -/
theorem store (hc : (P.env t).code = C) (hw : (P.env t).window = 0)
    (hi : C[pc]? =
      some (none,.st .weak (.sp .shared) 4 (.disp r 32 (Int.ofNat 0)) [.reg b]))
    (hr : look σ r = some (u (1024+4*i))) (hb : look σ b = some v)
    (hs : Store (P.env t) N (.sp .shared) 4 (atSlot i) v.toNat W) :
    ∀ a : Thread, Abs a pc σ → ∃ z, Lane P t R M N a z W ∧ Abs z (pc+1) σ := by
  intro a ha
  have hx : src σ (.disp r 32 (Int.ofNat 0)) = some (low32 (off (u (1024+4*i)) 0)) := by
    change (look σ r).map (fun x => low32 (off x 0)) = _
    rw [hr]
    rfl
  have hv : src σ (.reg b) = some v := hb
  have now : (P.env t).code[a.pc]? =
      some (none,.st .weak (.sp .shared) 4 (.disp r 32 (Int.ofNat 0)) [.reg b]) := by
    rw [hc,ha.2.1,hi]
  exact ⟨_,Lane.store ha.1 now (src_ok ha hw hx) (src_ok ha hw hv) hs,
    ha.1,congrArg (·+1) ha.2.1,ha.2.2⟩

/-! ## Values of one group -/

section values

variable {p : ℕ} (s g : ℕ)

/-- Lane `k` of group `g`. -/
def lane (k : ℕ) : ℕ := Ownership.position s g k

/-- The shared address of lane `k`. -/
def place (k : ℕ) : UInt64 := u (1024+4*lane s g k)

/-- The staged twiddle index of lane `k` in the layer of half `l`. -/
def turn (l k : ℕ) : ℕ := Ownership.twiddle s l (lane s g k)

def turnWord (l k : ℕ) : UInt64 := u (turn s g l k)

/-- The shared addresses of the multiplier and of its Shoup word. -/
def powerAt (l k : ℕ) : UInt64 := u (1024+4*(1024+turn s g l k))

def shoupAt (l k : ℕ) : UInt64 := u (1024+4*(1536+turn s g l k))

def word (x : ℕ → ZMod p) (k : ℕ) : UInt64 := value x (lane s g k)

/-- The difference of the lanes `j` and `k` in the operand order of the listing. -/
def gap (x : ℕ → ZMod p) (j k : ℕ) : UInt64 := minus (word s g x j) (word s g x k) (u p)

variable (tab : Table p)

def power (l k : ℕ) : UInt64 := factor tab true (turn s g l k)

def shoup (l k : ℕ) : UInt64 := quotient tab true (turn s g l k)

/-- `mul.lo` of a difference and its multiplier. -/
def low (x : ℕ → ZMod p) (l j k : ℕ) : UInt64 := low32 (gap s g x j k * power s g tab l j)

end values

/-! ## Registers -/

section registers

variable (s g p : ℕ) (tab : Table p) (x y z : ℕ → ZMod p)

def addressRegs : SymRegs :=
  (290,u (lane s g 0))::(292,place s g 0)::(293,u (lane s g 1))::(295,place s g 1)::
    (296,u (lane s g 2))::(298,place s g 2)::(300,place s g 3)::(302,turnWord s g 1 0)::
    bodyRegs s g p

def sumRegs : SymRegs :=
  (308,word s g y 0)::(312,gap s g x 0 2)::(315,powerAt s g 1 0)::(318,shoupAt s g 1 0)::
    addressRegs s g p

def lowRegs : SymRegs := (320,low s g tab x 1 0 2)::sumRegs s g p x y

def pairRegs : SymRegs :=
  (327,word s g y 2)::(329,turnWord s g 1 1)::lowRegs s g p tab x y

def nextRegs : SymRegs :=
  (335,word s g y 1)::(339,gap s g x 1 3)::(342,powerAt s g 1 1)::(345,shoupAt s g 1 1)::
    pairRegs s g p tab x y

def secondRegs : SymRegs := (347,low s g tab x 1 1 3)::nextRegs s g p tab x y

/-- At 413: the four lanes after the first layer and what the second layer reads. -/
def midRegs : SymRegs :=
  (354,word s g y 3)::(335,word s g y 1)::(327,word s g y 2)::(308,word s g y 0)::
    (290,u (lane s g 0))::(292,place s g 0)::(295,place s g 1)::(296,u (lane s g 2))::
    (298,place s g 2)::(300,place s g 3)::(284,u (2^(s+1)-1))::(285,u (10-(s+1)))::
    exitRegs s g p

def crossRegs : SymRegs :=
  (356,turnWord s g 0 0)::(360,word s g z 0)::(364,gap s g y 0 1)::(367,powerAt s g 0 0)::
    (370,shoupAt s g 0 0)::midRegs s g p y

def crossLow : SymRegs := (372,low s g tab y 0 0 1)::crossRegs s g p y z

def lastRegs : SymRegs :=
  (379,word s g z 1)::(381,turnWord s g 0 2)::(385,word s g z 2)::(389,gap s g y 2 3)::
    (392,powerAt s g 0 2)::(395,shoupAt s g 0 2)::crossLow s g p tab y z

def lastLow : SymRegs := (397,low s g tab y 0 2 3)::lastRegs s g p tab y z

/-- At 463: the four results and their addresses. -/
def outRegs : SymRegs :=
  (404,word s g z 3)::(385,word s g z 2)::(379,word s g z 1)::(360,word s g z 0)::
    (292,place s g 0)::(295,place s g 1)::(298,place s g 2)::(300,place s g 3)::
    exitRegs s g p

end registers

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Forward

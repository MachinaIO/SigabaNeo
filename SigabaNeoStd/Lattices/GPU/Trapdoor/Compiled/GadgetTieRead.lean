import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetReadTape
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetTieReadSites
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ScalarResolveSites

/-!
# The tie words of a winning lane of `gadget_kernel` on the coin tape

A lane that wins a tied round reads three more words of the coin tape before
the exact comparison. With the cursor `k` they are attempts `k`, `k+1` and
`k+2` of the coefficient of the lane, independent of the lane offset.

The launch and the tape are those of `Read.Tape`.

## How to use

* `word t k j` is the index of tie word `j` and `value f t k j` is the
  64-bit word that the tape holds there.
* `cursorA t k` and `cursorB t k` list the three registers that a site
  reads: the cursor in register 352, respectively 2560, the coefficient in
  register 17 and the tape pointer in register 16.
* `first` runs instructions 421 to 438 from any state at instruction 421 and
  `second` runs instructions 2883 to 2901 from any state at instruction 2883.
  Both need `k+3 ≤ 896`, which the guard before the site establishes. The
  read set only has to cover the bytes of the three words.
* The final state lists the new registers in front of the old ones.
  `Tie.fetched_keep` and `Tie.fetched'_keep` show that every register
  outside 368 to 385, respectively 2577 to 2595, keeps the value listed
  before.
* `firstInput` and `secondInput` turn the final state into the facts that
  `Scalar.Resolve.gadgetA_run` and `Scalar.Resolve.gadgetB_run` need about
  it: no fault, the entry instruction and the tie arguments 8 to 10,
  respectively the constant and the tie arguments 7 to 10. The other
  arguments are registers that the sites keep.

Every step has an empty write set, so memory is unchanged.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Tie
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Entry (Params launch machine Id coeff Active degree)
open Read (Tape tapeWords attempts)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {p : Params} {f : ℕ → ℕ} {R : WriteSet} {N : Mem} {s z : Thread} {ρ : SymRegs}
  {k j : ℕ} {t : Id p}

/-- Index of tie word `j` of the lane when its cursor is `k`. -/
def word (t : Id p) (k j : ℕ) := Read.index (coeff t) k j

/-- Tie word `j` as the 64-bit word in a register. -/
def value (f : ℕ → ℕ) (t : Id p) (k j : ℕ) : UInt64 := u (f (word t k j))

theorem word_eq (t : Id p) (k j : ℕ) : word t k j = (k+j)*1024+coeff t := rfl

theorem word_lt (a : Active t) (hk : k+3 ≤ attempts) (hj : j < 3) : word t k j < tapeWords :=
  Read.index_lt (show k+j < attempts by omega) a

/-- Equal tie words belong to the same coefficient and the same attempt. -/
theorem word_inj {x y : Id p} {k' j' : ℕ} (ax : Active x) (ay : Active y)
    (h : word x k j = word y k' j') : coeff x = coeff y ∧ k+j = k'+j' :=
  Read.index_inj ax ay h

/-- The tape word fits into a register. -/
theorem value_toNat (h : Tape p f) (a : Active t) (hk : k+3 ≤ attempts) (hj : j < 3) :
    (value f t k j).toNat = f (word t k j) :=
  toNat_ofNat_lt (lt_of_lt_of_eq (h.words _ (word_lt a hk hj)).1 (by norm_num))

/-- The physical load of tie word `j`. -/
theorem readWord (h : Tape p f) (a : Active t) (hk : k+3 ≤ attempts) (hj : j < 3)
    (hr : ∀ l, p.coins.field 8 (word t k j) l → R l) :
    Load ((machine p).env t) R (machine p).init (.sp .global) 8
      (addPtr p.coins.addr (8*word t k j)).toNat (value f t k j).toNat := by
  have lt := word_lt a hk hj
  have fits : 8*word t k j+8 ≤ 8*tapeWords := by omega
  rw [value_toNat h a hk hj]
  exact Buffer.load h.source h.admit Entry.globals (.inr rfl) fits t hr (h.words _ lt)

/-! ## Instructions 421 to 438 -/

/-- Registers that the first site reads. -/
def cursorA (t : Id p) (k : ℕ) : SymRegs := operands p.coins.addr (coeff t) k

/-- Instructions 421 to 438 of a winner with cursor `k`. Registers 373, 379
and 385 then hold the three tie words. -/
theorem first (h : Tape p f) (a : Active t) (hk : k+3 ≤ attempts) (hs : Abs s 421 ρ)
    (live : Live ρ (cursorA t k))
    (hr : ∀ j < 3, ∀ l, p.coins.field 8 (word t k j) l → R l) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧
      Abs z 439 (fetched p.coins.addr (coeff t) k (value f t k) ++ ρ) :=
  read (Entry.code t) (Entry.window t) hk hs live
    fun j hj => readWord h a hk hj (hr j hj)

/-- The state after the first site has not faulted, is at the entry of the
comparison and holds its three tie arguments. -/
theorem firstInput (h : Tape p f) (a : Active t) (hk : k+3 ≤ attempts)
    (hz : Abs z 439 (fetched p.coins.addr (coeff t) k (value f t k) ++ ρ)) :
    z.fault = false ∧ z.pc = 439 ∧ ∀ j < 3,
      z.val ((machine p).env t) (Scalar.Resolve.gadgetA.pack.src (8+j)) =
        some (f (word t k j)) := by
  refine ⟨hz.1,hz.2.1,fun j hj => ?_⟩
  rw [← value_toNat h a hk hj]
  interval_cases j
  · exact hz.2.2 373 _ rfl
  · exact hz.2.2 379 _ rfl
  · exact hz.2.2 385 _ rfl

/-! ## Instructions 2883 to 2901 -/

/-- Registers that the second site reads. -/
def cursorB (t : Id p) (k : ℕ) : SymRegs := operands' p.coins.addr (coeff t) k

/-- Instructions 2883 to 2901 of a winner with cursor `k`. Register 2577
then holds the constant 16 and registers 2583, 2589 and 2595 hold the three
tie words. -/
theorem second (h : Tape p f) (a : Active t) (hk : k+3 ≤ attempts) (hs : Abs s 2883 ρ)
    (live : Live ρ (cursorB t k))
    (hr : ∀ j < 3, ∀ l, p.coins.field 8 (word t k j) l → R l) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧
      Abs z 2902 (fetched' p.coins.addr (coeff t) k (value f t k) ++ ρ) :=
  read' (Entry.code t) (Entry.window t) hk hs live
    fun j hj => readWord h a hk hj (hr j hj)

/-- The state after the second site has not faulted, is at the entry of the
comparison and holds the constant argument and its three tie arguments. -/
theorem secondInput (h : Tape p f) (a : Active t) (hk : k+3 ≤ attempts)
    (hz : Abs z 2902 (fetched' p.coins.addr (coeff t) k (value f t k) ++ ρ)) :
    z.fault = false ∧ z.pc = 2902 ∧
      z.val ((machine p).env t) (Scalar.Resolve.gadgetB.pack.src 7) = some 16 ∧ ∀ j < 3,
      z.val ((machine p).env t) (Scalar.Resolve.gadgetB.pack.src (8+j)) =
        some (f (word t k j)) := by
  refine ⟨hz.1,hz.2.1,hz.2.2 2577 16 rfl,fun j hj => ?_⟩
  rw [← value_toNat h a hk hj]
  interval_cases j
  · exact hz.2.2 2583 _ rfl
  · exact hz.2.2 2589 _ rfl
  · exact hz.2.2 2595 _ rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Tie

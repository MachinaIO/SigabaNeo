import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeGadgetDefs
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetFilter
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetIntervalModel

/-!
# The two binary64 filters of a round of `gadget_kernel`

The decoded body holds the code of a filter site twice.

* Instructions 302 to 395 filter the candidate of the lift. They read the bucket from
  register 209, the coin prefix from register 211 and the endpoint words from registers
  255 and 257. They write the outcome to register 208, which holds zero on entry, and
  the predicate of the vote of instruction 396 to register 344.
* Instructions 2759 to 2853 filter the candidate of a digit. They read the bucket from
  register 2415, the coin prefix from register 2416 and the endpoint words from
  registers 2463 and 2465. They write the outcome to register 2414, which holds zero on
  entry, and the predicate of the vote of instruction 2854 to register 2552.

On the endpoint words `Interval.ends d a b` of a distance `d < 2^128` and factors `a` and
`b` in `[1, 2^64)`, at a bucket `k ≤ 16`, the outcome is the code of the filter of the
argument `Argument.gadget d a b 16`, the real-number model of the comparison. The
predicate is 0 exactly when the filter rejects. No step writes memory, and every register
besides the outcome register and the 87 registers before the vote keeps its value.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Filter
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Lachesis.Float SigabaNeo.Lattices.GPU.Trapdoor
open SigabaNeo.Lattices.GPU.Trapdoor.Double SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst.FP
open White.Filter (Arith arith)
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Interval (ends arg)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {C : List PInstr} {ρ : SymRegs} {c : Site} {d a b k : ℕ}

/-- The filter of the lift, before the vote of instruction 396. -/
def lift : Site := ⟨302,309,309,208,209,211,255,257,258⟩

/-- The filter of a digit, before the vote of instruction 2854. Instruction 2766 clears
the outcome register again. -/
def digit : Site := ⟨2759,2767,2766,2414,2415,2416,2463,2465,2466⟩

theorem lift_code : lift.Code gadget_kernel.body := ⟨rfl,rfl,Or.inl rfl⟩

theorem digit_code : digit.Code gadget_kernel.body := ⟨rfl,rfl,Or.inr ⟨rfl,rfl⟩⟩

theorem lift_fresh : lift.Fresh := by decide

theorem digit_fresh : digit.Fresh := by decide

/-- The arithmetic path of the filter is exact on the endpoint words of a gadget
candidate. -/
theorem arith_ends (hd : d < 2^128) (ha : 0 < a ∧ a < 2^64) (hb : 0 < b ∧ b < 2^64)
    (hk : k ≤ 16) (g : ¬(k = 16 ∨ ge64 (ends d a b).1 = 1))
    (w : lt64 (ends d a b).2 ≠ 0) : Arith (ends d a b).1 (ends d a b).2 k := by
  obtain ⟨sl,sh,hle⟩ := Interval.separated d ha hb
  have pr := Interval.ends_pair hd ha hb
  exact arith pr sl sh hle (le_of_not_ge fun e => w ((guards pr.2).2.mpr e))
    (by have := fun e => g (Or.inl e); omega)

/-- A filter site on the endpoint words of a gadget candidate leaves the code of the
filter of the gadget argument, the real-number model of the comparison. The statement
has no hypothesis on the binary64 words, because the endpoint readings are separated,
ordered and in range. -/
theorem gadget (K : c.Code C) (F : c.Fresh) (hc : (P.env t).code = C)
    (hw : (P.env t).window = 0) (hd : d < 2^128) (ha : 0 < a ∧ a < 2^64)
    (hb : 0 < b ∧ b < 2^64) (hk : k ≤ 16) (q : PrefixBits) (hs : Abs s c.pc ρ)
    (live : Live ρ (c.inputs (ends d a b).1 (ends d a b).2 k q.val)) :
    Runs P t R M N c s ρ c.next (c.outcome (code ((arg d a b).data.test k q))) := by
  rw [← Interval.test_gadget hd ha hb hk q]
  exact run K F hc hw (Interval.ends_lt d a b).1 (Interval.ends_lt d a b).2
    (hk.trans_lt (by decide)) q (arith_ends hd ha hb hk) hs live

/-- Instructions 302 to 395 of the compiled gadget_kernel. Register 208 ends with the
code of the filter of the gadget argument and register 344 with the predicate of the
vote of instruction 396. -/
theorem lift_filter (hc : (P.env t).code = gadget_kernel.body) (hw : (P.env t).window = 0)
    (hd : d < 2^128) (ha : 0 < a ∧ a < 2^64) (hb : 0 < b ∧ b < 2^64) (hk : k ≤ 16)
    (q : PrefixBits) (hs : Abs s 302 ρ)
    (live : Live ρ [(208,u 0),(209,u k),(211,u q.val),(255,u (ends d a b).1),
      (257,u (ends d a b).2)]) :
    ∃ z σ, Lane P t R M N s z blank ∧ Abs z 396 σ ∧
      Live σ [(344,u (if (arg d a b).data.test k q = some false then 0 else 1)),
        (208,u (code ((arg d a b).data.test k q)))] ∧
      ∀ r, r ≠ 208 → r < 258 ∨ 344 < r → look σ r = look ρ r := by
  rw [← code_vote]
  exact gadget lift_code lift_fresh hc hw hd ha hb hk q hs live

/-- Instructions 2759 to 2853 of the compiled gadget_kernel. Register 2414 ends with the
code of the filter of the gadget argument and register 2552 with the predicate of the
vote of instruction 2854. -/
theorem digit_filter (hc : (P.env t).code = gadget_kernel.body) (hw : (P.env t).window = 0)
    (hd : d < 2^128) (ha : 0 < a ∧ a < 2^64) (hb : 0 < b ∧ b < 2^64) (hk : k ≤ 16)
    (q : PrefixBits) (hs : Abs s 2759 ρ)
    (live : Live ρ [(2414,u 0),(2415,u k),(2416,u q.val),(2463,u (ends d a b).1),
      (2465,u (ends d a b).2)]) :
    ∃ z σ, Lane P t R M N s z blank ∧ Abs z 2854 σ ∧
      Live σ [(2552,u (if (arg d a b).data.test k q = some false then 0 else 1)),
        (2414,u (code ((arg d a b).data.test k q)))] ∧
      ∀ r, r ≠ 2414 → r < 2466 ∨ 2552 < r → look σ r = look ρ r := by
  rw [← code_vote]
  exact gadget digit_code digit_fresh hc hw hd ha hb hk q hs live

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Filter

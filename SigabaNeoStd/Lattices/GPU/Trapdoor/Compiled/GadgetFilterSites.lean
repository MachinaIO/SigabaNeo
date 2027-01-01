import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetKernel
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetFilter
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetIntervalModel

/-!
# Filtering the endpoints before the vote

All draws reach the same instruction. The exact comparison is requested
only when the filter cannot decide from the prefix of the first word.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Filter
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Lachesis.Float SigabaNeo.Lattices.GPU.Trapdoor
open SigabaNeo.Lattices.GPU.Trapdoor.Double SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst.FP
open White.Filter (Arith arith)
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Interval (ends arg)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {C : List PInstr} {ρ : SymRegs} {c : Site} {d a b k g : ℕ}

def site : Site := ⟨410,418,417,307,294,293,348,350,351⟩

theorem site_code (base w : ℕ) : site.Code (kernel base w).body := ⟨rfl,rfl,Or.inr ⟨rfl,rfl⟩⟩

theorem site_fresh : site.Fresh := by decide

/-- The arithmetic path of the filter is exact on the endpoint words of a gadget
candidate. -/
theorem arith_ends (hg : g ≤ 34) (hd : d < 2^128) (ha : 0 < a ∧ a < 2^63) (hb : 0 < b ∧ b < 2^63)
    (hk : k ≤ 16) (gate : ¬(k = 16 ∨ ge64 (ends d a b g).1 = 1))
    (w : lt64 (ends d a b g).2 ≠ 0) : Arith (ends d a b g).1 (ends d a b g).2 k := by
  obtain ⟨sl,sh,hle⟩ := Interval.separated hg d ha hb
  have pr := Interval.ends_pair hg hd ⟨ha.1,by omega⟩ ⟨hb.1,by omega⟩
  exact arith pr sl sh hle (le_of_not_ge fun e => w ((guards pr.2).2.mpr e))
    (by have := fun e => gate (Or.inl e); omega)

/-- A filter site on the endpoint words of a gadget candidate leaves the code of the
filter of the gadget argument, the real-number model of the comparison. The statement
has no hypothesis on the binary64 words, because the endpoint readings are separated,
ordered and in range. -/
theorem gadget (K : c.Code C) (F : c.Fresh) (hc : (P.env t).code = C)
    (hw : (P.env t).window = 0) (hg : g ≤ 34) (hd : d < 2^128) (ha : 0 < a ∧ a < 2^63)
    (hb : 0 < b ∧ b < 2^63) (hk : k ≤ 16) (q : PrefixBits) (hs : Abs s c.pc ρ)
    (live : Live ρ (c.inputs (ends d a b g).1 (ends d a b g).2 k q.val)) :
    Runs P t R M N c s ρ c.next (c.outcome (code ((arg d a b g).data.test k q))) := by
  rw [← Interval.test_gadget hg hd ha hb hk q]
  exact run K F hc hw (Interval.ends_lt d a b g).1 (Interval.ends_lt d a b g).2
    (hk.trans_lt (by decide)) q (arith_ends hg hd ha hb hk) hs live

theorem evaluate {base w : ℕ} (hc : (P.env t).code = (kernel base w).body) (hw : (P.env t).window = 0)
    (hg : g ≤ 34) (hd : d < 2^128) (ha : 0 < a ∧ a < 2^63) (hb : 0 < b ∧ b < 2^63) (hk : k ≤ 16)
    (q : PrefixBits) (hs : Abs s 410 ρ)
    (live : Live ρ [(307,u 0),(294,u k),(293,u q.val),(348,u (ends d a b g).1),
      (350,u (ends d a b g).2)]) :
    ∃ z σ, Lane P t R M N s z blank ∧ Abs z 505 σ ∧
      Live σ [(437,u (if (arg d a b g).data.test k q = some false then 0 else 1)),
        (307,u (code ((arg d a b g).data.test k q)))] ∧
      ∀ r, r ≠ 307 → r < 351 ∨ 437 < r → look σ r = look ρ r := by
  rw [← code_vote]
  exact gadget (site_code base w) site_fresh hc hw hg hd ha hb hk q hs live

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Filter

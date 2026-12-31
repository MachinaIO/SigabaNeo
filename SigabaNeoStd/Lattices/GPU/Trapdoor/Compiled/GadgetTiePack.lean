import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetProbe
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetTieRead
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetLiftResult
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ScalarResolveSites

/-!
# The packed arguments of the exact comparison of `gadget_kernel`

A lane that wins a tied round enters the exact comparison with the registers
of its candidate block and the three tie words that `Tie.first` or
`Tie.second` loaded. Together they are the eleven arguments
`Trial.params q r w` of the scalar script, where `w` holds the three words
after the cursor of the coefficient.

## How to use

* `offerA q r` and `offerB q r` list the registers that the candidate block
  leaves for the comparison: the value, the bucket, the prefix and the two
  halves of the distance, and at the second site also the two factors of the
  denominator. The first site passes its factors as the constants
  `normAt 2 30` and `1`.
* `tieWords f t k` is the triple `w`. `tieWords_val` identifies its entries
  with the tape words of `Tie.word`.
* `firstArguments` and `secondArguments` give all eleven inputs of
  `Scalar.Resolve.gadgetA_run` and `Scalar.Resolve.gadgetB_run` in the final
  state of `Tie.first` and `Tie.second`.
* `firstRun` and `secondRun` run the comparison from that state. The second
  site also copies the advanced cursor from register 2574 to register 193.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Tie
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Entry (Params launch machine Id coeff Active degree)
open Read (tapeWords attempts)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open SigabaNeo.Lattices.Trapdoor.MP12 Stream Geometric
open White.Candidate (bucketOf prefixOf)
open White.Offer (lead)
open Scalar
open Choice (FiniteLane)

variable {p : Params} {t : Id p} {f : Compiled.Tape} {R : Loc → Prop} {M : Mem} {z : Thread}
  {ρ : SymRegs} {k : ℕ} {q : Trial.Params} {r : Word64}

/-- The three words after cursor `k` of the coefficient of the lane. -/
def tieWords (f : Compiled.Tape) (t : Id p) (k : ℕ) : Words64 3 :=
  (Sampling.cursor (Column.words f (coeff t)) k).take 3

/-- The triple holds the tape words that the tie site loads. -/
theorem tieWords_val (hk : k+3 ≤ attempts) (j : Fin 3) :
    (tieWords f t k j).val = (f (word t k j.val)).val := by
  have lt : k+j.val < attempts := by have := j.isLt; omega
  change (Column.words f (coeff t) (k+j.val)).val = _
  unfold Column.words
  rw [ite_eq_left lt]
  rfl

/-- Registers of the candidate block that the first comparison reads. -/
def offerA (q : Trial.Params) (r : Word64) : SymRegs :=
  [(210,u (ofInt 64 (Trial.value q r))),(209,u (bucketOf r.val)),(211,u (lead r.val).val),
    (242,u (Trial.distance q r % 2^64)),(243,u (Trial.distance q r / 2^64))]

/-- Registers of the candidate block that the second comparison reads. -/
def offerB (q : Trial.Params) (r : Word64) : SymRegs :=
  [(2402,u (ofInt 64 (Trial.value q r))),(2415,u (bucketOf r.val)),(2416,u (lead r.val).val),
    (2450,u (Trial.distance q r % 2^64)),(2451,u (Trial.distance q r / 2^64)),
    (2256,u q.a),(2260,u q.b)]

private theorem held {n pc v : ℕ} {σ : SymRegs} {e : Env Reg Loc} (hz : Abs z pc σ)
    (hl : look σ n = some (u v)) (lt : v < 2^64) : z.val e (.reg n) = some v :=
  (hz.2.2 n _ hl).trans (congrArg some (toNat_ofNat_lt lt))

private theorem value_lt (x : ℤ) : ofInt 64 x < 2^64 := by
  unfold ofInt
  omega

private theorem bucket_lt (r : Word64) : bucketOf r.val < 2^64 :=
  (White.Candidate.bucketOf_le _).trans_lt (by decide)

private theorem lead_lt (r : Word64) : (lead r.val).val < 2^64 :=
  (lead r.val).isLt.trans (by decide)

private theorem lead_eq (hp : Trial.Valid q) (tie : Trial.verdict q r = none) :
    (lead r.val).val = r.val/2^38 :=
  (White.Offer.lead_val r.isLt).trans (hp.prefix_eq tie)

private theorem high_lt (hp : Trial.Valid q) (r : Word64) : Trial.distance q r / 2^64 < 2^64 := by
  rw [Nat.div_lt_iff_lt_mul (by decide)]
  exact hp.distance_lt r

/-- The eleven arguments of the first comparison after `Tie.first`. -/
theorem firstArguments (h : Read.Tape p (fun j => (f j).val)) (a : Active t) (hk : k+3 ≤ attempts)
    (hp : Trial.Valid q) (tie : Trial.verdict q r = none)
    (qa : q.a = normAt 2 30) (qb : q.b = 1)
    (hz : Abs z 439 (fetched p.coins.addr (coeff t) k
      (value (fun j => (f j).val) t k) ++ ρ))
    (live : Live ρ (offerA q r)) :
    ∀ i < 11, z.val ((machine p).env t) (Resolve.gadgetA.pack.src i) =
      some (Trial.params q r (tieWords f t k) i) := by
  have tape := (firstInput h a hk hz).2.2
  have old : ∀ n v, n < 368 → look (offerA q r) n = some (u v) → v < 2^64 →
      z.val ((machine p).env t) (.reg n) = some v := fun n v hn hl lt =>
    held hz ((fetched_keep (.inl hn)).trans (live.sub n _ hl)) lt
  intro i hi
  interval_cases i
  · exact old 210 _ (by decide) rfl (value_lt _)
  · exact old 209 _ (by decide) rfl (bucket_lt r)
  · exact (old 211 _ (by decide) rfl (lead_lt r)).trans (congrArg some (lead_eq hp tie))
  · exact old 242 _ (by decide) rfl (Nat.mod_lt _ (by decide))
  · exact old 243 _ (by decide) rfl (high_lt hp r)
  · exact congrArg some (Reciprocal.liftNorm_eq.symm.trans qa.symm)
  · exact congrArg some qb.symm
  · rfl
  · exact (tape 0 (by decide)).trans (congrArg some (tieWords_val hk 0).symm)
  · exact (tape 1 (by decide)).trans (congrArg some (tieWords_val hk 1).symm)
  · exact (tape 2 (by decide)).trans (congrArg some (tieWords_val hk 2).symm)

/-- The eleven arguments of the second comparison after `Tie.second`. -/
theorem secondArguments (h : Read.Tape p (fun j => (f j).val)) (a : Active t)
    (hk : k+3 ≤ attempts) (hp : Trial.Valid q) (tie : Trial.verdict q r = none)
    (hz : Abs z 2902 (fetched' p.coins.addr (coeff t) k
      (value (fun j => (f j).val) t k) ++ ρ))
    (live : Live ρ (offerB q r)) :
    ∀ i < 11, z.val ((machine p).env t) (Resolve.gadgetB.pack.src i) =
      some (Trial.params q r (tieWords f t k) i) := by
  have input := (secondInput h a hk hz).2.2
  have tape := input.2
  have old : ∀ n v, n < 2577 → look (offerB q r) n = some (u v) → v < 2^64 →
      z.val ((machine p).env t) (.reg n) = some v := fun n v hn hl lt =>
    held hz ((fetched'_keep (.inl hn)).trans (live.sub n _ hl)) lt
  intro i hi
  interval_cases i
  · exact old 2402 _ (by decide) rfl (value_lt _)
  · exact old 2415 _ (by decide) rfl (bucket_lt r)
  · exact (old 2416 _ (by decide) rfl (lead_lt r)).trans (congrArg some (lead_eq hp tie))
  · exact old 2450 _ (by decide) rfl (Nat.mod_lt _ (by decide))
  · exact old 2451 _ (by decide) rfl (high_lt hp r)
  · exact old 2256 _ (by decide) rfl hp.first.2
  · exact old 2260 _ (by decide) rfl hp.second.2
  · exact input.1
  · exact (tape 0 (by decide)).trans (congrArg some (tieWords_val hk 0).symm)
  · exact (tape 1 (by decide)).trans (congrArg some (tieWords_val hk 1).symm)
  · exact (tape 2 (by decide)).trans (congrArg some (tieWords_val hk 2).symm)

/-- The first exact comparison from the final state of `Tie.first`. -/
theorem firstRun (h : Read.Tape p (fun j => (f j).val)) (a : Active t) (hk : k+3 ≤ attempts)
    (hp : Trial.Valid q) (tie : Trial.verdict q r = none)
    (qa : q.a = normAt 2 30) (qb : q.b = 1)
    (hz : Abs z 439 (fetched p.coins.addr (coeff t) k
      (value (fun j => (f j).val) t k) ++ ρ))
    (live : Live ρ (offerA q r))
    (read : ∀ l, Depot.whole Resolve.gadgetA.f t l → R l) :
    FiniteLane (machine p) t R M
      (Resolve.after Resolve.gadgetA.f t (Trial.params q r (tieWords f t k)) M) z
      (fun y => Resolve.Shuffle Flag.gadgetShuffleA
        (Resolve.accept (Trial.params q r (tieWords f t k))) z y 362)
      (Depot.whole Resolve.gadgetA.f t) :=
  Resolve.gadgetA_run (hp.bounds tie) hz.1 hz.2.1
    (firstArguments h a hk hp tie qa qb hz live) read

/-- The second exact comparison from the final state of `Tie.second`. It
also copies the advanced cursor `k+3` from register 2574 to register 193. -/
theorem secondRun (h : Read.Tape p (fun j => (f j).val)) (a : Active t) (hk : k+3 ≤ attempts)
    (hp : Trial.Valid q) (tie : Trial.verdict q r = none)
    (hz : Abs z 2902 (fetched' p.coins.addr (coeff t) k
      (value (fun j => (f j).val) t k) ++ ρ))
    (live : Live ρ (offerB q r)) (side : look ρ 2574 = some (u (k+3)))
    (read : ∀ l, Depot.whole Resolve.gadgetB.f t l → R l) :
    FiniteLane (machine p) t R M
      (Resolve.after Resolve.gadgetB.f t (Trial.params q r (tieWords f t k)) M) z
      (fun y => Resolve.Shuffle Flag.gadgetShuffleB
        (Resolve.accept (Trial.params q r (tieWords f t k))) z y 2570 ∧
        y.regs 193 = some (k+3))
      (Depot.whole Resolve.gadgetB.f t) :=
  Resolve.gadgetB_run
    (held (e := (machine p).env t) hz ((fetched'_keep (.inl (by decide))).trans side)
      (lt_of_le_of_lt hk (by decide)))
    (hp.bounds tie) hz.1 hz.2.1 (secondArguments h a hk hp tie hz live) read

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Tie

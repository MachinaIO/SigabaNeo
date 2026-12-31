import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetTrial
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetIntervalDigit
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetIntervalLift
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetFilterSites

/-!
# The screen of a proposal of `gadget_kernel`

A screen converts the distance of a candidate into the two endpoint words and filters the
candidate on them.

* Instructions 288 to 395 screen the candidate of the lift. They read the distance from
  registers 242 and 243, the reciprocal pair from registers 177 and 185, the bucket from
  register 209 and the coin prefix from register 211. They write the outcome to register
  208, which holds zero on entry, and the predicate of the vote of instruction 396 to
  register 344.
* Instructions 2745 to 2853 screen the candidate of a digit. They read the distance from
  registers 2450 and 2451, the reciprocal pair from registers 2398 and 2392, the bucket
  from register 2415 and the coin prefix from register 2416. They write the outcome to
  register 2414, which holds zero on entry, and the predicate of the vote of instruction
  2854 to register 2552.

The outcome is the code of `Trial.verdict`. The sentinel bucket 16 of a missing candidate
needs no separate case: the filter accepts every bucket up to 16 and `Trial.Valid.sentinel`
names its verdict. No step writes memory, and every register below the first one that the
screen writes keeps its value, besides the outcome register.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Screen
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst.FP (code)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {ρ : SymRegs}

/-- A register differs from another one that lies above it. -/
theorem beq_above {a r : ℕ} (h : r < a) : Nat.beq a r = false := by
  cases e : Nat.beq a r
  · rfl
  · have := Nat.eq_of_beq_eq_true e
    omega

/-- Two registers in front of a list hide nothing below them. -/
theorem look_below {a b r : ℕ} {x y : UInt64} (ha : r < a) (hb : r < b) :
    look ((a,x)::(b,y)::ρ) r = look ρ r := by
  rw [look,beq_above ha,look,beq_above hb]
  rfl

/-- Instructions 288 to 395 of the compiled gadget_kernel. Register 208 ends with the
code of the verdict on the candidate of the lift and register 344 with the predicate of
the vote of instruction 396. -/
theorem lift (hc : (P.env t).code = gadget_kernel.body) (hw : (P.env t).window = 0)
    (p : Trial.Params) (hp : Trial.Valid p) (r : Word64) (hs : Abs s 288 ρ)
    (hρ : ∀ a ∈ ρ, a.1 < 244)
    (low : look ρ 242 = some (u (Trial.distance p r % 2^64)))
    (high : look ρ 243 = some (u (Trial.distance p r / 2^64)))
    (zero : look ρ 208 = some (u 0))
    (bucket : look ρ 209 = some (u (White.Candidate.bucketOf r.val)))
    (coin : look ρ 211 = some (u (White.Offer.lead r.val).val))
    (lower : look ρ 177 = some (u (Reciprocal.pair p.a p.b).1))
    (upper : look ρ 185 = some (u (Reciprocal.pair p.a p.b).2)) :
    ∃ z σ, Lane P t R M N s z blank ∧ Abs z 396 σ ∧
      Live σ [(344,u (if Trial.verdict p r = some false then 0 else 1)),
        (208,u (code (Trial.verdict p r)))] ∧
      ∀ x, x ≠ 208 → x < 244 → look σ x = look ρ x := by
  have hd := hp.distance_lt r
  obtain ⟨y,l,hy⟩ := Interval.lift (R := R) (M := M) (N := N) hc Interval.lift_code hw hd
    hp.first hp.second (fun x hx => Or.inl (hρ x hx)) high low lower upper hs
  have below : ∀ x, x < 244 → look (Interval.liftEnds (Trial.distance p r) p.a p.b ρ) x =
      look ρ x := fun x hx => look_below (by omega) (by omega)
  obtain ⟨z,σ,k,hz,live,keep⟩ := Filter.lift_filter (R := R) (M := M) (N := N) hc hw hd
    hp.first hp.second (White.Candidate.bucketOf_le r.val) (White.Offer.lead r.val) hy
    ⟨(below 208 (by decide)).trans zero,(below 209 (by decide)).trans bucket,
      (below 211 (by decide)).trans coin,rfl,rfl,trivial⟩
  exact ⟨z,σ,l.before k,hz,live,fun x n hx =>
    (keep x n (Or.inl (by omega))).trans (below x hx)⟩

/-- Instructions 2745 to 2853 of the compiled gadget_kernel. Register 2414 ends with the
code of the verdict on the candidate of a digit and register 2552 with the predicate of
the vote of instruction 2854. -/
theorem digit (hc : (P.env t).code = gadget_kernel.body) (hw : (P.env t).window = 0)
    (p : Trial.Params) (hp : Trial.Valid p) (r : Word64) (hs : Abs s 2745 ρ)
    (hρ : ∀ a ∈ ρ, a.1 < 2452)
    (low : look ρ 2450 = some (u (Trial.distance p r % 2^64)))
    (high : look ρ 2451 = some (u (Trial.distance p r / 2^64)))
    (zero : look ρ 2414 = some (u 0))
    (bucket : look ρ 2415 = some (u (White.Candidate.bucketOf r.val)))
    (coin : look ρ 2416 = some (u (White.Offer.lead r.val).val))
    (lower : look ρ 2398 = some (u (Reciprocal.pair p.a p.b).1))
    (upper : look ρ 2392 = some (u (Reciprocal.pair p.a p.b).2)) :
    ∃ z σ, Lane P t R M N s z blank ∧ Abs z 2854 σ ∧
      Live σ [(2552,u (if Trial.verdict p r = some false then 0 else 1)),
        (2414,u (code (Trial.verdict p r)))] ∧
      ∀ x, x ≠ 2414 → x < 2452 → look σ x = look ρ x := by
  have hd := hp.distance_lt r
  obtain ⟨y,l,hy⟩ := Interval.digit (R := R) (M := M) (N := N) hc Interval.digit_code hw hd
    hp.first hp.second (fun x hx => Or.inl (hρ x hx)) high low lower upper hs
  have below : ∀ x, x < 2452 → look (Interval.digitEnds (Trial.distance p r) p.a p.b ρ) x =
      look ρ x := fun x hx => look_below (by omega) (by omega)
  obtain ⟨z,σ,k,hz,live,keep⟩ := Filter.digit_filter (R := R) (M := M) (N := N) hc hw hd
    hp.first hp.second (White.Candidate.bucketOf_le r.val) (White.Offer.lead r.val) hy
    ⟨(below 2414 (by decide)).trans zero,(below 2415 (by decide)).trans bucket,
      (below 2416 (by decide)).trans coin,rfl,rfl,trivial⟩
  exact ⟨z,σ,l.before k,hz,live,fun x n hx =>
    (keep x n (Or.inl (by omega))).trans (below x hx)⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Screen

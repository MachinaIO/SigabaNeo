import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ScalarSample
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteOffer
import SigabaNeoStd.Lattices.GPU.Trapdoor.Warp

/-!
# Agreement of the white proposal and the conditional three-word request
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Trial
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open SigabaNeo.Lattices.Trapdoor.MP12 Stream
open Candidate (bucketOf valueOf prefixOf)
open Offer (verdict)
open Scalar
open Geometric (Source whiteHalf)
set_option exponentiation.threshold 512

/-- The arguments of the exact comparison. The denominator is `1 * 1 * S^2`
with `S = 2^(22+sh)`. -/
def params (sh : ℕ) (e r : Word64) (u : Words64 3) : ℕ → ℕ :=
  Sample.pack (Lachesis.ofInt 64 (valueOf sh e.val r.val)) (bucketOf r.val)
    (Offer.distance sh e.val r.val) 1 1 (2^(22+sh)) r u

noncomputable def accepted (sh : ℕ) (e r : Word64) (u : Words64 3) : Bool :=
  (verdict sh e.val r.val).getD (Resolve.accept (params sh e r u))

noncomputable def output (sh : ℕ) (e r : Word64) (u : Words64 3) : Option ℤ :=
  if accepted sh e r u then some (valueOf sh e.val r.val) else none

/-- The request of a proposal with first word `r` and second word `e`. -/
noncomputable def ask (sh : ℕ) (e r : Word64) : Request :=
  match verdict sh e.val r.val with
  | some ok => .now (if ok then some (valueOf sh e.val r.val) else none)
  | none => .tie (output sh e r)

variable {sh : ℕ} {e r : Word64} {u : Words64 3}

theorem near (hs : sh ≤ 30) (tie : verdict sh e.val r.val = none) : bucketOf r.val < 16 := by
  have le := Candidate.bucketOf_le r.val
  exact lt_of_le_of_ne le fun far =>
    by have h := tie.symm.trans (Offer.sentinel hs far).2.2; cases h

theorem width_lt (hs : sh ≤ 30) : 2^(22+sh) < 2^64 :=
  Nat.pow_lt_pow_right (by decide) (by omega)

theorem bounds (hs : sh ≤ 30) (tie : verdict sh e.val r.val = none) :
    Resolve.Bounds (params sh e r u) :=
  Sample.bounds (near hs tie) ((Offer.distance_lt hs _ _).trans (by decide))
    (by decide) (by decide) (width_lt hs) (by
      rw [Nat.one_mul,← pow_add]
      exact Nat.pow_lt_pow_right (by decide) (by omega))

theorem prefix_eq (hs : sh ≤ 30) (tie : verdict sh e.val r.val = none) :
    prefixOf 0 r.val = r.val/2^38 := by
  have n := near hs tie
  unfold prefixOf
  cases eb : bucket (Candidate.bitsOf r.val) with
  | none => exact (n.ne (Candidate.bucketOf_sentinel.mpr eb)).elim
  | some => rfl

theorem ask_result (sh : ℕ) (e r : Word64) (u : Words64 3) :
    (ask sh e r).result u = (output sh e r u,(verdict sh e.val r.val).isNone) := by
  unfold ask output accepted
  cases verdict sh e.val r.val <;> rfl

variable {k : ℕ} (hk : 2 ≤ k) (hs : sh ≤ 30) (half : whiteHalf k = 2^(21+sh))

include hs in
private theorem exactBit [NeZero (whiteHalf k)] (e r : Word64) (u : Words64 3) :
    Resolve.accept (params sh e r u) =
    decide ((decode (whiteHalf k) (r,e,triple u)).2.2.2.val <
        Geometric.resolve (Filter.arg sh (Offer.distance sh e.val r.val)) (bucketOf r.val)) :=
    Sample.accept e ((Offer.distance_lt hs _ _).trans (by decide))
      (by decide) (by decide) (width_lt hs) rfl (by rw [Nat.one_mul]; rfl)

include hs half in
private theorem fields (e r : Word64) (u : Words64 3)
    (x : Geometric.Head (whiteHalf k)) (c : ComparisonCoin)
    (bk : bucketOf r.val = (bucket x.1).elim 16 (·.val))
    (vl : valueOf sh e.val r.val = (bucket x.1).elim 0
      (fun i => candidate 0 (whiteHalf k) i x.2.1 x.2.2))
    (pf : prefixOf 0 r.val = (bucket x.1).elim 0 (fun _ => (highBits c).val))
    (cmp : Resolve.accept (params sh e r u) =
      decide (c.val < Geometric.resolve (Filter.arg sh (Offer.distance sh e.val r.val))
        (bucketOf r.val))) :
    Geometric.flagged (Source.white k) x c = (ask sh e r).result u := by
  rw [ask_result,output,accepted,cmp]
  unfold Geometric.flagged
  cases eb : bucket x.1 with
  | none =>
    rw [eb] at bk
    rw [(Offer.sentinel hs (show bucketOf r.val = 16 from bk)).2.2]
    rfl
  | some i =>
    rw [eb] at bk vl pf
    simp only [Option.elim] at bk vl pf
    have ld : Offer.lead r.val = highBits c :=
      Fin.ext ((Offer.lead_val r.isLt).trans pf)
    simp only [Int.floor_zero,Geometric.Source.data,← vl,← bk,← ld,Offer.source_arg half]
    rfl

include hk hs half in
theorem read [NeZero (whiteHalf k)] (e r : Word64) (u : Words64 3) :
    Double.PTX.read (Source.white k) (r,e,triple u) = (ask sh e r).result u := by
  obtain ⟨bk,vl,pf⟩ := Candidate.white_decoded r e
    (triple u).1 (triple u).2.1 (triple u).2.2 half 0
  rw [Double.PTX.read_eq (Double.PTX.white_supported hk)]
  exact fields hs half e r u _ _ bk vl pf (exactBit (k := k) hs e r u)

include hs half in
/-- The reader of the shared tape model issues the request of the two
proposal words. A radix with one proposal word has shift zero, where the
second word is not read. -/
theorem slot (v : Words64 (Geometric.stepWords (whiteHalf k))) :
    (Geometric.whiteSlot hk).read v =
      ask sh (Geometric.extraWord v) (Geometric.firstWord v) := by
  let := (Geometric.white_scale hk).ne
  change Geometric.request (Source.white k) v = _
  unfold Geometric.request
  simp only [read hk hs half]
  cases ask sh (Geometric.extraWord v) (Geometric.firstWord v) <;> rfl

/-- At shift zero the request does not depend on the second word. -/
theorem ask_single (e e' r : Word64) : ask 0 e r = ask 0 e' r := rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Trial

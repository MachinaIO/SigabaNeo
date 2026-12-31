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

def params (r : Word64) (u : Words64 3) : ℕ → ℕ :=
  Sample.pack (Lachesis.ofInt 64 (valueOf r.val)) (bucketOf r.val)
    (Offer.distance r.val) 1 1 (2^22) r u

noncomputable def accepted (r : Word64) (u : Words64 3) : Bool :=
  (verdict r.val).getD (Resolve.accept (params r u))

noncomputable def output (r : Word64) (u : Words64 3) : Option ℤ :=
  if accepted r u then some (valueOf r.val) else none

noncomputable def ask (r : Word64) : Request :=
  match verdict r.val with
  | some ok => .now (if ok then some (valueOf r.val) else none)
  | none => .tie (output r)

variable {r : Word64} {u : Words64 3}

theorem near (tie : verdict r.val = none) : bucketOf r.val < 16 := by
  have le := Candidate.bucketOf_le r.val
  exact lt_of_le_of_ne le fun e =>
    by have h := tie.symm.trans (Offer.sentinel e).2.2; cases h

theorem bounds (tie : verdict r.val = none) : Resolve.Bounds (params r u) :=
  Sample.bounds (near tie) ((Offer.distance_lt _).trans (by decide))
    (by decide) (by decide) (by decide) (by decide)

theorem prefix_eq (tie : verdict r.val = none) : prefixOf 0 r.val = r.val/2^38 := by
  have n := near tie
  unfold prefixOf
  cases e : bucket (Candidate.bitsOf r.val) with
  | none => exact (n.ne (Candidate.bucketOf_sentinel.mpr e)).elim
  | some => rfl

theorem ask_result (r : Word64) (u : Words64 3) :
    (ask r).result u = (output r u,(verdict r.val).isNone) := by
  unfold ask output accepted
  cases verdict r.val <;> rfl

variable {k : ℕ} (hk : 2 ≤ k) (half : whiteHalf k = 2^21)

private theorem exactBit [NeZero (whiteHalf k)] (r extra : Word64) (u : Words64 3) :
    Resolve.accept (params r u) =
    decide ((decode (whiteHalf k) (r,extra,triple u)).2.2.2.val <
        Geometric.resolve (Filter.arg (Offer.distance r.val)) (bucketOf r.val)) :=
    Sample.accept extra ((Offer.distance_lt _).trans (by decide))
      (by decide) (by decide) (by decide) rfl rfl

include half in
private theorem fields (r : Word64) (u : Words64 3)
    (x : Geometric.Head (whiteHalf k)) (c : ComparisonCoin)
    (bk : bucketOf r.val = (bucket x.1).elim 16 (·.val))
    (vl : valueOf r.val = (bucket x.1).elim 0
      (fun i => candidate 0 (whiteHalf k) i x.2.1 x.2.2))
    (pf : prefixOf 0 r.val = (bucket x.1).elim 0 (fun _ => (highBits c).val))
    (cmp : Resolve.accept (params r u) =
      decide (c.val < Geometric.resolve (Filter.arg (Offer.distance r.val)) (bucketOf r.val))) :
    Geometric.flagged (Source.white k) x c = (ask r).result u := by
  rw [ask_result,output,accepted,cmp]
  unfold Geometric.flagged
  cases e : bucket x.1 with
  | none =>
    rw [e] at bk
    rw [(Offer.sentinel (show bucketOf r.val = 16 from bk)).2.2]
    rfl
  | some i =>
    rw [e] at bk vl pf
    simp only [Option.elim] at bk vl pf
    have ld : Offer.lead r.val = highBits c :=
      Fin.ext ((Offer.lead_val r.isLt).trans pf)
    simp only [Int.floor_zero,Geometric.Source.data,← vl,← bk,← ld,Offer.source_arg half]
    rfl

include hk half in
theorem read [NeZero (whiteHalf k)] (r extra : Word64) (u : Words64 3) :
    Double.PTX.read (Source.white k) (r,extra,triple u) = (ask r).result u := by
  obtain ⟨bk,vl,pf⟩ := Candidate.white_decoded r extra
    (triple u).1 (triple u).2.1 (triple u).2.2 half 0
  rw [Double.PTX.read_eq (Double.PTX.white_supported hk)]
  exact fields half r u _ _ bk vl pf (exactBit (k := k) r extra u)

include half in
theorem slot (v : Words64 (Geometric.stepWords (whiteHalf k))) :
    (Geometric.whiteSlot hk).read v = ask (Geometric.firstWord v) := by
  let := (Geometric.white_scale hk).ne
  change Geometric.request (Source.white k) v = _
  unfold Geometric.request
  simp only [read hk half]
  cases ask (Geometric.firstWord v) <;> rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Trial

import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetTrial
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetTrace

/-!
# The word test and its optional three-word request

The fast path consumes a single word. Its high bits also form the
prefix used by the exact test. The zero word loaded by an out-of-range
lane has no bucket and always casts a negative vote.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Trial
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open SigabaNeo.Lattices.Trapdoor.MP12 Stream Geometric
open White.Candidate (bucketOf prefixOf)
open White.Offer (lead)
open Scalar

set_option exponentiation.threshold 512


open Sum.DecisionFirst.FP (code)

variable {p : Params} {r : Word64} {s c : ℝ} {h : ℕ} {f : Source s c h}

def exactResult (p : Params) (r : Word64) (u : Words64 3) : Option ℤ :=
  if Resolve.accept (params p r u) then some (value p r) else none

noncomputable def ask (p : Params) (r : Word64) : Request :=
  match verdict p r with
  | some ok => .now (if ok then some (value p r) else none)
  | none => .tie (exactResult p r)

theorem vote (p : Params) (r : Word64) :
    Lanes.active (ask p r) = decide (code (verdict p r) ≠ 0) := by
  unfold ask
  cases verdict p r with
  | some b => cases b <;> rfl
  | none => rfl

theorem Valid.zero (m : Valid p) : ask p 0 = .now none := by
  have far : bucketOf (0 : Word64).val = 16 := by decide
  rw [ask,m.sentinel far]
  rfl

theorem Valid.prefix_eq (m : Valid p) (tie : verdict p r = none) :
    prefixOf 0 r.val = r.val/2^38 := by
  have lt := m.near tie
  unfold White.Candidate.prefixOf
  cases e : bucket (White.Candidate.bitsOf r.val) with
  | none => exact (lt.ne (White.Candidate.bucketOf_sentinel.mpr e)).elim
  | some => rfl

private theorem result (d : Option Bool) (v : ℤ) (g : Words64 3 → Option ℤ)
    (u : Words64 3) (b : Bool) (e : g u = if b then some v else none) :
    (match d with
      | some ok => Request.now (if ok then some v else none)
      | none => Request.tie g).result u =
      (if d.getD b then some v else none,d.isNone) := by
  cases d with
  | none => exact Prod.ext e rfl
  | some ok => rfl

private theorem ask_result (p : Params) (r : Word64) (u : Words64 3) :
    (ask p r).result u = (if (verdict p r).getD (Resolve.accept (params p r u))
      then some (value p r) else none,(verdict p r).isNone) := by
  exact result (verdict p r) (value p r) (exactResult p r) u
    (Resolve.accept (params p r u)) rfl

private theorem Matches.fields (m : Matches p f) (r : Word64) (u : Words64 3)
    (x : Geometric.Head h) (coin : ComparisonCoin)
    (bk : bucketOf r.val = (bucket x.1).elim 16 (·.val))
    (vl : Candidate.pointOf p.k (center p) r.val =
      (bucket x.1).map (fun i => candidate (center p) h i x.2.1 x.2.2))
    (pf : prefixOf 0 r.val = (bucket x.1).elim 0 (fun _ => (highBits coin).val))
    (cmp : Resolve.accept (params p r u) =
      decide (coin.val < Geometric.resolve (arg p r) (bucketOf r.val))) :
    Geometric.flagged f x coin = (ask p r).result u := by
  rw [ask_result,cmp]
  unfold Geometric.flagged
  cases e : bucket x.1 with
  | none =>
    rw [e] at bk
    rw [m.toValid.sentinel (show bucketOf r.val = 16 from bk)]
    rfl
  | some i =>
    rw [e] at bk vl pf
    simp only [Option.elim,Option.map_some] at bk vl pf
    have z : value p r = candidate (center p) h i x.2.1 x.2.2 := by rw [value,vl]; rfl
    have ld : lead r.val = highBits coin :=
      Fin.ext ((White.Offer.lead_val r.isLt).trans pf)
    have floor : ⌊c⌋ = center p := m.ready.center
    simp only [floor,Geometric.Source.data,← z,← bk,← ld,m.arg_eq]
    rfl

theorem Matches.read (m : Matches p f) [NeZero h] (r extra : Word64) (u : Words64 3) :
    Double.PTX.read f (r,extra,triple u) = (ask p r).result u := by
  obtain ⟨bk,vl,pf⟩ := Candidate.decoded r extra (triple u).1 (triple u).2.1
    (triple u).2.2 m.half (m.shift.trans (by decide)) (center p) 0
  rw [Double.PTX.read_eq m.ready.fits]
  exact m.fields r u _ _ bk vl pf
    (Sample.accept (h := h) (v := ofInt 64 (value p r)) (r := r) (u := u)
      (w := 16) (i := bucketOf r.val) (e := arg p r) extra (m.toValid.distance_lt _) m.first.2 m.second.2 (by decide) rfl rfl)

theorem Matches.request (m : Matches p f) [NeZero h] (v : Words64 (stepWords h)) :
    Geometric.request f v = ask p (firstWord v) := by
  unfold Geometric.request
  simp only [m.read]
  cases ask p (firstWord v) <;> rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Trial

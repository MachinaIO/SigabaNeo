import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Filter
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.FilterInputs
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CandidateRun

/-! # White proposal and scaled distance before the first ballot -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Screen

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Double SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX
open Lachesis.Float
open Candidate

set_option maxRecDepth 32000
set_option maxHeartbeats 1500000


variable {T : Type} {P : Machine T} {t : T} {M N : Mem} {k w e : ℕ} {o : Candidate.Offer}

theorem normalizeWhite (u : At .white P t) (hk : k < 64) (hv : o.value < 2^64) :
    let endpoints := PTX.white (Signed.magnitude o.value) k
    Step .white P t M N (whiteReady (2^k) o)
      (Site.white.start endpoints.1 endpoints.2 o.b o.value o.top) := by
  have hd := Signed.magnitude_lt hv
  rw [← Candidate.abs_eq hv] at hd ⊢
  obtain ⟨l,h,p,q⟩ := scaled hk (fromWord_eq hd) (word_value hd)
  refine protectedPath (path:=.read (.block 8 [] .stop) .stop) u (fun _ => Iff.rfl) ?_
  intro saved
  exact path%[rfl,2,⟨rfl,downCast hd⟩,⟨rfl,l.defined⟩,⟨rfl,upCast hd⟩,⟨rfl,h.defined⟩,
    ⟨rfl,p.defined⟩,⟨rfl,q.defined⟩,rfl,rfl,kept% 6]

def preview (k : ℕ) (o : Candidate.Offer) :=
  let bounds := PTX.white (Signed.magnitude o.value) k
  PTX.test bounds.1 bounds.2 o.b o.top

def whiteResult (k : ℕ) (o : Candidate.Offer) := Site.white.result o.b o.value o.top (preview k o)

theorem previewWhite (u : At .white P t) (hk : k < 64) (hw : w < 2^64) :
    Preserves P t 80 blank blank M N (whiteStart (2^k) w e)
      (whiteResult k (sample 0 (2^k/2) w e)) := by
  have h := sample_bound 0 (2^k/2) w e
  refine (Candidate.white u (Nat.pow_lt_pow_right (by decide) hk) hw).before ?_
  have v : Step .white P t M N (whiteReady (2^k) (sample 0 (2^k/2) w e))
      (whiteResult k (sample 0 (2^k/2) w e)) :=
    (normalizeWhite u hk h.2).before (run u h.1 (whiteEnds hk (Signed.magnitude_lt h.2)))
  exact v.smaller (by decide)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Screen

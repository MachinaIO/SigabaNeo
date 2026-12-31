import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteGrid
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteShort

/-!
# From the white grid to the shared tape reader

A successful draw must contain the encoding of every coordinate in
physical row order. A failed draw carries the failure flag, and its
buffer still holds short coordinates, because the next launches read
the buffer before the host checks the status.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


open Entry (Params Id machine)
open Overflow (status)
open SigabaNeo.Lattices.Trapdoor.MP12 Profile Stream Geometric
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile

variable {p : Params} {f : Tape} {pub : Public p.width} {t : Secret p.width}

/-- Preconditions on one invocation, including initialization by the host. -/
structure Ready (p : Params) (f : Tape) : Prop extends Setup p f where
  rows : p.warps ≤ 2*p.blocks
  zero : (status p).Has (machine p).init 0

/-- Contents of the draw, including any zero-filled suffixes. -/
def Rows (p : Params) (M : Mem) (x : Generated.Coordinates p.width) : Prop :=
  ∀ (k : Fin ((136+p.width)*8)) (i : Fin 128),
    p.draw.initialized M 8 (k.val*128+i.val) (Lachesis.ofInt 64 (x (whiteOrder p.width (k,i))))

/-- A live proposal carries precisely the sampled vector. After exhaustion
the data is still valid for the arithmetic that precedes the status check. -/
def Reply (p : Params) (o : Option (Generated.Coordinates p.width)) (z : State (Id p)) : Prop :=
  ∃ x : Generated.Coordinates p.width, (∀ i, |(x i : ℝ)| ≤ 8*S p.base) ∧ Rows p z.mem x ∧
    ((status p).Has z.mem 0 ∧ o = some x ∨ (status p).Has z.mem 1 ∧ o = none)

private theorem rejected (gen : Generated p.base pub t) (f : Tape)
    (k : Fin ((136+p.width)*8)) (e : readWhite gen.base (tapes p.base p.width f k) = none) :
    Run.white gen (tapes p.base p.width f) = none := by
  have no : ¬∀ i, (readWhite gen.base (tapes p.base p.width f i)).isSome = true := by
    intro m
    have := m k
    simp [e] at this
  simp only [Run.white,Run.array,collect,dite_eq_right no,Option.map_none]

private theorem accepted (gen : Generated p.base pub t) (f : Tape)
    (v : Fin ((136+p.width)*8) → ZV 128)
    (e : ∀ i, readWhite gen.base (tapes p.base p.width f i) = some (v i)) :
    Run.white gen (tapes p.base p.width f) = some (blocks (whiteOrder p.width) v) := by
  rw [Run.white,Run.array,show (fun i => readWhite gen.base (tapes p.base p.width f i)) =
    (fun i => some (v i)) from funext e,collect_some,Option.map_some]

theorem answer (gen : Generated p.base pub t) (h : Ready p f) :
    ∃ W : WriteSet, (∀ l, W l → writable p l) ∧
      Maximum.Executes (machine p) W (Reply p (Run.white gen (tapes p.base p.width f))) := by
  choose failure value tr read using Round.trace (p := p) gen.base f
  let bad (k : ℕ) := if hk : k < p.warps then failure ⟨k,hk⟩ else false
  let out (k : ℕ) := if hk : k < p.warps then value ⟨k,hk⟩ else fun _ => 0
  have trace (k : ℕ) (hk : k < p.warps) :
      Round.Trace (p := p) ⟨f,k,0,0,0⟩ (bad k) (out k) := by
    simpa only [bad,out,dite_eq_left hk] using tr ⟨k,hk⟩
  let v (k : Fin ((136+p.width)*8)) : ZV 128 := fun i => value k i.val
  have coords {m : Mem} (data : ∀ k, k < p.warps → Round.Row p k m (out k)) :
      Rows p m (blocks (whiteOrder p.width) v) := by
    intro k i
    have hk : k.val < p.warps := k.isLt
    rw [blocks_apply,Equiv.symm_apply_apply]
    simpa only [out,dite_eq_left hk] using data k.val hk i.val i.isLt
  have bound (i) : |(blocks (whiteOrder p.width) v i : ℝ)| ≤ 8*S p.base := by
    rw [blocks_apply]
    exact (tr _).short gen.base (Fin.isLt _)
  by_cases fail : ∃ k, failure k = true
  · obtain ⟨k,ek⟩ := fail
    have hk : k.val < p.warps := k.isLt
    have eq := rejected gen f k (by simpa only [ek,ite_true] using read k)
    rw [eq]
    obtain ⟨s,hw,hl⟩ := Exit.lane_exists (p := p) (l := 0) (hk.trans_le h.rows) (by decide)
    have flag : report bad s = 1 := by
      simp only [report,bad,hw,hl,dite_eq_left hk,ek,hk,true_and,ite_true]
    obtain ⟨W,sub,run⟩ := grid h.toSetup h.rows h.zero bad out trace 1
      (fun _ _ => rfl) ⟨s,flag⟩
    refine ⟨W,sub,run.map ?_⟩
    rintro z ⟨hz,data⟩
    exact ⟨_,bound,coords data,.inr ⟨hz,rfl⟩⟩
  · have never (k : ℕ) : bad k ≠ true := by
      unfold bad
      split
      · exact fun e => fail ⟨_,e⟩
      · exact Bool.false_ne_true
    have eq := accepted gen f v (fun i => by
      simpa only [ite_eq_right (show failure i ≠ true from fun m => fail ⟨i,m⟩)] using read i)
    rw [eq]
    obtain ⟨s,_,_⟩ := Exit.lane_exists (p := p) (k := 0) (l := 0)
      ((show 0 < p.warps from Nat.mul_pos (by omega) (by decide)).trans_le h.rows) (by decide)
    have flag : report bad s = 0 := ite_eq_right (fun m => never _ m.2.1)
    obtain ⟨W,sub,run⟩ := grid h.toSetup h.rows h.zero bad out trace 0
      (fun k e => (never k e).elim) ⟨s,flag⟩
    refine ⟨W,sub,run.map ?_⟩
    rintro z ⟨hz,data⟩
    exact ⟨_,bound,coords data,.inl ⟨hz,rfl⟩⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White

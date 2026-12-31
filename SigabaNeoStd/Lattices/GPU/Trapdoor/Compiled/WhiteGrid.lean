import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteWarp
import SigabaNeoStd.GPU.PTX.Block.MaximumGrid

/-!
# Parallel composition of the white grid

The two warps in a block may advance independently. Distinct warps
write disjoint rows and private memory. Their only common write is
the atomic maximum on the last word of the draw buffer.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


open Entry (Params Id machine)
open Ballot (warpOf)
open Overflow (status)

variable {p : Params} {f : Tape} {k j : ℕ} {out out' : ℕ → ℤ}
    {W U : WriteSet} {N M : Mem}

theorem Plan.read (q : Plan p k out W N) (h : Setup p f) (l : Loc)
    (m : W l) (b : inputs p j l) : k = j := by
  rcases q.writes l m with priv | ⟨_,tail⟩
  · exact priv.disjoint (b.resolve_left (private_common priv.private))
  · exact (h.free l tail b).elim

theorem Plan.conflict (q : Plan p k out W N) (r : Plan p j out' U M)
    (l : Loc) (m : W l) (u : U l) : k = j := by
  rcases q.writes l m with priv | ⟨_,i,_,hi,wi⟩ <;>
    rcases r.writes l u with other | ⟨_,s,_,hs,ws⟩
  · exact priv.disjoint other
  · exact (Buffer.apart ws (priv.private.outside _)).elim
  · exact (Buffer.apart wi (other.private.outside _)).elim
  · have := Buffer.unique wi ws
    omega

theorem Plan.apart (q : Plan p k out W N) (l : Loc) (m : W l) : ¬(status p).owns l := by
  rcases q.writes l m with priv | ⟨hk,tail⟩
  · exact private_status priv
  · exact Exit.tail_apart hk tail

theorem Plan.final (q : Plan p k out W N) (hk : k < p.warps)
    (same : ∀ l, W l → N l = M l) : Round.Row p k M out := by
  intro i hi
  obtain ⟨bound,bytes⟩ := q.row hk i hi
  exact ⟨bound,fun j hj => (same _ (q.all hk _ ⟨i,Nat.zero_le _,hi,j,hj,rfl⟩)).symm.trans
    (bytes j hj)⟩

theorem warp_lt (t : Id p) : Entry.warp t < 2*p.blocks := by
  have := Entry.block_lt t
  have tid : t.2.val < 64 := t.2.isLt
  unfold Entry.warp Entry.thread
  omega

/-- Each active warp that fails contributes one, through its lane zero. -/
noncomputable def report (bad : ℕ → Bool) (t : Id p) : ℕ :=
  if Entry.warp t < p.warps ∧ bad (Entry.warp t) = true ∧ Entry.lane t = 0 then 1 else 0

/-- No byte of the coin buffer or of any other public allocation is
overwritten. In the draw buffer, only rows and the status can change. -/
def writable (p : Params) (l : Loc) :=
  Scalar.Depot.Private l ∨ (∃ k < p.warps, Exit.tail p k 0 l) ∨ (status p).owns l

/-- All interleavings from the actual launch state. -/
theorem grid (h : Setup p f) (hb : p.warps ≤ 2*p.blocks)
    (hz : (status p).Has (machine p).init 0) (bad : ℕ → Bool) (out : ℕ → ℕ → ℤ)
    (tr : ∀ k, k < p.warps → Round.Trace (p := p) ⟨f,k,0,0,0⟩ (bad k) (out k))
    (cap : ℕ) (hc : ∀ k, bad k = true → cap = 1)
    (exactMax : ∃ t : Id p, report bad t = cap) :
    ∃ W : WriteSet, (∀ l, W l → writable p l) ∧ Maximum.Executes (machine p) W (fun z =>
      (status p).Has z.mem cap ∧ ∀ k, k < p.warps → Round.Row p k z.mem (out k)) := by
  let I := Fin (2*p.blocks)
  have each (i : I) := execute h i.isLt (tr i.val)
    (hc i.val) (result := report bad)
    (fun t ht => by simp only [report,ht])
  choose W N plan run using each
  let R (l : Loc) := ∃ i : I, inputs p i.val l
  let U (l : Loc) := ∃ i : I, W i l
  have own : Owners (fun _ : I => True) U W :=
    ⟨fun l => by simp only [U,true_and],
      fun i j _ _ l a b => Fin.ext ((plan i).conflict (plan j) l a b)⟩
  obtain ⟨M,_,memory⟩ := own.combine (machine p).init N
  have parts : Partition (fun _ => True) R U (fun i : I => warpOf (p := p) i.val)
      (fun i => inputs p i.val) W := by
    refine ⟨fun t => ⟨fun _ => ⟨⟨_,warp_lt t⟩,rfl⟩,fun _ => trivial⟩,
      fun _ _ _ a b => Fin.ext (a.symm.trans b),fun i _ e => ⟨i,e⟩,
      fun _ => Iff.rfl,?_⟩
    rintro i j l a (b|b)
    · exact Fin.ext ((plan i).read h l a b)
    · exact Fin.ext ((plan i).conflict (plan j) l a b)
  have full : Maximum.Run (machine p) (fun _ => True) 2 (status p) cap (report bad)
      R U (PtxSym.Block.initial (machine p)) M := by
    refine Maximum.Run.promote (r := 1) (Maximum.Run.parallel parts ?_ ?_) (by decide)
    · rintro l flag (⟨i,b⟩|⟨i,a⟩)
      · exact h.apart l flag b
      · exact (plan i).apart l a flag
    · exact fun i => (run i).change (Agreement.refl _) (memory i trivial)
  refine ⟨fun l => U l ∨ (status p).owns l,?_,(full.finish hz exactMax).map ?_⟩
  · rintro l (⟨i,w⟩|flag)
    · rcases (plan i).writes l w with priv | tail
      · exact .inl priv.private
      · exact .inr (.inl ⟨_,tail⟩)
    · exact .inr (.inr flag)
  rintro z ⟨flag,stores⟩
  refine ⟨flag,fun k hk => ?_⟩
  let i : I := ⟨k,hk.trans_le hb⟩
  exact (plan i).final hk fun l m => (memory i trivial l m).trans (stores l ⟨i,m⟩).symm

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White

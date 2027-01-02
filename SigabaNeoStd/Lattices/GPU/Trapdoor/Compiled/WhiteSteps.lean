import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteTerminal

/-! # Composition of the two votes with a schedule-independent suffix -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Warp64 Ballot

set_option maxRecDepth 24576
set_option maxHeartbeats 3800000


variable {p : Plan} {heap : List Alloc} {M N : Mem} {x : State p.Id} {s z : Thread}
  {u : p.Id} {a : Round p} {i j k n : ℕ} {r : Round.Result} {tape : WordTape} {l : Loc}
  {R W : WriteSet}


variable {cap : ℕ} {report : p.Id → ℕ} {H J : (p.Id → Thread) → Prop}


namespace Round

def waiting (a : Round p) (heap : List Alloc) (j : ℕ) (M : Mem) :=
  Pending p heap a.row (p.span a.row j a.made) M (a.At top)

theorem first (f : Input p heap a.tape M) (v : a.Valid) (hk : a.row < 2*p.blocks)
    (le : j ≤ a.made) (tail : Settled p heap cap report a.row a.made M
      (On a.row (a.At voted))) :
    Settled p heap cap report a.row j M (a.waiting heap j M) := by
  obtain ⟨U,sub,N,same,go⟩ := tail
  refine ⟨U,sub,N,same,fun y h => ?_⟩
  have run := firstVote (x:=⟨y,M⟩) f v hk (W:=p.span a.row j a.made) h
    (fun _ m => Plan.remaining_free (Plan.span_left m))
  have sum := run.finish (fun _ m => Plan.remaining_clear (Plan.span_left m))
    (word:=p.status) (cap:=cap) (result:=report)
    (U:=fun l => p.remaining a.row a.made l ∨ U l) go (fun _ _ _ => rfl)
    (fun l _ no => same l (fun hu => no (.inr hu)))
  rw [← Plan.split (p:=p) (k:=a.row) le]
  simpa only [or_assoc] using sum

theorem resolve (f : Input p heap a.tape M) (v : a.Valid) (hk : a.row < 2*p.blocks)
    (room : a.spent ≤ p.s.sampling.whiteTies)
    (tail : ∀ N, (∀ l, ¬p.workspace a.row l → M l = N l) →
      Settled p heap cap report a.row a.made N (On a.row (a.At ranked))) :
    Settled p heap cap report a.row a.made M (On a.row (a.At voted)) := by
  obtain ⟨V,eq,pre⟩ := secondVote f v hk room
  obtain ⟨U,sub,N,same,go⟩ := tail V eq
  refine ⟨p.workspace a.row,fun _ => id,N,
    fun l h => (eq l h).trans (same l (mt (sub _) h)),fun y h => ?_⟩
  have sum := (pre y h).finish (word:=p.status) (cap:=cap) (result:=report)
    (U:=fun l => p.remaining a.row a.made l ∨ U l)
    (fun _ => Plan.work_clear) go (fun l _ => eq l)
    (fun l _ no => same l (fun hu => no (.inr hu)))
  have swap : (fun l => p.workspace a.row l ∨ p.remaining a.row a.made l ∨ U l) =
      (fun l => p.remaining a.row a.made l ∨ p.workspace a.row l) := by
    ext l
    exact ⟨fun q => q.elim Or.inr (fun r => r.imp id (sub l)),
      fun q => q.elim (fun r => .inr (.inl r)) Or.inl⟩
  rw [swap] at sum
  exact sum

theorem noRoom (f : Input p heap a.tape M) (v : a.Valid) (hk : a.row < 2*p.blocks)
    (bad : p.s.sampling.whiteTies < a.spent)
    (out : p.Filled M a.row a.made failed) (hr : Report p cap report a.row 1) :
    Settled p heap cap report a.row a.made M (On a.row (a.At voted)) := by
  refine (failRow f hk le_rfl v.made out hr).map ?_
  intro y hy
  have eq : p.span a.row a.made a.made = blank := by
    ext l
    exact ⟨fun ⟨_,lo,hi,_⟩ => (not_lt.mpr lo hi).elim,False.elim⟩
  unfold Pending
  rw [eq]
  refine ⟨_,Owners.none _,fun t ht => ?_⟩
  exact overflow f.valid v bad t _ (hy t ht)

theorem ballotStores (f : Input p heap a.tape M) (v : a.Valid) (hk : a.row < 2*p.blocks)
    (out : p.Filled M a.row a.made (a.put r))
    (y : p.Id → Thread) (hy : On a.row (a.At ranked) y) :
    Pending p heap a.row (p.span a.row a.made a.count) M (a.At post) y :=
  ⟨a.writes,owners hk,fun t ht => emit f v out t _ (hy t ht)⟩

end Round


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White

import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteImage
import SigabaNeoStd.GPU.PTX.Block.Assembly

/-! # Schedule-independent execution of the compiled white kernel -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Warp64 Ballot

set_option maxRecDepth 24576
set_option maxHeartbeats 4400000


variable {p : Plan} {heap : List Alloc} {M N : Mem} {x : State p.Id} {s z : Thread}
  {u : p.Id} {a : Round p} {i j k n : ℕ} {r : Round.Result} {tape : WordTape} {l : Loc}
  {R W : WriteSet}


namespace Plan

abbrev Warp (p : Plan) := Fin (2*p.blocks)

theorem disjointRows (p : Plan) (i j : p.Warp) (l : Loc)
    (w : p.remaining i 0 l ∨ p.workspace i l)
    (x : p.reads j l ∨ p.remaining j 0 l ∨ p.workspace j l) : i = j := by
  apply Fin.ext
  rcases w with a|a
  · rcases x with b|b|b
    · exact (remaining_read a b).elim
    · obtain ⟨u,_,hu,h⟩ := a
      obtain ⟨v,_,hv,g⟩ := b
      have := same h g
      have := (p.before hu).2
      have := (p.before hv).2
      omega
    · exact (remaining_read a (j:=j) (.inr b)).elim
  · rcases x with (b|b)|b|b
    · exact (work_free (workspace_private a) b).elim
    · exact work_separated a b
    · exact (remaining_read b (j:=i) (.inr a)).elim
    · exact work_separated a b

/-- The initial status is the running maximum from earlier launches.
Every possible schedule agrees on every heap byte and terminates. -/
theorem run {seed : ℕ} (f : Input p heap tape (p.prog heap).init)
    (start : Word.At (p.prog heap).init 3 p.s.drawStatus 4 seed)
    (writable : isWritableAllocIdx n 3 = true) :
    let P := p.prog heap
    ∃ M : Mem, (∀ l, ¬Depot.Private l → M l = p.image tape seed P.init l) ∧
      Total P n (fun z => Ended P z ∧ z.mem = M) (Block.initial P) := by
  let P := p.prog heap
  let Y := p.image tape seed P.init
  have ready := loaded f seed
  have hs : seed < 2^32 := start.1
  have go (i : p.Warp) : ∃ U : WriteSet, (∀ l, U l → p.workspace i l) ∧ ∃ N : Mem,
      (∀ l, ¬U l → Y l = N l) ∧
      Maximum.Run P (members i) 1 p.status (p.flag tape seed) (p.reportLane tape) (p.reads i)
        (fun l => p.remaining i 0 l ∨ U l) (Block.initial P) N := by
    obtain ⟨U,sub,N,miss,run⟩ := warp ready i.isLt (p.filled _ _ _ _) seed
    exact ⟨U,sub,N,miss,(run (Block.initial P).thread rfl).change
      ⟨fun _ _ => rfl,sameIn f.valid P.init tape seed⟩ (fun _ _ => rfl)⟩
  have total := Maximum.assemble (w:=p.status) (P:=P) (Y:=Y) (n:=n)
    (fun i : p.Warp => members i.val) (fun i => p.reads i)
    (fun i => p.remaining i 0) (fun i => p.workspace i)
    (fun t => ⟨⟨_,row_lt t⟩,rfl,fun _ e => Fin.ext e.symm⟩)
    (by
      rintro i l h (m|m|m)
      · exact status_read h m
      · exact remaining_clear m h
      · exact work_clear m h)
    (p.disjointRows)
    (by
      rintro i l (⟨_,_,_,_,_,rfl⟩|h)
      · exact writable
      · exact p.workspace_writable heap n h)
    (by
      intro l h
      obtain ⟨_,_,rfl⟩ := (Word.target_owns _).mp h
      exact writable)
    start.target_has (le_max_left _ _) (exact_max f.valid tape seed)
    (status_word f.valid P.init tape hs).target_has
    (fun l miss => preserved f.valid P.init tape seed l (fun k hk => miss ⟨k,hk⟩)) go
  obtain ⟨M,eq,run⟩ := total
  exact ⟨M,fun l no => eq l (fun _ m => no (workspace_private m)),run⟩

end Plan


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White

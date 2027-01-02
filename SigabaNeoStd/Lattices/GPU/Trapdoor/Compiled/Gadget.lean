import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetComplete

/-! # All schedules of the compiled gadget kernel -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Octet

set_option maxRecDepth 42000
set_option maxHeartbeats 5200000


namespace Plan
variable {p : Plan} {u v : p.Id} {k i j n x y pos : ℕ} {a : Draw p} {b : Stage p}
  {heap : List Alloc} {tape : WordTape} {M N : Mem} {l : Loc} {R W : WriteSet}
  {s z : Thread}

abbrev Batch (p : Plan) := Fin (p.blocks*8)

theorem disjointRows (h : p.Valid) (i j : p.Batch) (l : Loc)
    (a : p.selected i l ∨ p.workspace i l)
    (b : p.reads j l ∨ p.selected j l ∨ p.workspace j l) : i = j := by
  apply Fin.ext
  rcases b with ⟨t,ht,m|m⟩|b
  · exact False.elim (apart_common a m)
  · exact separate h a (owner ht m)
  exact separate h a b

/-- Every lane terminates. The status aggregates the previous launches,
the perturbation flag, invalid targets and exhausted positional draws.
All schedules agree on the whole output and both live correction planes. -/
theorem run {d : Data} (a : Input p heap d)
    (work : isWritableAllocIdx n 3 = true) (out : isWritableAllocIdx n 6 = true) :
    let P := p.prog heap
    ∃ M : Mem, (∀ l, ¬Depot.Private l → M l = p.image d P.init l) ∧
      Total P n (fun z => Ended P z ∧ z.mem = M) (Block.initial P) := by
  let P := p.prog heap
  have h := a.source.valid
  have total := Maximum.assemble (w:=p.status) (P:=P) (Y:=p.image d P.init) (n:=n)
    (fun i : p.Batch => members i.val) (fun i => p.reads i)
    (fun i => p.selected i) (fun i => p.workspace i)
    (fun t => ⟨⟨_,coeff_lt t⟩,rfl,fun _ e => Fin.ext e.symm⟩)
    (by
      rintro i l hw (⟨t,ht,r⟩|b)
      · exact apart_readable h ht l hw r
      exact apart_status h b hw)
    (disjointRows h)
    (by
      rintro i l (⟨_,_,_,b⟩|b)
      · rcases b with ⟨_,_,rfl⟩|⟨_,_,_,_,rfl⟩
        · exact out
        exact work
      obtain ⟨_,_,_,_,_,_,rfl⟩ := b
      rfl)
    (by
      intro l w
      obtain ⟨_,_,rfl⟩ := (Word.target_owns _).mp w
      exact out)
    a.seed.target_has (le_max_left _ _) (exact_max h d)
    (statusAt a P.init).target_has
    (fun l miss => preserved h l fun k hk b =>
      miss ⟨k,hk.trans_le (capacity h).1⟩ ⟨hk,b⟩)
    (fun i => octetRun a i.isLt)
  obtain ⟨M,eq,go⟩ := total
  exact ⟨M,fun l no => eq l (fun _ m => no (workspace_private m)),go⟩

end Plan

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormAfter
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormUpdate
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SumGrid

/-! # Total execution of the strided Gram norm on the runtime kernel -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Recovery

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

variable {s : Shape} {key j i : ℕ} {heap : List Alloc} {t : Lanes s}
  {f g : ℕ → ℕ}

variable {seed : ℕ × ℕ}

theorem independent (s : Shape) : Private (reads s) (writes s) where
  free _ _ := writes_disjoint
  unique _ _ _ := writes_unique
  inputs := by
    rintro c _ a (⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,_,rfl⟩)
    · obtain ⟨_,h⟩ := a
      obtain ⟨_,_,e⟩ := owns h
      cases e
    · exact no_heap a rfl
    · exact no_heap a rfl
  outputs := by
    intro c t l a w
    obtain ⟨_,_,rfl⟩ := writes_mem w
    exact no_heap a rfl

theorem beginRows (h : s.Valid) (placed : Placed heap) (buf : Key s key heap)
    (adm : (call s key heap).Admits norm_kernel) (data : Data s (prog s key heap).init f g)
    (c : Fin (size s)) :
    let P := prog s key heap
    Begin P ports c (keep key) (terms s f g c) (reads s) (writes s) (after s P.init f g seed) := by
  intro P t ht
  have hk := buf.lt placed
  have a := arguments (heap:=heap) h hk t (fun _ _ => rfl)
  have row := iterate h placed buf adm a data (le_refl (visits s t.2))
  dsimp only at row
  rw [next,ite_eq_right (lt_irrefl _)] at row
  obtain ⟨z,seg,hz⟩ := row _ (.refl rfl)
  rw [← show t.1 = c from ht]
  refine ⟨z,?_,wire.mp ?_⟩
  · exact (seg.toLane (fun _ hw => Or.inr hw)).toSpec rfl rfl
      (fun _ _ => rfl) (fun _ hw => coincide hw)
  · rw [(wires hk t _).1]
    exact hz

theorem run (h : s.Valid) (placed : Placed heap) (buf : Key s key heap)
    (adm : (call s key heap).Admits norm_kernel) (data : Data s (prog s key heap).init f g)
    (a : Word.At (prog s key heap).init 6 s.bound 8 seed.1)
    (b : Word.At (prog s key heap).init 6 s.keyStatus 4 seed.2) :
    let P := prog s key heap
    Total P 1 (fun z => Ended P z ∧ z.mem = after s P.init f g seed) (initial P) := by
  let P := prog s key heap
  let v := terms s f g
  let N := after s P.init f g seed
  have dev : Device P norm_kernel.body :=
    device (op:=KeyOp.norm) (x:=s.width) (y:=1) (args:=[s.packed,key]) (d:=norm_kernel) rfl
  have same : ∀ l, Word.Param l → N l = P.init l := by rintro _ ⟨_,_,rfl⟩; rfl
  have apart : ∀ c l, published (writes s) c l → ¬(targets s).owns l := by
    rintro c l (⟨t,_,h⟩|h) a
    · exact separateWrites h a
    · obtain ⟨_,_,rfl⟩ := in_key a
      exact no_heap h rfl
  have start : (targets s).Has P.init seed := ⟨a.target_has,b.target_has⟩
  have r := atomicGrid (x:=v) (rs:=keep key) (cap:=cap s v seed) (N:=N) dev
    (scatter (u key) 262160) (gather (u key) 262160) (independent s)
    (beginRows h placed buf adm data) (installed v (record s (cap s v seed) (image s f g P.init)))
    (fun c => update h placed buf adm c same v) below (fun _ => excluded) apart
    (fun l hl => ⟨Or.inl hl,same l hl⟩)
  refine r.terminal start le_sup_left (exactMax h) ?_ (after_has h a.1 b.1)
    (fun _ => frame h)
  rintro l (⟨c,⟨t,_,w⟩|⟨i,hi⟩⟩|a)
  · obtain ⟨_,_,rfl⟩ := writes_mem w
    rfl
  · obtain ⟨_,_,rfl⟩ := owns hi
    rfl
  · obtain ⟨_,_,rfl⟩ := in_key a
    rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm

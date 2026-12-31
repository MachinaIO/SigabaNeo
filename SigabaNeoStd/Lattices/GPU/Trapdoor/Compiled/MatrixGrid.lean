import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixImage
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixPrefix
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixGates
import SigabaNeoStd.GPU.PTX.Block.ChoiceTail

/-!
# The complete raw matrix product launch

Four partial residues per coefficient meet at the block barrier. The lane
for term zero reads all four and optionally the old output before storing.
Different blocks have disjoint output footprints even when the addend and
destination share a buffer.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Transform

namespace Job

variable {b : Job} {v : Values}

theorem answer_lt (b : Job) (v : Values) (z i j k : ℕ) :
    b.answer v z i j k < 2^32 :=
  (result_lt (modPositive (auxiliary z)) _ _ _).trans
    ((Roots.modulus_lt _).trans (by decide))

/-- The slots and the destinations of this block account for all its stores. -/
theorem block (h : b.Input v) (sep : b.Separate) (c : b.BlockId) :
    Choice.Run b.prog (blockOf c) 2 (b.reads c) (b.writes c) (initial b.prog)
      (b.image v (b.answer v)) (Maximum.halt b.prog) := by
  have geom : Geometry b.prog := Product.geometry
  refine Choice.cta (M := b.scratch v c) (S := b.read) (W := allSlots c.val) (U := b.outputs c)
    (wr := owned) (rd := b.afterReads) (dst := b.store) (H := b.waiting v)
    (C := raw_matrix_mul_kernel.body) ⟨(c,0),rfl⟩
    (fun _ ht => geom.blockMember ht) (fun _ _ => rfl) (by decide +kernel)
    (fun t ht => h.prefix t (scratch_at ht (term_lt t)))
    (fun _ => Or.inl) (fun _ => allSlots_iff_owned) (fun _ _ _ w => free w)
    (fun _ _ _ _ _ => owned.unique) ?_ (fun _ _ hw => (scratch_other hw).symm)
    (fun _ w _ => scratch_image w) ?_ ?_ (fun _ => Iff.rfl)
    (fun i j _ _ => sep.apart i j)
  · intro t s _ hs
    refine ⟨hs.1,?_⟩
    rw [reached,hs.2.1]
    rfl
  · intro t ht s hs
    refine h.suffix t ?_ (fun _ hi => scratch_at ht hi)
      (fun hw => image_output sep hw (answer_lt _ _ _ _ _ _)) s hs
    intro l hn
    rw [show t.1 = c from ht] at hn
    exact scratch_other hn
  · intro t ht l r
    rcases r with a | a | a
    · exact .inl (.inl a)
    · rw [show t.1 = c from ht] at a
      exact .inr (.inl a)
    · exact .inr (.inr ⟨t,ht,a⟩)

/-- The result is specified for all admissible reciprocal estimates. -/
theorem execute (h : b.Input v) (sep : b.Separate) :
    Maximum.Executes b.prog b.visible
      (fun y => ∀ l, b.visible l → y.mem l = b.image v (b.answer v) l) := by
  have parts : Partition (fun _ => True) (fun _ => True) b.visible
      (fun c => blockOf c) b.reads b.writes :=
    ⟨fun t => ⟨fun _ => ⟨t.1,rfl⟩,fun _ => trivial⟩,fun _ _ _ a d => a.symm.trans d,
      fun _ _ _ => trivial,fun _ => Iff.rfl,sep.conflict⟩
  have run := Choice.Run.parallel parts (fun _ _ _ a => .inl a.1) (block h sep)
  exact run.finish fun _ _ => id

/-- Every coefficient of every output polynomial is the canonical result
and agrees with the dot product and optional modular adder in the circuit. -/
theorem product (h : b.Input v) (sep : b.Separate) :
    ∃ d, decodeEntry raw_matrix_mulArt = some d ∧
      Maximum.Executes (b.config.prog d) b.visible (fun y =>
        ∀ (z : Fin b.count) (i : Fin b.rows) (j : Fin b.cols) (k : Fin 1024),
          (b.dst.buf z).initialized y.mem 4 ((i.val*b.cols+j.val)*1024+k.val)
            (b.answer v z i j k) ∧ b.GateAgreement v z i j k (b.answer v z i j k)) := by
  refine ⟨_,raw_matrix_mul_ptx_decoded,(execute h sep).map ?_⟩
  intro y ok z i j k
  exact ⟨output sep ok z i j k (answer_lt _ _ _ _ _ _),h.gates z i j k⟩


end Job

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product

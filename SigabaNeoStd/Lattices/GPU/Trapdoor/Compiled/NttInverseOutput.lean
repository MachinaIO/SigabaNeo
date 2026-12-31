import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttInverseOutputSteps
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.PairStores

/-!
# From the last barrier of the inverse transform kernel to its exit

Instructions 410..685 of `ntt_inverse_kernel`. A thread rescales its four
coefficients, multiplies each by its twiddle and stores the four words in the
destination row, then leaves through the exit at 685.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Inverse
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Transform

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem drain {rows count packed p : ℕ} [Fact p.Prime] {heap : List Alloc} {b : Ports}
    {tab : Transform.Table p} {x y : ℕ → ZMod p} {M N : Mem} (t : Id rows count)
    (h : Input packed heap false t.1 b tab x) (m : Resident tab false t.1.val y M)
    (out : rowWords b.dst (poly t.1) N (lastValues tab false y))
    (same : ∀ l, fixedInputs b false l → (machine rows count packed heap false).init l = M l)
    (free : ∀ l, rowBytes b.dst (poly t.1) l → ¬fixedInputs b false l) :
    let P := machine rows count packed heap false
    let z := limb t.1
    let j := poly t.1
    let g := t.2.val
    ∀ a, Abs a 410 (kept g p (tailRegs false b z j g)) →
      ∃ a', Lane P t (outputReads b false t.1.val) M N a a' (written (outputWrites b.dst j g)) ∧
        a'.pc = (P.env t).code.length ∧ a'.fault = false := by
  intro P z j g a ha
  have hk : Loaded P t := ⟨rfl,(device rows count packed heap false).window t⟩
  have hg := t.2.isLt
  obtain ⟨a₀,l₀,h₀⟩ := Output.lane0 t h m out same ha
  obtain ⟨a₁,l₁,h₁⟩ := Output.lane1 t h m out same h₀
  obtain ⟨a₂,l₂,h₂⟩ := Output.lane2 t h m out same h₁
  obtain ⟨a₃,l₃,h₃⟩ := Output.lane3 t h m out same h₂
  obtain ⟨a₄,l₄,h₄⟩ := (Reached.start (P := P) (t := t) (R := outputReads b false t.1.val)
    (M := M) (N := N) h₃).jump hk rfl
  have keep : ∀ l, outputReads b false t.1.val l → outputReads b false t.1.val l := fun _ k => k
  have all := l₀.follow (l₁.follow (l₂.follow (l₃.follow l₄ keep
    (fun _ w => output_cell_free free (by omega) w)) keep
    (fun _ w => output_cell_free free (by omega) w)) keep
    (fun _ w => output_cell_free free (by omega) w)) keep
    (fun _ w => output_cell_free free (by omega) w)
  exact Sum.stop all h₄ hk.code rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Inverse

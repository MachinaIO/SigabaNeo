import SigabaNeoStd.GPU.Certificate
import SigabaNeoStd.GPU.PTX.Entry

/-! Native upstream launches with descriptors passed by value. We reuse the
disjoint ABI buffer layout. The original PTX signature and argument
packing are part of the machine proof, as is a requested output clear. -/
namespace SigabaNeo.Hardware
open Fixed PTX Lachesis.Front

structure Binding (a o : ℕ) where
  args : PtxHeapLayout a o → List ℕ
  clear : Bool := false

variable {a o : ℕ} {Γ Δ : List Ty}

namespace Binding

def launch (bind : Binding a o) (c : Call a o) (coins : ByteArray)
    (L : PtxHeapLayout a o) (scratch : ℕ → Option (Fin 256))
    (outs : Fin o → ℕ → Option (Fin 256)) : KLaunch :=
  {abiLaunch c.launch c.params c.inputs coins c.outputBytes c.scratchBytes L scratch
    (if bind.clear then fun _ _ => some 0 else outs) with args := bind.args L}

def Executes (bind : Binding a o) (c : Call a o) (d : KDecoded) (coins : ByteArray)
    (r : Reply o) : Prop :=
  0 < c.launch.gridX.toNat ∧ 0 < c.launch.gridY.toNat ∧ 0 < c.launch.gridZ.toNat ∧
  0 < c.launch.blockX.toNat ∧ 0 < c.launch.blockY.toNat ∧ 0 < c.launch.blockZ.toNat ∧
  ∀ L : PtxHeapLayout a o, AdmissiblePtxLayout c.params.length (fun i => (c.inputs i).size)
    (fun _ => 8) c.outputBytes (fun _ => 8) c.scratchBytes coins.size [] L →
  ∀ scratch outs, let ℓ := bind.launch c coins L scratch outs
                  ℓ.Admits d ∧ PtxSym.Block.Executes (ℓ.prog d) c.outputBytes r.status r.views

end Binding

namespace Kernel

variable (k : Kernel a Γ Δ o) (s : Subcircuit Γ Δ) (bind : Binding a o)

def NativeRealizes : Prop :=
  ∃ d, decodeEntry k.image = some d ∧ ∀ x, (k.call x).Fits k.coinBytes ∧
    ∀ b : ByteArray, b.size = k.coinBytes →
      bind.Executes (k.call x) d b (k.encode (k.run x b))

abbrev NativeCorrect := k.Verified s (k.NativeRealizes bind)

theorem NativeCorrect.execution {k : Kernel a Γ Δ o} {s : Subcircuit Γ Δ} {bind : Binding a o}
    (h : k.NativeCorrect s bind) :
    ∃ d, decodeEntry k.image = some d ∧ ∀ x (r : BitVec s.circuit.coins),
      bind.Executes (k.call x) d (tapeBytes (r.cast h.agreement.coins).toFin) (k.encode (s.circuit.run x r)) := by
  obtain ⟨d, hd, hm⟩ := h.machine
  refine ⟨d,hd,fun x r => ?_⟩
  rw [← h.agreement.refines x r]
  exact (hm x).2 _ (tapeBytes_size _)

theorem NativeCorrect.deterministic {k : Kernel a Γ Δ o} {s : Subcircuit Γ Δ} {bind : Binding a o}
    (h : k.NativeCorrect s bind) (det : k.coinBytes = 0) :
    ∃ d, decodeEntry k.image = some d ∧ ∀ x,
      bind.Executes (k.call x) d ByteArray.empty (k.encode (s.circuit.run x 0)) := by
  obtain ⟨d, hd, hm⟩ := h.machine
  refine ⟨d, hd, fun x => ?_⟩
  rw [← h.agreement.noTape det x]
  exact (hm x).2 _ det.symm

end Kernel
end SigabaNeo.Hardware

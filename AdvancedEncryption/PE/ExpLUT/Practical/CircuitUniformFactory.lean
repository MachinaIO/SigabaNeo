import PE.ExpLUT.Practical.CircuitUniformPackage

/-! Manufacture the executable specialization and its public tape in
one run. The architecture consists of reusable blocks. Neither wiring
of the final program nor an initialized script is an input. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open Turing.MultiTapeTM

namespace Public.Policy
variable {D : Public} {c : D.Certificate} (u : D.Policy c) (j : StageId)

structure Built (m : Machine) : Prop where
  produce : m.run (u.packet j) = PMF.pure (u.package j)
  load : Wiring.load (u.package j) = u.machine j
  input : Wiring.payload (u.package j) = u.pins j
  generate : (Wiring.load (u.package j)).run (Wiring.payload (u.package j)) = PMF.pure (u.program j)
  impl : Assembler.Implements (u.program j) (select (D.target c) j)
  replay : ∀ x, let s := select (D.target c) j
                let M := Assembler.compile (u.program j)
                M.run x = s.law x ∧ ∀ w : List Bool, w.length = M.time →
                  FiniteTM.replay M x w = pure (true,s.eval x (w.take s.coinCount))

theorem produced {m : Machine} (e : m.run (u.packet j) = PMF.pure (u.package j)) :
    u.Built j m := by
  have h := u.correct j
  exact ⟨e,(u.checked j).1,(u.checked j).2,u.deployed j,h.correct,h.replay⟩

end Public.Policy

namespace Wiring
open Public (Policy)
open Portable (Source encSource Runtime)

structure Factory where
  device : Device
  c : ℕ
  e : ℕ
  builds : ∀ (x : Source) n, (encSource x).length ≤ n →
    (device.machine (c*(n+1)^e)).run (encSource x) = PMF.pure (shipment x.1 x.2)

theorem available : Nonempty Factory := by
  obtain ⟨k,S,fin,t,c,e,_,_,_,v⟩ := fixed
  let i := Finite.equivFin S
  refine ⟨Device.pack i t.q₀ t.tr,c,e,?_⟩
  intro x n h
  rw [Device.pack_run,Device.normalize]
  exact v x n h

namespace Factory
variable (F : Factory)
def machine (n : ℕ) := F.device.machine (F.c*(n+1)^F.e)

theorem deterministic (n : ℕ) : (F.machine n).Deterministic := Device.deterministic _ _
theorem clock (n : ℕ) : (F.machine n).time = F.c*(n+1)^F.e := rfl
theorem constant (n : ℕ) : (F.machine n).descLen = (F.machine 0).descLen := rfl

theorem cost {N : ℕ → ℕ} {g : ℕ} (v : PolyCost N g) :
    PolyCost (fun i => (F.machine (N i)).cost) (g*F.e) := by
  have a := (v.add (PolyCost.const 1)).weaken (b := g) (by simp)
  have b := (PolyCost.const F.c).mul (a.pow F.e)
  exact (b.add (PolyCost.const (F.machine 0).descLen)).weaken (by simp)

theorem produces {D : Public} {c : D.Certificate} (u : D.Policy c) (j : StageId)
    (n : ℕ) (l : (u.packet j).length ≤ n) : u.Built j (F.machine n) :=
  u.produced j (F.builds (u.board,u.args j) n l)

end Factory
end Wiring
end ExpLUTSaved.Uniform

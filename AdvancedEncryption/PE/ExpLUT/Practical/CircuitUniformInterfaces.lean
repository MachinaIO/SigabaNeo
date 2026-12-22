import PE.ExpLUT.Practical.CircuitUniformRuntime
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open FinitePE SpectralSampler BlockSampler
open Param (Rotation)
namespace Public
variable (D : Public) (c : D.Certificate)

open Portable (Runtime shape encSource)
open Turing.MultiTapeTM
namespace Policy
variable {D : Public} {c : D.Certificate} (u : D.Policy c) (R : Runtime)

/-- A machine-independent, finite architecture. One register interpreter
can execute all such architectures. -/
def board := shape c.fits u.valid D.fieldWidth
def packet (j : StageId) := encSource (u.board,u.args j)
def command (j : StageId) := Calibrated.encTask (u.args j)
def installed := R.installed u.board

theorem fixed (j : StageId) : Tables.Result R.universal (u.packet j)
    (u.program j) (select (D.target c) j) := by
  have y := u.correct j
  refine ⟨R.deterministic,?_,y.correct,y.replay⟩
  intro n l
  have v := R.onTape (u.board,u.args j) n l
  rw [Portable.compile,board] at v
  dsimp only at v
  rwa [Portable.shape_eq] at v

theorem staged (j : StageId) : Tables.Result (u.installed R) (u.command j)
    (u.program j) (select (D.target c) j) := by
  have y := u.correct j
  refine ⟨fun _ => Device.deterministic _ _,?_,y.correct,y.replay⟩
  intro n l
  have v := R.onBoard u.board (u.args j) n l
  rw [board,Portable.shape_eq] at v
  exact v

theorem effective : Pipeline Calibrated.encTask (Calibrated.generate c.fits u.valid D.fieldWidth) :=
  Calibrated.effective _ _ _

end Policy
end Public
end ExpLUTSaved.Uniform

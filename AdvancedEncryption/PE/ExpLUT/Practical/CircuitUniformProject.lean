import PE.ExpLUT.Practical.CircuitUniformBackward
/-! Pipeline correctness at every input word. The postcondition needs
to be established only on genuine encoded projection windows. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Depth
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
open Batch FinitePE
open SigabaNeo.Tape.Reject (msbBits length_msbBits)
variable {i j m n a b z u v t r : ℕ} {s : Mem}

open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet ExpLUTSaved.Uniform.EncNet
open ExpLUTSaved.Uniform.DecNet
open Compact SigabaNeo.Lattices
variable {p : Params} {S : Type} {G H : Ctx S} {α β : Type}
variable (h : FinitePE.Fits p)

namespace View
variable (V : View p α)
open Batch.Macro
def compressed := V.code.pair (regCode h)

theorem compressed_width : (compressed h V).bits = (scan h V).packed := by
  unfold Scan.packed
  rw [q_len]; rfl

structure Uses (T : Stage) (c : Call) : Prop where
  input : T.inputBound = (compressed h V).bits
  reject : ∀ x w, x.length ≠ T.inputBound → T.eval x w = []
  body : ∃ k : Kernel, Correct k T ∧ unfoldBook c.1 c.2 = k.stream T.coinCount T.inputBound

theorem project {T : Stage} {c : Call} (v : Uses h V T c)
    (b : Codec β) (f : α × ProgramAt p t → List Bool → Option β)
    (ok : ∀ a F w, w.length = T.coinCount →
      T.eval ((compressed h V).code.enc (a,images F (V.pk a) (V.ct a))) w = b.put (f (a,F) w))
    (x w : List Bool) (l : w.length = T.coinCount) :
    eval x (Assembler.decode ((scan h V).link T.coinCount t c)).gates w =
      (FinitePE.stage (external V t) b T.coinCount f).eval x w := by
  obtain ⟨k,g,q⟩ := v.body
  have n := v.input.trans (compressed_width h V)
  rw [n] at q
  rw [(scan h V).link_ok (scan_valid h V) g n v.reject q x w l]
  cases e : (V.external t).get x with
  | some v =>
    obtain ⟨a,F⟩ := v
    rw [←(get_some _ _ _).mp e,submit_ok,stage_eval]
    exact ok _ _ _ l
  | none =>
    have a : ¬ Scan.done ((scan h V).filter (pass h V) t x) := by
      intro g
      obtain ⟨a,F,rfl⟩ := accepted h V g
      rw [Codec.get_enc] at e; contradiction
    simp only [Scan.submit,a,FinitePE.stage,e,Option.bind]
    rfl

end View
end ExpLUTSaved.Uniform.Depth

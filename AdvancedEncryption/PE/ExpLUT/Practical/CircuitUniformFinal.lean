import PE.ExpLUT.Practical.CircuitUniformPhase
import PE.ExpLUT.Practical.CircuitUniformResize

/-! Dec is generated from an unbounded unary depth and uses the original
public codec and the actual decryption of the resized core. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Depth
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 300000
set_option maxRecDepth 6000
open Batch FinitePE
open SigabaNeo.Tape.Reject (msbBits length_msbBits)
variable {i j m n a b z u v t r : ℕ} {s : Mem}

open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet ExpLUTSaved.Uniform.EncNet
open ExpLUTSaved.Uniform.DecNet
open Compact SigabaNeo.Lattices
variable {p : Params} {S : Type} {G H : Ctx S} {α β : Type}
variable (h : FinitePE.Fits p)

open Turing.MultiTapeTM
namespace Final

abbrev Data (p : Params) := (PK p × Key p × CT p) × Reg p
def input := View.compressed h (cipher h)
noncomputable def post (v : Data p) : Option Bool :=
  some (decrypt h v.1.1 (expandBox v.2.2.1) (expandBox v.2.2.2) v.1.2.1 v.1.2.2)
noncomputable def terminal := FinitePE.stage (input h) bit 0 (fun v _ => post h v)

def budget := pkRead p + (p.keyLength*qRead p+ctRead p) + regCost p +
  verifyCost (input h).bits + planFee p + 1

def plan : Build (initial 0 (input h).bits) (budget h) (Encoded bit)
    (fun t => ((input h).get t.2.val).bind (post h)) := by
  apply Build.bind (EncNet.parse ((decParser h).prod (regParser h))) (se _)
  intro D _ a w
  apply Build.purePlan
  obtain ⟨_,r,v⟩ := decryptNet h w.1.1 w.1.2.2 w.1.2.1 (restoreBox w.2.2.1) (restoreBox w.2.2.2)
  exact ⟨_,r,bitParser.out v⟩

def decCall : Call := (once 0 (input h).bits (Kernel.of (emit (plan h))),0)
theorem uses : View.Uses h (cipher h) (terminal h) (decCall h) := by
  refine ⟨rfl,?_,Kernel.of (emit (plan h)),end_correct (S := terminal h) (plan h)
    (fun _ => rfl),once_stream _ _ _ _⟩
  intro x w ne
  simp only [terminal,FinitePE.stage,invalid (input h) x ne,Option.bind]
  rfl

def generate (t : ℕ) := (View.scan h (cipher h)).link 0 t (decCall h)

theorem generate_pt : ComputableTidilyInPolyTime (generate h) encUnary encBits :=
  (View.scan h (cipher h)).link_pt (ComputableTidilyInPolyTime.const 0)
    ComputableTidilyInPolyTime.id' (ComputableTidilyInPolyTime.const _)

theorem correct (H : FinitePE.Fits (atDepth p t)) (x w : List Bool) (l : w.length = 0) :
    eval x (Assembler.decode (generate h t)).gates w = (ExpLUTSaved.DecNet.stage H).eval x w := by
  let f : (PK p × Key p × CT p) × ProgramAt p t → List Bool → Option Bool :=
    fun a _ => some (FinitePE.decrypt H a.1.1 a.2 a.1.2.1 a.1.2.2)
  refine View.project h (cipher h) (uses h) bit f ?_ x w l
  intro a F y _
  change (FinitePE.stage (input h) bit 0 (fun z _ => post h z)).eval
    ((input h).code.enc (a,images F a.1 a.2.2)) y = _
  rw [stage_eval]
  let A : Pair p := evaluate (p := atDepth p t) a.1 a.2.2 F
  let B : Pair p := evaluate (p := atDepth p t) a.1 0 F
  exact congrArg (fun b => bit.put (some b)) (decrypt_pack h a.1 a.2.2 A B a.2.1)

theorem timed_dec : Timed encUnary (generate h) := timed (generate_pt h)
end Final
end ExpLUTSaved.Uniform.Depth

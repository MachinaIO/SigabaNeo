import PE.ExpLUT.Practical.CircuitUniformLayouts
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Portable
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open Batch Batch.Macro
open Turing.MultiTapeTM ComputableTidilyInPolyTime
open ExpLUTSaved.Recipe (Table)
open Assembler (Op truth)
variable {A B : Type} {E : A ↪ List Bool} {F : B ↪ List Bool}

namespace Size
variable {a b c d e : ℕ} {m n r u v : ℕ → ℕ}
local notation "cn" => PolyCost.const

open Depth (View master cipher regCode)
variable {P : ℕ → Params} (H : ∀ i, FinitePE.Fits (P i))

theorem scan {X : ℕ → Type} (V : ∀ i, View (P i) (X i))
    (f : PolyCost (fun i => (V i).code.bits) 0)
    (x : PolyCost (fun i => (View.budget (H i) (V i))) 0)
    (y : PolyCost (fun i => (View.fieldsCode (H i) (V i)).bits) 0) :
    Short encScan (fun i => View.scan (H i) (V i)) 0 := by
  have q : PolyCost (fun i => (regCode (H i)).bits) 0 := bounded H (fun _ h => (regCode h).bits)
  have c : PolyCost (fun i => (View.seed (H i)).length) 0 :=
    q.mono fun i => ((regCode (H i)).code.length _).le
  have l := bounded H (fun p _ => p.ell+1)
  have r := bounded H (fun p _ => ((Depth.field p.w).vec p.W).bits)
  have k : Short encKernel (fun i => Kernel.of (Uniform.emit (View.engine (H i) (V i)))) 0 :=
    kernel x (radius (cn 0) y x) q (fun i => limits_emit (View.engine (H i) (V i)))
  exact pair (unary f) (pair (unary l) (pair (unary r) (pair (tape c) k)))

theorem master_size : Short encScan (fun i => View.scan (H i) (master (H i))) 0 :=
  scan H (fun i => master (H i))
    (bounded H (fun _ h => (master h).code.bits))
    (bounded H (fun _ h => View.budget h (master h)))
    (bounded H (fun _ h => (View.fieldsCode h (master h)).bits))

theorem cipher_size : Short encScan (fun i => View.scan (H i) (cipher (H i))) 0 :=
  scan H (fun i => cipher (H i))
    (bounded H (fun _ h => (cipher h).code.bits))
    (bounded H (fun _ h => View.budget h (cipher h)))
    (bounded H (fun _ h => (View.fieldsCode h (cipher h)).bits))

theorem dec_size : Short encBlock (fun i => (⟨0,(Depth.Final.input (H i)).bits,
    Kernel.of (Uniform.emit (Depth.Final.plan (H i)))⟩ : Block)) 0 :=
  program (cn 0) (bounded H (fun _ h => (Depth.Final.input h).bits))
    (bounded H (fun _ h => Depth.Final.budget h)) (cn 1)
    (fun i => limits_emit (Depth.Final.plan (H i)))

end Size
end ExpLUTSaved.Uniform.Portable

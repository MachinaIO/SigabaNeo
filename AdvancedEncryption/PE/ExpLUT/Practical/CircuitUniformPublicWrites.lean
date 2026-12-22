import PE.ExpLUT.Practical.CircuitUniformRelocation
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
variable {a b c d i j m n r u v : A → ℕ}

open Depth (Num Emits Copies)
variable {bs : A → List Bool} {k : A → Kernel}

theorem public_pt (p : Num E d) (h : ComputableTidilyInPolyTime bs E encBits) :
    ComputableTidilyInPolyTime (fun t => Param.load (d t) (bs t)) E encOps := by
  simp only [Param.load_eq]
  apply mapWithInput (f := fun t i => Param.constant (d t+i) ((bs t).getD i false))
    (range.comp (length_bits_comp h))
  have b := (bitsGetD false).comp (prod (h.comp (fst _ encUnary)) (snd E _))
  have c : ComputableTidilyInPolyTime (fun a : Bool => Recipe.table fun _ _ => a)
      encBool encTruth := of_finite _
  exact makeBin (const 0) (const 0) (c.comp b) (unary_add.comp (prod (p.comp (fst _ _)) (snd _ _)))

theorem install_pt (a : Num E m) (b : Num E n) (l : ComputableTidilyInPolyTime bs E encBits)
    (u : ComputableTidilyInPolyTime k E encKernel) :
    ComputableTidilyInPolyTime (fun t => Param.install (m t) (n t) (bs t) (k t)) E encKernel := by
  have s := public_pt (unary_add.comp (prod (unary_add.comp (prod a b)) (const 1))) l
  exact (prod (listAppend' s (Kernel_ops.comp u)) (prod (Kernel_flag.comp u)
    (Kernel_out.comp u))).of_enc_eq (fun _ => rfl)

end ExpLUTSaved.Uniform.Portable

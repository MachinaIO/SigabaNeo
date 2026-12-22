import PE.ExpLUT.Practical.CircuitUniformBook

/-! The scheduling compiler is one polynomial-time TM even when the
prepared kernels, tape dimensions, affine offsets and retry count all
vary. The output bits include every gate, address and truth table. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Batch
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
open ExpLUTSaved.Recipe (Body Table Source Step)
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

namespace Macro
open Turing.MultiTapeTM ComputableTidilyInPolyTime
abbrev encAddr := encPair encUnary (encPair encUnary (encPair encUnary encUnary))
abbrev encAtom := encPair encBits encAddr
abbrev encCode := encList encAtom
abbrev encBook := encPair (encPair encUnary (encPair encUnary encUnary))
  (encPair encCode (encPair encCode encCode))

@[fun_prop] theorem unary_pt : ComputableTidilyInPolyTime Assembler.unary encUnary encBits :=
  bitsAppend (bitsReplicate true) (const [false])

theorem addr_pt :
    ComputableTidilyInPolyTime (fun x : Addr × ℕ × ℕ => addr x.1 x.2.1 x.2.2)
      (encPair encAddr (encPair encUnary encUnary)) encUnary := by
  unfold addr
  fun_prop

theorem atom_pt : ComputableTidilyInPolyTime
    (fun x : (ℕ × ℕ) × Atom => atom x.1.1 x.1.2 x.2)
    (encPair (encPair encUnary encUnary) encAtom) encBits := by
  unfold atom
  exact bitsAppend (by fun_prop) (unary_pt.comp (addr_pt.comp (prod (by fun_prop) (by fun_prop))))

theorem render_pt :
    ComputableTidilyInPolyTime (fun x : Code × ℕ × ℕ => render x.1 x.2.1 x.2.2)
      (encPair encCode (encPair encUnary encUnary)) encBits := by
  apply flatMapToBitsWithInput (enc := encAtom)
  · fun_prop
  · exact atom_pt.comp (prod (by fun_prop) (by fun_prop))

abbrev encCall := encPair encBook encUnary

theorem repeat_pt :
    ComputableTidilyInPolyTime (fun x : Book × ℕ =>
      (List.range x.2).reverse.flatMap (fun j => render x.1.2.2.1 x.2 j))
      encCall encBits := by
  apply flatMapToBitsWithInput (enc := encUnary)
  · exact (listReverse _).comp (range.comp (by fun_prop))
  · exact render_pt.comp (prod (by fun_prop) (prod (by fun_prop) (by fun_prop)))

theorem initial_pt : ComputableTidilyInPolyTime (fun x : Book × ℕ => render x.1.2.1 x.2 x.2)
    encCall encBits :=
  render_pt.comp (prod (by fun_prop) (prod (by fun_prop) (by fun_prop)))

theorem final_pt : ComputableTidilyInPolyTime (fun x : Book × ℕ => render x.1.2.2.2 x.2 0)
    encCall encBits :=
  render_pt.comp (prod (by fun_prop) (prod (by fun_prop) (const 0)))

theorem unfold_pt :
    ComputableTidilyInPolyTime (fun x : Book × ℕ => unfoldBook x.1 x.2) encCall encBits := by
  unfold unfoldBook
  exact bitsAppend (bitsAppend (bitsAppend (const Assembler.Op.start.tag) initial_pt) repeat_pt) final_pt

theorem gen_pt :
    ComputableTidilyInPolyTime (fun x : Book × ℕ => gen x.1 x.2) encCall encBits := by
  have a : ComputableTidilyInPolyTime (fun x : Book × ℕ => x.1.1.1+x.1.1.2.1*x.2)
      encCall encUnary := by fun_prop
  have b : ComputableTidilyInPolyTime (fun x : Book × ℕ => x.1.1.2.2) encCall encUnary := by fun_prop
  have l := length_bits_comp unfold_pt
  refine bitsAppend (bitsAppend (unary_pt.comp a) (unary_pt.comp ?_)) unfold_pt
  exact unary_add.comp (prod (unary_add.comp (prod (unary_add.comp (prod a b)) (const 1))) l)

end Macro
end ExpLUTSaved.Uniform.Batch

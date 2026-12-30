import SigabaNeoStd.Lattices.GPU.Run.Check
import SigabaNeoStd.Lattices.GPU.Run.Words
import SigabaNeoStd.Lattices.GPU.Decode.Pack

/-! PTX equivalence of `packPolyCoeffs`, the encoding of a message bit as plus or minus one eighth
of the 32-bit torus. -/
namespace SigabaNeo.Lattices.GPU
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front
  Lachesis.Exec

private theorem kernel_ok : KernelOk packPolyCoeffs_prog.decoded packPolyCoeffs_kernel.body
    "tfhe_pack_poly_coeffs_param_0" "tfhe_pack_poly_coeffs_param_1" "tfhe_pack_poly_coeffs_param_2"
    "tfhe_pack_poly_coeffs_param_3" "tfhe_pack_poly_coeffs_param_4" "tfhe_pack_poly_coeffs_param_5" := by
  check_abi packPolyCoeffs_prog packPolyCoeffs_kernel

/-- Output word of the kernel for the input word `a`. -/
def packWord (a : UInt64) : UInt64 := if a = 0 then 3758096384 else 536870912

theorem pack_terminates (inViews : Fin 1 → ByteArray) (hsz : ∀ i, (inViews i).size = 8 * 1) :
    ptxSemantics.Terminates packPolyCoeffs_prog (some singleThreadPtxConfig) [] 1 1 inViews
      (fun _ => 8) ByteArray.empty (fun _ => 8 * 1) (fun _ => 8) 0 [] 0
      (fun _ => ofWords 1 (fun _ => packWord (wordAt (inViews 0) 0))) := by
  refine terminates_of_reach kernel_ok (N := 1) [] inViews hsz
    (fun _ => packWord (wordAt (inViews 0) 0)) _ (ofWords_size _ _) (ofWords_get _ _) ?_
  intro T _ _ P WL pA iD oD inA outA X st h
  have hr : RdG P WL (inA 0) (wordAt (inViews 0) 0) := by simpa using X.rd 0 0 (by decide)
  have hw : WrG P WL outA 0 := by simpa using X.wr 0 (by decide)
  generalize wordAt (inViews 0) 0 = a at *
  obtain ⟨s1, r1, h1⟩ := h.block X.code 11 [iD, oD, inA 0, a, outA]
    [(10, outA), (8, packWord a)] rfl
    ⟨X.p1, X.p2, X.inD 0, hr, X.outD, rfl, congrArg some (by
      unfold packWord
      by_cases h : a = 0 <;> simp [h]), trivial⟩
  obtain ⟨s2, r2, h2⟩ := h1.store X.code 0 rfl rfl rfl hw
  exact ⟨s2, 12, _, r1.andThen r2, h2, rfl⟩

end SigabaNeo.Lattices.GPU

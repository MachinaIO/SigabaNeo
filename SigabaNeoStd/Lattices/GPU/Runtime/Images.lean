import SigabaNeoStd.GPU.PTX.EntryText

/-!
# Lattice kernels in the runtime module

Each literal is extracted from the same PTX module for all runtime shapes.
The decoder proofs consume the isolated entry with its dependencies.
A certificate selects named artifacts from this module. Registering a name
carries no execution or law claim.
-/
namespace SigabaNeo.Lattices.GPU.Runtime
open SigabaNeo.Hardware

-- runtime.ptx sha256 dbbd58df2efcc46293efdc3c38199ca4452efa3bb178399d436e4ddfa5fc06e7
def MatrixAddText : String :=
  ptx_entry "lattice_rt_matrix_add" from (include_str ".." / "cuda" / "generated" / "runtime.ptx")
def matrixAddArt : Artifact := ⟨"lattice_rt_matrix_add", MatrixAddText.toUTF8⟩
def MatrixSubText : String :=
  ptx_entry "lattice_rt_matrix_sub" from (include_str ".." / "cuda" / "generated" / "runtime.ptx")
def matrixSubArt : Artifact := ⟨"lattice_rt_matrix_sub", MatrixSubText.toUTF8⟩
def MatrixNegText : String :=
  ptx_entry "lattice_rt_matrix_neg" from (include_str ".." / "cuda" / "generated" / "runtime.ptx")
def matrixNegArt : Artifact := ⟨"lattice_rt_matrix_neg", MatrixNegText.toUTF8⟩
def MatrixScaleText : String :=
  ptx_entry "lattice_rt_matrix_scale" from (include_str ".." / "cuda" / "generated" / "runtime.ptx")
def matrixScaleArt : Artifact := ⟨"lattice_rt_matrix_scale", MatrixScaleText.toUTF8⟩
def SelectText : String :=
  ptx_entry "lattice_rt_select" from (include_str ".." / "cuda" / "generated" / "runtime.ptx")
def selectArt : Artifact := ⟨"lattice_rt_select", SelectText.toUTF8⟩
def ExpandSignedText : String :=
  ptx_entry "lattice_rt_expand_signed" from (include_str ".." / "cuda" / "generated" / "runtime.ptx")
def expandSignedArt : Artifact := ⟨"lattice_rt_expand_signed", ExpandSignedText.toUTF8⟩
def MatrixMulText : String :=
  ptx_entry "lattice_rt_matrix_mul" from (include_str ".." / "cuda" / "generated" / "runtime.ptx")
def matrixMulArt : Artifact := ⟨"lattice_rt_matrix_mul", MatrixMulText.toUTF8⟩
def DotText : String :=
  ptx_entry "lattice_rt_dot" from (include_str ".." / "cuda" / "generated" / "runtime.ptx")
def dotArt : Artifact := ⟨"lattice_rt_dot", DotText.toUTF8⟩
def MultiplyMonomialText : String :=
  ptx_entry "lattice_rt_multiply_monomial" from (include_str ".." / "cuda" / "generated" / "runtime.ptx")
def multiplyMonomialArt : Artifact := ⟨"lattice_rt_multiply_monomial", MultiplyMonomialText.toUTF8⟩
def RingAutomorphismText : String :=
  ptx_entry "lattice_rt_ring_automorphism" from (include_str ".." / "cuda" / "generated" / "runtime.ptx")
def ringAutomorphismArt : Artifact := ⟨"lattice_rt_ring_automorphism", RingAutomorphismText.toUTF8⟩
def TransposeText : String :=
  ptx_entry "lattice_rt_transpose" from (include_str ".." / "cuda" / "generated" / "runtime.ptx")
def transposeArt : Artifact := ⟨"lattice_rt_transpose", TransposeText.toUTF8⟩
def SliceText : String :=
  ptx_entry "lattice_rt_slice" from (include_str ".." / "cuda" / "generated" / "runtime.ptx")
def sliceArt : Artifact := ⟨"lattice_rt_slice", SliceText.toUTF8⟩
def ConcatText : String :=
  ptx_entry "lattice_rt_concat" from (include_str ".." / "cuda" / "generated" / "runtime.ptx")
def concatArt : Artifact := ⟨"lattice_rt_concat", ConcatText.toUTF8⟩
def ExtractCoefficientText : String :=
  ptx_entry "lattice_rt_extract_coefficient" from (include_str ".." / "cuda" / "generated" / "runtime.ptx")
def extractCoefficientArt : Artifact := ⟨"lattice_rt_extract_coefficient", ExtractCoefficientText.toUTF8⟩
def LiftToConstPolyText : String :=
  ptx_entry "lattice_rt_lift_to_const_poly" from (include_str ".." / "cuda" / "generated" / "runtime.ptx")
def liftToConstPolyArt : Artifact := ⟨"lattice_rt_lift_to_const_poly", LiftToConstPolyText.toUTF8⟩
def PackPolyCoeffsText : String :=
  ptx_entry "lattice_rt_pack_poly_coeffs" from (include_str ".." / "cuda" / "generated" / "runtime.ptx")
def packPolyCoeffsArt : Artifact := ⟨"lattice_rt_pack_poly_coeffs", PackPolyCoeffsText.toUTF8⟩
def NttText : String :=
  ptx_entry "lattice_rt_ntt" from (include_str ".." / "cuda" / "generated" / "runtime.ptx")
def nttArt : Artifact := ⟨"lattice_rt_ntt", NttText.toUTF8⟩
def ProjectText : String :=
  ptx_entry "lattice_rt_project" from (include_str ".." / "cuda" / "generated" / "runtime.ptx")
def projectArt : Artifact := ⟨"lattice_rt_project", ProjectText.toUTF8⟩
def IntegersText : String :=
  ptx_entry "lattice_rt_integers" from (include_str ".." / "cuda" / "generated" / "runtime.ptx")
def integersArt : Artifact := ⟨"lattice_rt_integers", IntegersText.toUTF8⟩
def BasisText : String :=
  ptx_entry "lattice_rt_basis" from (include_str ".." / "cuda" / "generated" / "runtime.ptx")
def basisArt : Artifact := ⟨"lattice_rt_basis", BasisText.toUTF8⟩
def GadgetDecomposeText : String :=
  ptx_entry "lattice_rt_gadget_decompose" from (include_str ".." / "cuda" / "generated" / "runtime.ptx")
def gadgetDecomposeArt : Artifact := ⟨"lattice_rt_gadget_decompose", GadgetDecomposeText.toUTF8⟩
def UniformResidueSampleText : String :=
  ptx_entry "lattice_rt_uniform_residue_sample" from (include_str ".." / "cuda" / "generated" / "runtime.ptx")
def uniformResidueSampleArt : Artifact := ⟨"lattice_rt_uniform_residue_sample", UniformResidueSampleText.toUTF8⟩
def UniformIntervalSampleText : String :=
  ptx_entry "lattice_rt_uniform_interval_sample" from (include_str ".." / "cuda" / "generated" / "runtime.ptx")
def uniformIntervalSampleArt : Artifact := ⟨"lattice_rt_uniform_interval_sample", UniformIntervalSampleText.toUTF8⟩
def CbdSampleText : String :=
  ptx_entry "lattice_rt_cbd_sample" from (include_str ".." / "cuda" / "generated" / "runtime.ptx")
def cbdSampleArt : Artifact := ⟨"lattice_rt_cbd_sample", CbdSampleText.toUTF8⟩
def GaussianSampleText : String :=
  ptx_entry "lattice_rt_gaussian_sample" from (include_str ".." / "cuda" / "generated" / "runtime.ptx")
def gaussianSampleArt : Artifact := ⟨"lattice_rt_gaussian_sample", GaussianSampleText.toUTF8⟩

def WindowDotText : String :=
  ptx_entry "lattice_rt_window_dot" from (include_str ".." / "cuda" / "generated" / "runtime.ptx")
def windowDotArt : Artifact := ⟨"lattice_rt_window_dot", WindowDotText.toUTF8⟩
def WidenAddText : String :=
  ptx_entry "lattice_rt_widen_add" from (include_str ".." / "cuda" / "generated" / "runtime.ptx")
def widenAddArt : Artifact := ⟨"lattice_rt_widen_add", WidenAddText.toUTF8⟩
def WideLtText : String :=
  ptx_entry "lattice_rt_wide_lt" from (include_str ".." / "cuda" / "generated" / "runtime.ptx")
def wideLtArt : Artifact := ⟨"lattice_rt_wide_lt", WideLtText.toUTF8⟩
def BitCountText : String :=
  ptx_entry "lattice_rt_bit_count" from (include_str ".." / "cuda" / "generated" / "runtime.ptx")
def bitCountArt : Artifact := ⟨"lattice_rt_bit_count", BitCountText.toUTF8⟩

def images : List Artifact :=
  [matrixAddArt, matrixSubArt, matrixNegArt, matrixScaleArt, selectArt, expandSignedArt,
   matrixMulArt, dotArt, multiplyMonomialArt, ringAutomorphismArt, transposeArt,
   sliceArt, concatArt, extractCoefficientArt, liftToConstPolyArt, packPolyCoeffsArt,
   nttArt, projectArt, integersArt, basisArt, gadgetDecomposeArt,
   uniformResidueSampleArt, uniformIntervalSampleArt, cbdSampleArt, gaussianSampleArt,
   windowDotArt, widenAddArt, wideLtArt, bitCountArt]

end SigabaNeo.Lattices.GPU.Runtime

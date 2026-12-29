import PE.ExpLUT.Component
import SigabaNeoStd.Circuit.Ops.Words

/-! # Shared word laws used by the ExpLUT run proofs -/

namespace AdvancedCryptography.ExpLUT.Arch

export SigabaNeo.Circuit.Ops (coins_zero eval_coins ofBits_lt bitsBE_succ length_bitsBE
  ofBits_bitsBE_of_lt bitsBE_ofBits length_chunks lt_of_mem_chunks all_chunks wordIn_single
  unchunk_chunks chunks_unchunk length_unchunk natsToBits_bitsToNats length_bitsToNats
  length_natsToBits lt_of_mem_bitsToNats unchunk_one_bitsToNats length_fit fit_of_length all_fit
  forall_lt_fit_bitsToNats encodeTuple_cons encodeTuple_nil length_frameBits write_array
  write_array' read_array)

end AdvancedCryptography.ExpLUT.Arch

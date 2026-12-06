import PE.RingBTVW.Family.Machines
import PE.RingBTVW.Relaxed
import PE.Utils.PublicHeader

/-! # Public Ring-BTVW implementation at each security index -/

namespace AdvancedEncryption.RingBTVW.Family

open SigabaNeo AdvancedEncryption.PE AdvancedEncryption.PE.BranchingProgram

variable (n : ℕ)

/-- The public parameter word is the actual family header at index `n`. -/
noncomputable def publicImplementation : Impl PE.sig :=
  PublicHeader.impl PUniv params (familyParams n) (implementation n)

end AdvancedEncryption.RingBTVW.Family

import PE.ExpLUT.Dims
import PE.ExpLUT.Impl.Parse.Dims

/-!
# The dimensions of the `ParseInst` machine

The formulas of `SigabaNeo.ComponentMachines.ExpLUTParse` (`NF`, `KF`, `mbF`, `addrF`, `RF`) are the
dimensions `Dim.dims S k` of the ExpLUT instance; every identity below holds by unfolding.
-/

namespace AdvancedCryptography.ExpLUT.Red.ParseInstTM

open SigabaNeo.ComponentMachines.ExpLUTParse

theorem dims_N (S k : ℕ) : (Dim.dims S k).N = NF S k := rfl

theorem dims_K (S k : ℕ) : (Dim.dims S k).K = KF S k := rfl

theorem dims_mb (S k : ℕ) : (Dim.dims S k).mb = mbF S k := rfl

theorem dims_b (S k : ℕ) : (Dim.dims S k).b = addrF S := rfl

/-- The rows of an instance word. -/
theorem RF_eq (S k : ℕ) :
    RF S k = (Dim.dims S k).mb + (Dim.dims S k).K + 1 +
      (Dim.dims S k).K * ((Dim.dims S k).b * 2) + (Dim.dims S k).K * ((Dim.dims S k).b * 2) := rfl

end AdvancedCryptography.ExpLUT.Red.ParseInstTM

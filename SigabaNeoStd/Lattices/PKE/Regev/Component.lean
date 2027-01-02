import SigabaNeoStd.Circuit.PowerOfTwo.Component
import SigabaNeoStd.Circuit.Ops.BitQuery

/-! # Regev bit embedding and decoding -/

namespace SigabaNeo.Lattices.PKE.Regev

open SigabaNeo.Circuit SigabaNeo.Circuit.Ops SigabaNeo.Circuit.PowerOfTwo

/-- `MaskDot⟨m, w⟩`: `v = Σ_i r_i b_i + μ ⌊2^w / 2⌋ mod 2^w`, for bits `r_i` and `μ`. -/
def MaskDot : Component where
  name := "MaskDot"
  params := ["m", "w"]
  inputs := [pt "b" "m" "w", pt "r" "m" 1, pt "mu" 1 1]
  outputs := [pt "v" 1 "w"]
  meaning ps xs _ :=
    let m := par ps 0; let w := par ps 1
    let b := port xs 0; let r := port xs 1; let μ := elem xs 2
    [[(sumRange m (fun i => r.getD i 0 * b.getD i 0) + μ * (2 ^ w / 2)) % 2 ^ w]]

/-- `Decrypt⟨n, w⟩`: bit `w - 1` of `v - Σ_j s_j u_j + ⌊2^w / 4⌋ mod 2^w`. -/
def Decrypt : Component where
  name := "Decrypt"
  params := ["n", "w"]
  inputs := [pt "s" "n" "w", pt "u" "n" "w", pt "v" 1 "w"]
  outputs := [pt "mu" 1 1]
  meaning ps xs _ :=
    let n := par ps 0; let w := par ps 1
    let s := port xs 0; let u := port xs 1; let v := elem xs 2
    let d := sumRange n (fun j => s.getD j 0 * u.getD j 0) % 2 ^ w
    [[((v + (2 ^ w - d) + 2 ^ w / 4) % 2 ^ w).testBit (w - 1) |>.toNat]]

end SigabaNeo.Lattices.PKE.Regev

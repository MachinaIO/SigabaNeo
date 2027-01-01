import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ScalarCompare
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ScalarCoinSites

/-!
# Coin comparison in the white sampler
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Scalar.Compare
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 62000
set_option maxHeartbeats 20000000

/-- PCs 2171 to 2204 of `white_kernel`. -/
def white : Site := ⟨Coin.white,Lex.whiteCoin,Cutoff.whiteCall,Depot.white⟩

theorem white_code : Code white white_kernel :=
  ⟨Coin.white_code,Coin.white_after,Lex.whiteCoin_code,Depot.white_in,rfl,rfl,rfl,rfl,rfl⟩

/-! ## PCs and registers -/

/-- The first PC, the final PC, the flag and the bounds of the written registers. -/
theorem white_layout : white.coin.pc = 2171 ∧ white.stop = 2205 ∧ white.flag = 2009 ∧
    white.coin.low+1742 = 1999 ∧ white.coin.low+1759 = 2016 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

/-! ## The comparisons -/

variable {lanes x y z : ℕ} {args : List ℕ} {heap : List Alloc}
  {t : Lanes lanes x y z} {M N : Mem} {R : WriteSet} {o s : Thread}
  {g bucket p a b e : ℕ}

/-- The comparison of `white_kernel`, from the return of the cutoff call at
PC 2171 to PC 2205. Register 2009 holds the accept bit. -/
theorem white_run (ret : Cutoff.whiteCall.Output o g bucket s)
    (thr : s.regs 349 = some (786432+96)) (coin : s.regs 350 = some (786432+120))
    (pre : s.regs 257 = some p) (ra : s.regs 647 = some a)
    (rb : s.regs 648 = some b) (rd : s.regs 649 = some e)
    (hp : p < 2^26) (ha : a < 2^64) (hb : b < 2^64) (he : e < 2^64)
    (cut : Depot.Holds Depot.white t Depot.cutWord 6 (Fixed.cutoff g bucket) N)
    (toss : Depot.Holds Depot.white t Depot.coinWord 6 (Coin.value p a b e) N)
    (hR : ∀ l, wrote Depot.white t l → R l) :
    ∃ u, Lane ((shape lanes x y z args heap).prog white_kernel) t R M N s u
        (wrote Depot.white t) ∧
      u.fault = false ∧ u.pc = 2205 ∧
      u.regs 2009 = some (bit (Coin.value p a b e) (Fixed.cutoff g bucket)) ∧
      ∀ r, r < 1999 ∨ 2016 < r → u.regs r = s.regs r :=
  run white_code ret thr coin pre ra rb rd hp ha hb he cut toss hR

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Scalar.Compare

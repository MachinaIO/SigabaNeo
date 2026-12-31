import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ScalarCompare
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ScalarCoinSites

/-!
# The three compiled coin comparisons in white and gadget

Each site joins the certified store block, the certified scan, the cutoff
call before them and the local frame of its copy of the scalar sampler. The
comparison of `white_kernel` ends at PC 2205 and the two of `gadget_kernel`
end at PCs 2471 and 4934.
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

/-- PCs 2437 to 2470 of `gadget_kernel`. -/
def gadgetA : Site := ⟨Coin.gadgetA,Lex.gadgetCoinA,Cutoff.gadget0Call,Depot.gadgetA⟩

theorem gadgetA_code : Code gadgetA gadget_kernel :=
  ⟨Coin.gadgetA_code,Coin.gadgetA_after,Lex.gadgetCoinA_code,Depot.gadgetA_in,
    rfl,rfl,rfl,rfl,rfl⟩

/-- PCs 4900 to 4933 of `gadget_kernel`. -/
def gadgetB : Site := ⟨Coin.gadgetB,Lex.gadgetCoinB,Cutoff.gadget1Call,Depot.gadgetB⟩

theorem gadgetB_code : Code gadgetB gadget_kernel :=
  ⟨Coin.gadgetB_code,Coin.gadgetB_after,Lex.gadgetCoinB_code,Depot.gadgetB_in,
    rfl,rfl,rfl,rfl,rfl⟩

/-! ## PCs and registers -/

/-- The first PC, the final PC, the flag and the bounds of the written registers. -/
theorem white_layout : white.coin.pc = 2171 ∧ white.stop = 2205 ∧ white.flag = 2009 ∧
    white.coin.low+1742 = 1999 ∧ white.coin.low+1759 = 2016 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem gadgetA_layout : gadgetA.coin.pc = 2437 ∧ gadgetA.stop = 2471 ∧ gadgetA.flag = 2230 ∧
    gadgetA.coin.low+1742 = 2220 ∧ gadgetA.coin.low+1759 = 2237 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem gadgetB_layout : gadgetB.coin.pc = 4900 ∧ gadgetB.stop = 4934 ∧ gadgetB.flag = 4440 ∧
    gadgetB.coin.low+1742 = 4430 ∧ gadgetB.coin.low+1759 = 4447 :=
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

/-- The first comparison of `gadget_kernel`, from the return of the cutoff
call at PC 2437 to PC 2471. Register 2230 holds the accept bit. -/
theorem gadgetA_run (ret : Cutoff.gadget0Call.Output o g bucket s)
    (thr : s.regs 570 = some (1572864+96)) (coin : s.regs 571 = some (1572864+120))
    (pre : s.regs 478 = some p) (ra : s.regs 868 = some a)
    (rb : s.regs 869 = some b) (rd : s.regs 870 = some e)
    (hp : p < 2^26) (ha : a < 2^64) (hb : b < 2^64) (he : e < 2^64)
    (cut : Depot.Holds Depot.gadgetA t Depot.cutWord 6 (Fixed.cutoff g bucket) N)
    (toss : Depot.Holds Depot.gadgetA t Depot.coinWord 6 (Coin.value p a b e) N)
    (hR : ∀ l, wrote Depot.gadgetA t l → R l) :
    ∃ u, Lane ((shape lanes x y z args heap).prog gadget_kernel) t R M N s u
        (wrote Depot.gadgetA t) ∧
      u.fault = false ∧ u.pc = 2471 ∧
      u.regs 2230 = some (bit (Coin.value p a b e) (Fixed.cutoff g bucket)) ∧
      ∀ r, r < 2220 ∨ 2237 < r → u.regs r = s.regs r :=
  run gadgetA_code ret thr coin pre ra rb rd hp ha hb he cut toss hR

/-- The second comparison of `gadget_kernel`, from the return of the cutoff
call at PC 4900 to PC 4934. Register 4440 holds the accept bit. -/
theorem gadgetB_run (ret : Cutoff.gadget1Call.Output o g bucket s)
    (thr : s.regs 2780 = some (1835008+96)) (coin : s.regs 2781 = some (1835008+120))
    (pre : s.regs 2688 = some p) (ra : s.regs 3078 = some a)
    (rb : s.regs 3079 = some b) (rd : s.regs 3080 = some e)
    (hp : p < 2^26) (ha : a < 2^64) (hb : b < 2^64) (he : e < 2^64)
    (cut : Depot.Holds Depot.gadgetB t Depot.cutWord 6 (Fixed.cutoff g bucket) N)
    (toss : Depot.Holds Depot.gadgetB t Depot.coinWord 6 (Coin.value p a b e) N)
    (hR : ∀ l, wrote Depot.gadgetB t l → R l) :
    ∃ u, Lane ((shape lanes x y z args heap).prog gadget_kernel) t R M N s u
        (wrote Depot.gadgetB t) ∧
      u.fault = false ∧ u.pc = 4934 ∧
      u.regs 4440 = some (bit (Coin.value p a b e) (Fixed.cutoff g bucket)) ∧
      ∀ r, r < 4430 ∨ 4447 < r → u.regs r = s.regs r :=
  run gadgetB_code ret thr coin pre ra rb rd hp ha hb he cut toss hR

/-- The frames of the two comparisons of `gadget_kernel` share no byte. -/
theorem gadget_apart {t' : Lanes lanes x y z} {l : Loc} (h : wrote Depot.gadgetA t l) :
    ¬wrote Depot.gadgetB t' l :=
  fun h' => (wrote_iff.mp h).frame Depot.gadget_names (wrote_iff.mp h')

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Scalar.Compare

import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormVFrame
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.PairStores

/-! # Warp addresses and control predicates of the shared-memory exchange -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Pass (Saved liveAt)


set_option maxRecDepth 16384
set_option maxHeartbeats 4500000


variable {i : ℕ}

theorem skip_eq (_h : i < 256) :
    bit (Cmp.ne.on 32 true ((i &&& 31)%2^32) 0) = skipStore i := by
  rw [show (31:ℕ) = 2^5-1 from rfl,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega)]
  have e := follower (k:=i%32) (by omega)
  rw [taken_bit] at e
  exact congrArg bit e

theorem address_eq (h : i < 256) :
    (1024+((((i%2^32) >>> 1) &&& 2147483632)%2^32))%2^32 = storeAt i := by
  let check (j : Fin 256) := (1024+((((j.val%2^32) >>> 1) &&& 2147483632)%2^32))%2^32 ==
    storeAt j
  have e : ∀ j, check j = true := by unfold check; decide +kernel
  exact beq_iff_eq.mp (e ⟨i,h⟩)

theorem load_eq (h : i < 256) : (1024+(i <<< 4)%2^32)%2^32 = loadAt i := by
  unfold loadAt
  rw [Nat.shiftLeft_eq]
  omega

theorem greater (h : i < 256) {k : ℕ} (hk : k < 256) :
    Cmp.gt.on 32 false i k = decide (k < i) := by
  simp only [Cmp.on,Bool.false_eq_true,ite_false,Cmp.test,
    Nat.mod_eq_of_lt (by omega : i < 2^32),Nat.mod_eq_of_lt (by omega : k < 2^32),Int.ofNat_lt]

theorem test_skip : taken (skipStore i) = decide (i%32 ≠ 0) := taken_bit _
theorem test_tree : taken (noTree i) = decide (31 < i) := taken_bit _
theorem test_post : taken (noPost i) = decide (i ≠ 0) := taken_bit _

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV

import SigabaNeoStd.Lattices.GPU.Trapdoor.Ballot
import SigabaNeoStd.Lattices.GPU.Trapdoor.Proposal
import SigabaNeoStd.GPU.PTX.Block.Conditions

/-! # The first set bit of a proposal, including the no-bucket sentinel -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Candidate

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

/-- The bucket is selected by the first sixteen bits, least significant first. -/
def bitsOf (w : ℕ) : Fin 16 → Bool := fun i => w.testBit i.val

def low (w : ℕ) : ℕ := (AluOp.and 32).apply [(AluOp.cvt 32 64 false).apply [w],65535]

/-- The leading-bit scan of the reversed low bits. -/
def scan (w : ℕ) : ℕ := Lanes.index (low w)

/-- The predicate of the sentinel branch. -/
def far (w : ℕ) : ℕ := (AluOp.setp .gt 32 false).apply [scan w,15]

theorem low_test (w j : ℕ) : (low w).testBit j = (decide (j < 16) && w.testBit j) := by
  change ((w % 2^64 % 2^32 &&& 65535) % 2^32).testBit j = _
  rw [show (65535 : ℕ) = 2^16-1 from rfl,Nat.testBit_mod_two_pow,Nat.testBit_and,
    Nat.testBit_two_pow_sub_one,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases h : j < 16
  · simp [h,show j < 32 by omega,show j < 64 by omega]
  · simp [h]

theorem scan_none {w : ℕ} (none : bucket (bitsOf w) = none) : scan w = 2^32-1 := by
  have clear : low w = 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [low_test]
    by_cases h : j < 16
    · have t : w.testBit j = false := by
        by_contra hit
        have : ∃ i, bitsOf w i = true := ⟨⟨j,h⟩,by simpa [bitsOf] using hit⟩
        simp [bucket,this] at none
      simp [t]
    · simp [h]
  rw [scan,clear]
  rfl

theorem scan_some {w : ℕ} {b : Fin 16} (some : bucket (bitsOf w) = some b) :
    scan w = b.val := by
  obtain ⟨hit,below⟩ := (bucket_eq_some _ _).mp some
  have hb := b.isLt
  apply Lanes.index_eq (v:=low w) (by omega)
  · rw [low_test]
    simpa [hb,bitsOf] using hit
  intro j hj
  rw [low_test]
  have lt : j < 16 := hj.trans hb
  simpa [lt,bitsOf] using below ⟨j,lt⟩ hj

theorem far_none {w : ℕ} (none : bucket (bitsOf w) = none) : far w = 1 := by
  unfold far
  rw [scan_none none]
  rfl

theorem far_some {w : ℕ} {b : Fin 16} (some : bucket (bitsOf w) = some b) : far w = 0 := by
  have hb := b.isLt
  unfold far
  rw [scan_some some]
  simp only [AluOp.apply,Cmp.on,Cmp.test]
  simp
  omega


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Candidate

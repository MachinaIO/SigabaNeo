import PE.ExpLUT.Practical.IR.Isolation
import PE.ExpLUT.Practical.Reliability.CalendarDecrypt

/-! A packed decryption lowering with arbitrary input keys and ciphertexts. Each cell uses a single-lane multiply and subtract. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

namespace Tiles
open Reliability.CalendarTape.Block PackedRing
set_option maxRecDepth 3000

/-- Shift the view to the active polynomial. This is a view of the
packed array and requires no additional allocation. -/
def point (x : Memory) (i : ℕ) : Memory := fun a => x (PackedRing.offset false i 0 0 + a)

theorem shift (x : Memory) (i : ℕ) :
    PackedRing.read false (point x i) 0 = PackedRing.read false x i := by
  funext t j
  unfold PackedRing.read point PackedRing.offset
  rw [show (i*width false+0)*N+0+((0*width false+index false t)*N+j) =
    (i*width false+index false t)*N+j by ring]

theorem move {n : ℕ} {a : Fin n → R calendar} {x : Memory} (hx : Many x a) (i : Fin n) :
    Many (point x i.val) (fun _ : Fin 1 => a i) := by
  intro j
  rw [show j.val = 0 by omega,shift]
  exact hx i

def cell (u v : Memory) (z : Memory) (i : Fin calendar.keyLength) :=
  mac false true 0 1 z (point u i.val) (point v i.val)

theorem cell_ok {u v z : Memory} {a b : Key calendar} {x : R calendar}
    (ha : Many u a) (hb : Many v b) (hz : One z x) (i : Fin calendar.keyLength) :
    One (cell u v z i) (x-negacyclicMul (a i) (b i)) := by
  have h := subtract (by decide : 1 ≤ 295) hz (move ha i) (move hb i)
  rw [Fin.sum_univ_one] at h
  exact h

def contract (K : PK calendar) (C : CT calendar) (u v : Memory) :=
  let z := op false true 0 (single false C.2.1) (single false (K.2.1 1))
  (List.finRange calendar.keyLength).foldl (cell u v) z

theorem contract_ok (K : PK calendar) (C : CT calendar)
    {u v : Memory} {a b : Key calendar} (ha : Many u a) (hb : Many v b) :
    One (contract K C u v) (innerProduct K C b a).coeffs := by
  have h := debit One (cell u v) (fun i => negacyclicMul (a i) (b i))
    (fun _ _ hz i => cell_ok ha hb hz i)
    (minus_eq (single_one C.2.1) (single_one (K.2.1 1)))
  simp only [innerProduct,Negacyclic.coeffs_sub,Negacyclic.coeffs_sum,
    Negacyclic.coeffs_mul]
  exact h

theorem recover {v : RingOf calendar} {z : Memory} (h : One z v.coeffs) :
    testBit z = roundBit calendar_fits v := by
  rw [read_bit h,Negacyclic.ofCoeffs_coeffs]
  rfl
end Tiles

end
end AdvancedEncryption.ExpLUT.Practical.IR

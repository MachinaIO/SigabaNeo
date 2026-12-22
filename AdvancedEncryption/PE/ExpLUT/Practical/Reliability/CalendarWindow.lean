import PE.ExpLUT.Practical.Reliability.CalendarScalar
import PE.ExpLUT.Practical.Reliability.TrapTape

/-! Exact conversion of a contiguous store interval to the generic finite scalar-draw API. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Window
open IntegerTable

/-- Slices of a packet store. Addresses are words. Lengths count
scalar reservations, each occupying all 128 triples. -/
def bits (l : List Packet) (j n : ℕ) := slot (tape l) (j*64) (n*db)

theorem width : db = 384*64 := by rfl

theorem length (l : List Packet) (j n : ℕ) (h : j+n*384 ≤ l.length) :
    (bits l j n).length = n*db := by
  rw [bits,slot,List.length_take,List.length_drop,tape_size,width]
  omega

theorem take (l : List Packet) (j m n : ℕ) :
    (bits l j (m+n)).take (m*db) = bits l j m := by
  rw [bits,bits,slot,slot,List.take_take,min_eq_left (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))]

theorem drop (l : List Packet) (j m n : ℕ) :
    (bits l j (m+n)).drop (m*db) = bits l (j+m*384) n := by
  rw [bits,bits,slot,slot,List.drop_take,List.drop_drop,Nat.add_mul m n db,
    Nat.add_sub_cancel_left,width]
  rw [show (j+m*384)*64 = j*64+m*(384*64) by ring]

theorem inside (l : List Packet) (j n : ℕ)
    (i : Fin n) :
    slot (bits l j n) (i.val*db) db = bits l (j+i.val*384) 1 := by
  have hi : i.val + 1 ≤ n := i.isLt
  have hs : bits l j n = bits l j (i.val+(1+(n-(i.val+1)))) := by
    exact congrArg (bits l j) (by omega)
  rw [hs,slot,drop]
  simpa only [Nat.one_mul] using take l (j+i.val*384) 1 (n-(i.val+1))

theorem scalar (A : Parameters) (ha : Lookup.Sized A) (v : Valid A) (l : List Packet)
    (j : ℕ) (hj : j+384 ≤ l.length) :
    Lookup.read A l j 128 = FiniteSampler.sample (table A v) (bits l j 1) := by
  rw [bits,one_mul]
  exact Lookup.read_eq A ha v _ _ _ hj

theorem block {n : ℕ} (l : List Packet) (j : ℕ) (h : j+n*384 ≤ l.length) (i : Fin n) :
    List.ofFn (BitString.block (BitString.ofList (n*db) (bits l j n)) i : BitString db) =
    bits l (j+i.val*384) 1 :=
  (TrapLaw.whole_block _ (length l j n h) i).symm.trans (inside l j n i)

theorem support (t : Table) (l : List Packet) (j : ℕ) (hj : j+384 ≤ l.length) :
    FiniteSampler.sample t (bits l j 1) ∈ (BlockSampler.draw t).support := by
  rw [← FiniteSampler.sample_law]
  refine (PMF.mem_support_map_iff _ _ _).mpr ⟨_, BitString.mem_support_uniformList_iff.mpr ?_,rfl⟩
  simpa only [one_mul, db] using length l j 1 (by simpa using hj)

variable {ι α : Type} [Fintype ι]

/-- All lanes have fixed addresses. A row trial is independent of how
many triples are actually used by other lanes in the batch. -/
theorem rows (A : ι → Parameters) (v : ∀ i, Valid (A i)) (ha : ∀ i, Lookup.Sized (A i))
    (order : ι ≃ Fin (Fintype.card ι)) (out : ℤ → α) (l : List Packet) (j : ℕ)
    (h : j+Fintype.card ι*384 ≤ l.length) :
    gather (fun i : ι => (Lookup.read (A i) l (j+(order i).val*384) 128).map out) =
    (FiniteSampler.Draw.rows order db fun i => Option.map out ∘
      FiniteSampler.sample (table (A i) (v i))).read (bits l j (Fintype.card ι)) := by
  dsimp only [FiniteSampler.Draw.rows,Function.comp_apply]
  refine congrArg gather ?_
  funext i
  rw [block l j h,scalar _ (ha i) (v i) _ _ (by have := (order i).isLt; omega)]

#print axioms rows
#print axioms support
end Window

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

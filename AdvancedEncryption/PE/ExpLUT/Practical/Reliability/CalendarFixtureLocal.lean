import PE.ExpLUT.Practical.Reliability.CalendarFixtureStore

/-! Each generated lane recomputes every word of its local array. Show that this is a valid packed refill even when a sibling is redrawn. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
set_option autoImplicit false
namespace Fixture
open Bus
set_option maxRecDepth 3200

def localWord (r : ℕ) (ids : Ids) (s : Domain) (a : Region) (i : ℕ)
    (trial : ℕ → ℕ × ℕ) : Heap := fun w =>
  let d := w/a.width
  let j := w%a.width
  let t := trial d
  let pos := a.base+((i*a.draws+d)*128+t.2)*a.width
  .ready (generated r ids s (pos+t.1+j))

variable {r : ℕ} {a : Region} {i : ℕ} {s : Domain}
theorem words_eq (ids : Ids) (trial : ℕ → ℕ × ℕ)
    (hi : i < a.jobs)
    (ha : ∀ d : Fin a.draws, (a.shifted (trial d).1).Fits (limit r s))
    (ht : ∀ d : Fin a.draws, (trial d).2 < 128) :
    a.represents (Bus.stage (service r ids).view s)
      (localWord r ids s a i trial) 0 i (fun d => trial d) := by
  intro d j
  have hc := Region.last_bound (ha d) hi d.isLt (ht d)
  have hj : (a.shifted (trial d.val).1).address i d (trial d).2 + j.val < limit r s :=
    (Nat.add_lt_add_left j.isLt _).trans_le hc
  have hw : 0 < a.width := (ha d).1
  have he : a.pos 0 d j = a.width*d.val+j.val := by
    rw [Region.pos,Region.offset,Nat.zero_mul,zero_add,Nat.mul_comm d.val]
  rw [Region.value,fetch _ _ _ hj,localWord,he]
  simp only [Nat.mul_add_div hw,Nat.div_eq_of_lt j.isLt,add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt]
  have hv : a.base+((i*a.draws+d.val)*128+(trial d).2)*a.width+(trial d).1+j.val =
      (a.shifted (trial d.val).1).address i d (trial d).2 + j.val := by
    simp only [Region.shifted,Region.address,Region.stride]
    ring
  rw [hv]

theorem below (hr : r=1 ∨ r=23 ∨ r=64) (h : a.Fits (limit r s)) (hi : i<a.jobs)
    (d : Fin a.draws) (j : Fin a.width) {t : ℕ} (ht : t<128) :
    a.base+((i*a.draws+d.val)*128+t)*a.width+j.val < 2^64 := by
  have ha := Region.last_bound h hi d.isLt ht
  have he : a.base+((i*a.draws+d.val)*128+t)*a.width = a.address i d t := by
    rw [Region.address,Region.stride];ring
  rw [he]
  exact ((Nat.add_lt_add_left j.isLt _).trans_le ha).trans (configuration hr s)

#print axioms words_eq
#print axioms below

end Fixture

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

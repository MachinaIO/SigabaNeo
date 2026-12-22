import PE.ExpLUT.Practical.Reliability.CalendarFixtureGrid
import PE.ExpLUT.Practical.Reliability.CalendarFixturePublication

/-! The uint64 launch guard and the two possible orderings of status aggregation and lane publication. -/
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

namespace Grid
variable {a : Region} {L n : ℕ}
def accepted (a : Region) (L : ℕ) :=
  a.base<L ∧ a.jobs ≤ (L-a.base)/(128*a.width*a.draws)

theorem fits (hw : 0<a.width) (hd : 0<a.draws) (hn : 0<a.jobs) :
    accepted a L ↔ a.Fits L := by
  have hy : 0 < 128*a.width*a.draws := by positivity
  unfold accepted Region.Fits Region.stride
  rw [Nat.le_div_iff_mul_le hy,
    show a.jobs*(128*a.width*a.draws) = a.jobs*a.draws*(128*a.width) by ac_rfl]
  have : 0 < a.jobs*a.draws*(128*a.width) := by positivity
  omega

theorem range (h : a.Fits L) (hn : n ≤ a.jobs) (hl : L*8<2^64) :
    n*8<2^64 ∧ 128*a.width*a.draws ≤ L ∨ a.jobs=0 := by
  obtain ⟨hw,hd,hh⟩ := h
  by_cases hz : a.jobs=0
  · exact Or.inr hz
  have h1 : 0 < a.jobs := by omega
  have h2 : 0 < 128*a.width*a.draws := by positivity
  unfold Region.stride at hh
  rw [show a.jobs*a.draws*(128*a.width) = a.jobs*(128*a.width*a.draws) by ac_rfl] at hh
  have hx := Nat.mul_le_mul_left a.jobs (show 1 ≤ 128*a.width*a.draws from h2)
  have hy := Nat.mul_le_mul_right (128*a.width*a.draws) (show 1 ≤ a.jobs from h1)
  omega

def Covers (xs : List (Worker n)) := ∀ w, w ∈ xs

theorem covered {xs : List (Worker n)} (h : Covers xs) (i : Fin n) :
    i ∈ xs.map job :=
  List.mem_map.mpr ⟨worker i,h _,address i⟩

theorem once {xs : List (Worker n)} (h : xs.Nodup) :
    (xs.map job).Nodup := h.map (tasks n).injective

theorem fallback (hn : n ≤ 60*32768) (f : Fin n → ℕ) (hf : ∀ i, f i ≤ 4)
    {xs : List (Worker n)} (h : xs.Nodup) :
    ((xs.map job).map f).sum ≤ 4*n ∧ ((xs.map job).map f).sum < 2^31 :=
  Flags.increment n hn f hf _ (once h)

variable {α : Type}
theorem publication (cut : Fin n → Bool) (f : Fin n → Option α)
    (xs ys : List (Worker n)) (buffer : Fin n → α)
    (hx : Covers xs) (hy : Covers ys) :
    Flags.output cut f (xs.map job) (ys.map job) buffer = gather f :=
  Flags.finished cut f _ _ buffer (covered hx) (covered hy)

#print axioms fits
#print axioms range
#print axioms fallback
#print axioms publication
end Grid

end Fixture

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

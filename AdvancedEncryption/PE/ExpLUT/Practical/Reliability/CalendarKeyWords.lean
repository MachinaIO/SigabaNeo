import PE.ExpLUT.Practical.Reliability.CalendarProjections

/-! Replay of signed extension tiles from accepted indexed words, including the five candidate cursor and the 64-bit encoding range. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Block
open PackedRing
set_option maxRecDepth 3000
abbrev Samples := Fin Cursor.slotCount → ℤ
def toResidues (x : Samples) := fun i => Extension.encode calendar (x i)
def vector (x : Samples) := Extension.inflate calendar (toResidues x)
def restricted (v : Key calendar) := ∀ j i, zabs (v j i) ≤ calendar.keyCutoff

/-- Retain signed extension coefficients up to the encoding launch. -/
def sample (r : ℕ) (l : List Packet) : Option Samples :=
  Batch.queued (Equiv.refl (Fin Cursor.slotCount)) 640
    (fun i => Batch.extension Extension.long.cutoff (Cursor.fetch r l i))
    fun _ z => some z

theorem sample_eq (r : ℕ) (l : List Packet) :
    sample r l = gather (fun i => (Cursor.tryFive r l i).join) := by
  rw [sample,Batch.queued_eq]
  simp only [Batch.extension_slot]
  refine congrArg gather (funext fun i => ?_)
  cases (Cursor.tryFive r l i).join <;> rfl

theorem sample_map (r : ℕ) (l : List Packet) :
    (sample r l).map toResidues = Batch.extensions r l := by
  rw [sample_eq,Batch.extensions_eq]
  exact Signed.gather_map _ (fun _ => Extension.encode calendar)

theorem run_limit (lim count : ℕ) (probe : ℕ → Option (Option ℤ)) (fuel j : ℕ) (z : ℤ)
    (h : Cursor.run lim count probe fuel j = some (some z)) : z.natAbs ≤ lim := by
  induction fuel generalizing j with
  | zero => rw [Cursor.run] at h;split at h <;> cases h
  | succ n ih =>
    rw [Cursor.run] at h
    split at h
    · cases h
    split at h
    · cases h
    · exact ih _ h
    split at h
    · exact ih _ h
    · rename_i hx
      cases Option.some.inj (Option.some.inj h)
      exact not_lt.mp (mt (Cursor.outside_iff _ _).mpr hx)

variable {r : ℕ} {l : List Packet} {x : Samples}

theorem sample_limit (hs : sample r l = some x) (i : Fin Cursor.slotCount) :
    (x i).natAbs ≤ 2610114297 := by
  rw [sample_eq] at hs
  have h := GeneratedKey.gather_at _ hs i
  have hj (v : Option (Option ℤ)) (z : ℤ) (he : v.join = some z) : v = some (some z) := by
    cases v with
    | none => cases he
    | some u => exact congrArg some he
  have ht := hj (Cursor.tryFive r l i) (x i) h
  exact run_limit Extension.long.cutoff 5 _ 640 0 (x i) ht

theorem exact_int (hs : sample r l = some x) (i : Fin Cursor.slotCount) :
    (toResidues x i).valMinAbs = x i := by
  let _ : NeZero calendar.q := ⟨calendar_fits.hq.ne'⟩
  have hv := sample_limit hs i
  have hq : 2*2610114297 < calendar.q := by decide +kernel
  rw [ZMod.valMinAbs_spec,Set.mem_Ioc]
  exact ⟨rfl,by omega,by omega⟩

theorem bounded_vector (hs : sample r l = some x) : restricted (vector x) :=
  Extension.inflate_bounded _ (fun i => by rw [exact_int hs];exact sample_limit hs i)

variable {k : ℕ}

def keyTile (v : Key calendar) (pos : Fin k → Col) :=
  signedBatch false (fun j i => (v (pos j) i).valMinAbs)

theorem keyTile_eq {v : Key calendar} (hv : restricted v) (pos : Fin k → Col) :
    Many (keyTile v pos) (fun j => v (pos j)) := by
  intro j
  have he := signedBatch_eq false (fun j i => (v (pos j) i).valMinAbs) j (by
    intro i
    have bound (z : ℤ) (hz : z.natAbs ≤ 2610114297) : |z| < 2^63 := by rw [abs_lt];omega
    exact bound _ (hv (pos j) i))
  have hh : (fun i : Fin N => ((v (pos j) i).valMinAbs : ZMod (modulus false))) = v (pos j) :=
    funext fun i => ZMod.coe_valMinAbs _
  rw [hh] at he
  exact he

theorem replay (hs : sample r l = some x) (j : Col) (h : ¬j.val < calendar.W*calendar.mB)
    (i : Fin calendar.n) :
    (vector x j i).valMinAbs = x (Extension.indexOf calendar j h i) := by
  rw [vector,Extension.inflate,dite_eq_right h]
  exact exact_int hs _

#print axioms sample_map
#print axioms replay
#print axioms bounded_vector
end Block

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

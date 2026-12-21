import PE.ExpLUT.Practical.Reliability.CalendarOffsets

/-! Bound the public, error, secret, extension and per-column read reservations of the calendar engine. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Bus
open Call
set_option maxRecDepth 2600

namespace Region
variable {r : ℕ}

/-- All preflight ranges and all their narrower replay slices. A wide
public polynomial spans two consecutive narrow slots. -/
theorem publicFits (r : ℕ) {j count : ℕ} (h : j+count ≤ 467887) :
    (unit (left+j*narrowWords) (count*491520)).Fits (limit r .setup) := by
  rw [unit_fits,limit,sizes.1]
  change 100034150400 + j*62914560 + count*491520*128 ≤ _
  omega

theorem trapFits (r : ℕ) {i : ℕ} (h : i < 265) :
    (triple (i*30*noise) (30*32768)).Fits (limit r .setup) := by
  rw [triple_fits,limit,sizes.1]
  unfold noise gaussianWords
  omega

theorem secretFits (r : ℕ) : (unit 0 32768).Fits (limit r .enc) := by
  rw [unit_fits,limit,sizes.2.1]
  decide

theorem errorsFit (r : ℕ) {j count : ℕ} (h : j+count ≤ 118376) :
    (triple (errors+j*noise) (count*32768)).Fits (limit r .enc) := by
  rw [triple_fits,limit,sizes.2.1]
  unfold errors uniformWords noise gaussianWords
  omega

theorem preflight_ranges (r : ℕ) :
    (unit (anchors+2*295*narrowWords) (295*491520*2)).Fits (limit r .setup) ∧
    (unit message ((compact-message)/narrowWords*491520)).Fits (limit r .setup) ∧
    (unit compact (2*blocks*491520*2)).Fits (limit r .setup) ∧
    (triple errors ((encWords-errors)/gaussianWords)).Fits (limit r .enc) := by
  exact ⟨publicFits r (j:=855) (count:=590) (by decide),
    publicFits r (j:=1445) (count:=5642) (by decide),
    publicFits r (j:=7087) (count:=460800) (by decide),
    errorsFit r (j:=0) (count:=118376) (by decide)⟩

theorem extensionFits (r : ℕ) (c : Fin 5) {base jobs : ℕ}
    (h : base+jobs*384 ≤ E) :
    (triple (candidateStart c r+base) jobs).Fits (limit r .key) := by
  rw [triple_fits,limit]
  have hr := (between (r:=r) c ⟨8797921738751,by decide⟩).1
  change candidateStart c.val r + 8797921738751 < keyWords r at hr
  unfold E at h
  omega

theorem extension_range {base jobs : ℕ} (h : base < E) :
    jobs ≤ (E-base)/384 ↔ base+jobs*384 ≤ E := by
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 384)];omega

theorem column_limit (row : Fin 256) (t : Fin r) :
    columnBase r row t+B ≤ limit r .key := by
  have h := (inside row t ⟨7801405439,by decide⟩).2
  change columnBase r row t+7801405439 < columnEnd r at h
  rw [limit,keyWords]
  unfold B
  omega

theorem column_ranges (row : Fin 256) (t : Fin r) :
    let j := columnBase r row t
    (triple j (295*32768)).Fits (limit r .key) ∧
    (triple (j+295*noise) (295*32768)).Fits (limit r .key) ∧
    (pair (j+2*295*noise) (15*32768)).Fits (limit r .key) := by
  have h := column_limit row t
  dsimp only
  rw [triple_fits,triple_fits,pair_fits]
  unfold B at h
  unfold noise gaussianWords
  omega

#print axioms preflight_ranges
#print axioms extensionFits
#print axioms column_ranges
end Region
end Bus

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

import PE.ExpLUT.Practical.Correctness.Canonical

/-! Lossless exchange of all four serialized programs. The reader rejects non-Boolean bytes and any noncanonical command stream before issuing a gate. -/
namespace AdvancedEncryption.ExpLUT.Practical.Correctness.Listing
open SigabaNeo Cslib Cslib.Probability SigabaNeo.Lattices Compact PreimageSampling
open FinitePE BlockSampler CoinLoader ExpLUTSaved.Uniform
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3600
variable {p : Params}

/-- One byte per Boolean. This format is for program files. The coin
interface uses independent, tightly packed MSB-first bytes. -/
abbrev Media := StageId → ByteArray

def put (f : Files) : Media := fun j =>
  ((f j).map fun b => if b then (1 : UInt8) else 0).toByteArray

def extract (x : Media) : Files := fun j =>
  (x j).data.toList.map fun b => b == 1

def same (x y : Media) :=
  x .setup == y .setup && x .keyGen == y .keyGen &&
  x .enc == y .enc && x .dec == y .dec

def read (x : Media) : Option Files :=
  let f := extract x
  if same (put f) x && validFiles f then some f else none

theorem extract_put (f : Files) : extract (put f) = f := by
  funext j
  simp only [extract,put,List.toList_data_toByteArray,List.map_map]
  have a : (fun b : UInt8 => b == 1) ∘ (fun b : Bool => if b then (1 : UInt8) else 0) = id := by
    funext b
    cases b <;> rfl
  rw [a,List.map_id]

theorem same_iff (x y : Media) : same x y = true ↔ x = y := by
  simp only [same,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨a,b⟩,c⟩,d⟩
    funext j
    cases j <;> assumption
  · rintro rfl
    exact ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩

theorem read_iff (x : Media) (f : Files) :
    read x = some f ↔ x = put f ∧ ∀ j, Canonical (f j) := by
  simp only [read]
  constructor
  · split
    · rename_i h
      simp only [Bool.and_eq_true,same_iff,validFiles_iff] at h
      intro e
      cases e
      exact ⟨h.1.symm,h.2⟩
    · simp
  · rintro ⟨rfl,h⟩
    rw [extract_put,ite_eq_left (by rw [Bool.and_eq_true,same_iff,validFiles_iff]; exact ⟨rfl,h⟩)]

theorem read_put {f : Files} (h : validFiles f = true) :
    read (put f) = some f := (read_iff _ _).mpr ⟨rfl,(validFiles_iff _).mp h⟩

theorem size_put (f : Files) (j : StageId) : (put f j).size = (f j).length := by
  rw [← ByteArray.size_data,← Array.length_toList,put,List.toList_data_toByteArray,List.length_map]

theorem unique {f g : Files} (e : put f = put g) : f = g := by
  rw [← extract_put f,e,extract_put]

#print axioms read_iff
#print axioms size_put
#print axioms unique

end AdvancedEncryption.ExpLUT.Practical.Correctness.Listing

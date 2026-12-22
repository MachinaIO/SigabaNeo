import PE.ExpLUT.Practical.PackedRing.Physical

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
variable {high inv : Bool} {l : ℕ} {x : Row} {order : List ℕ}

/-- One lane-local iteration between two barriers. -/
def writePair (m : ℕ) (inv high : Bool) (b l : ℕ) (x : Row) (j : ℕ) : Row :=
  let k := lowIndex (localLog high l) j
  let y := butterfly m inv high b l x j
  Function.update (Function.update x k y.1) (k+2^localLog high l) y.2

def Visits (order : List ℕ) := order.Nodup ∧ ∀ j, j ∈ order ↔ j < 1024

theorem natural_order : Visits (List.range 1024) :=
  ⟨List.nodup_range, fun _ => List.mem_range⟩

theorem pair_else (hl : l < levels high) (hj : j < 1024)
    (hn : thread (localLog high l) i ≠ j) :
    writePair m inv high b l x j i = x i := by
  rw [writePair,Function.update_of_ne,Function.update_of_ne]
  · exact fun h => hn (single_writer (logs hl).1 hj (Or.inl h))
  · exact fun h => hn (single_writer (logs hl).1 hj (Or.inr h))

theorem pair_here (hl : l < levels high) (hi : i < 2048)
    (he : thread (localLog high l) i = j) :
    writePair m inv high b l x j i = gpuStage m inv high b l x i := by
  obtain ⟨_,he'⟩ := pair_owner (logs hl).1 hi
  rw [he] at he'
  simp only [writePair,gpuStage,he]
  rcases he' with h|h
  · rw [h,Function.update_of_ne (by have : 0 < 2^localLog high l := (by positivity); omega),
      Function.update_self,ite_eq_left rfl]
  · rw [h,Function.update_self,ite_eq_right (by have : 0 < 2^localLog high l := (by positivity); omega)]

theorem stage_reads {y : Row} (hl : l < levels high) (hi : i < 2048)
    (he : ∀ u < 2048, thread (localLog high l) u = thread (localLog high l) i → x u = y u) :
    gpuStage m inv high b l x i = gpuStage m inv high b l y i := by
  have hj := (pair_owner (logs hl).1 hi).1
  obtain ⟨hu,hv,_⟩ := pair_index (logs hl).1 hj
  simp only [gpuStage,butterfly,he _ hu (single_writer (logs hl).1 hj (Or.inl rfl)),
    he _ hv (single_writer (logs hl).1 hj (Or.inr rfl))]

theorem run_pairs (hl : l < levels high) (hi : i < 2048) (hd : order.Nodup)
    (hv : ∀ j ∈ order, j < 1024) :
    order.foldl (writePair m inv high b l) x i =
      if thread (localLog high l) i ∈ order then gpuStage m inv high b l x i else x i := by
  induction order generalizing x with
  | nil => simp
  | cons j js ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hd
    have hj := hv _ (List.mem_cons_self)
    rw [List.foldl_cons,ih hd (fun u hu => hv u (List.mem_cons_of_mem _ hu))]
    by_cases he : thread (localLog high l) i = j
    · rw [he,ite_eq_right hn,ite_eq_left (List.mem_cons_self),pair_here hl hi he]
    · have hr : gpuStage m inv high b l (writePair m inv high b l x j) i =
          gpuStage m inv high b l x i := by
        apply stage_reads hl hi
        intro u _ hu
        exact pair_else hl hj (hu ▸ he)
      rw [hr,pair_else hl hj he]
      simp only [List.mem_cons,or_iff_right he]

/-- Every serialization of the 256 lanes' four iterations gives the
same barrier snapshot. Pair disjointness also separates all reads. -/
theorem barrier_stage (hl : l < levels high) (hi : i < 2048) (hv : Visits order) :
    order.foldl (writePair m inv high b l) x i = gpuStage m inv high b l x i := by
  rw [run_pairs hl hi hv.1 (fun j h => (hv.2 j).mp h),
    ite_eq_left ((hv.2 _).mpr (pair_owner (logs hl).1 hi).1)]

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing

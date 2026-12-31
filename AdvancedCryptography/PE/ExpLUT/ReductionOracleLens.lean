import PE.ExpLUT.ReductionOracleSizes

/-!
# Lengths and widths of own buffers

`own_of_raw`: the length and width of the own buffer `r.x` are those of the buffer `x` of the own
code at the constants (found with `find?` by `rfl`). The lengths and widths of the buffers that
hold the query and the answer.
-/

set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Red.Oracle

open SigabaNeo (Size)
open SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf

variable (C : Consts)

theorem own_of_raw {x : String} {b : Buffer} (h : ownRaw.buffers.find? (·.name == x) = some b) :
    ownL C (rp ++ x) = b.length.eval C.κ C.oenv ∧ ownW C (rp ++ x) = b.width.eval C.κ C.oenv := by
  have hb : b ∈ ownRaw.buffers := List.mem_of_find?_eq_some h
  have hx : b.name = x := by simpa using List.find?_some h
  have hm : (⟨rp ++ b.name, .const (b.length.eval C.κ C.oenv),
      .const (b.width.eval C.κ C.oenv)⟩ : Buffer) ∈ ownBuffers C := by
    simp only [ownBuffers, ownBufs, List.mem_append, List.mem_map]
    exact Or.inl ⟨b, hb, rfl⟩
  have h1 := ownL_of_mem C hm
  have h2 : ownW C (rp ++ b.name) = b.width.eval C.κ C.oenv := by
    simp [ownW, find_own C _ hm, Size.eval]
  rw [hx] at h1 h2
  exact ⟨by simpa [Size.eval] using h1, h2⟩

theorem raw_q : ownRaw.buffers.find? (·.name == "q") = some ⟨"q", .var "L", .const 1⟩ := by rfl
theorem raw_ql : ownRaw.buffers.find? (·.name == "ql") = some ⟨"ql", .const 1, .var "Wq"⟩ := by rfl
theorem raw_al : ownRaw.buffers.find? (·.name == "al") = some ⟨"al", .const 1, .var "Wq"⟩ := by rfl
theorem raw_ans : ownRaw.buffers.find? (·.name == "ans") = some ⟨"ans", .var "Lans", .const 1⟩ := by
  rfl

theorem ownL_q : ownL C "r.q" = C.L := by
  rw [show "r.q" = rp ++ "q" from rfl, (own_of_raw C raw_q).1]; simp [Size.eval, oenv_L]
theorem ownW_q : ownW C "r.q" = 1 := by
  rw [show "r.q" = rp ++ "q" from rfl, (own_of_raw C raw_q).2]; simp [Size.eval]
theorem ownL_ql : ownL C "r.ql" = 1 := by
  rw [show "r.ql" = rp ++ "ql" from rfl, (own_of_raw C raw_ql).1]; simp [Size.eval]
theorem ownW_ql : ownW C "r.ql" = C.W := by
  rw [show "r.ql" = rp ++ "ql" from rfl, (own_of_raw C raw_ql).2]; simp [Size.eval, oenv_Wq]
theorem ownL_al : ownL C "r.al" = 1 := by
  rw [show "r.al" = rp ++ "al" from rfl, (own_of_raw C raw_al).1]; simp [Size.eval]
theorem ownW_al : ownW C "r.al" = C.W := by
  rw [show "r.al" = rp ++ "al" from rfl, (own_of_raw C raw_al).2]; simp [Size.eval, oenv_Wq]
theorem ownL_ans : ownL C "r.ans" = C.Lans := by
  rw [show "r.ans" = rp ++ "ans" from rfl, (own_of_raw C raw_ans).1]; simp [Size.eval]; rfl
theorem ownW_ans : ownW C "r.ans" = 1 := by
  rw [show "r.ans" = rp ++ "ans" from rfl, (own_of_raw C raw_ans).2]; simp [Size.eval]

theorem ownL_l : ownL C "r.l" = 1 := by
  have h : cbuf "r.l" 1 C.W ∈ ownBuffers C := by simp [ownBuffers]
  have := ownL_of_mem C h
  simpa [cbuf, Size.eval] using this
theorem ownW_l : ownW C "r.l" = C.W := by
  have h : cbuf "r.l" 1 C.W ∈ ownBuffers C := by simp [ownBuffers]
  have h2 := find_own C _ h
  simp only [cbuf] at h2
  simp [ownW, h2, Size.eval]

end AdvancedCryptography.ExpLUT.Red.Oracle

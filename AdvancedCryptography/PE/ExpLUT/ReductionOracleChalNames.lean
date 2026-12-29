import PE.ExpLUT.ReductionOracleChalBufs

/-! # The challenge channel: the names of the scratch buffers and the encoded values -/

set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Oracle.Chal

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf Arch Cslib

variable (C : Consts)

/-- The names of the scratch buffers, independent of the constants. -/
def scrN : List String :=
  (rawNames.map (rp ++ ·)).filter (fun n => !(keptNames.map (rp ++ ·)).contains n) ++ ["r.l"]

/-- The names of the buffers `clear1` zeroes, independent of the constants. -/
def clrN : List String := (scrN).filter fun n => !ansNames.contains n

theorem map_filter_name (l : List Buffer) (p : String → Bool) :
    (l.filter (fun b => p b.name)).map (·.name) = (l.map (·.name)).filter p := by
  rw [List.filter_map]; rfl

theorem scratch_names : (scratch C).map (·.name) = scrN := by
  simp only [scratch, scrN, ownBufs, rawNames, List.map_append, List.map_cons, List.map_nil, cbuf]
  rw [map_filter_name _ (fun n => !(keptNames.map (rp ++ ·)).contains n), List.map_map, List.map_map]
  rfl

theorem clr1_names : (clr1 C).map (·.name) = clrN := by
  simp only [clr1, clrN]
  rw [map_filter_name _ (fun n => !ansNames.contains n), scratch_names C]

/-- The names with a value in the encoding. -/
def valN : List String :=
  ["r.x", "r.xl", "r.iaB", "r.ivB", "r.iad", "r.ivd", "r.iaH", "r.ivH", "r.one", "r.e10",
   "r.e01", "r.g0", "r.g1", "r.Mn", "r.Cn", "r.Kn", "r.oneW", "r.sel", "r.used", "r.xb",
   "r.mpk", "r.ct", "r.Zm", "r.one1", "r.in", "r.inl", "r.il"]

theorem scrN_val : ∀ b ∈ scrN, b ∉ valN := by decide +kernel

theorem fE_none' (inst : Bridge.CInst C.D) (il : ℕ) (st : St C.κ) {b : String} (hb : b ∉ valN) :
    fE C inst il st b = List.replicate (ownL C b) 0 := by
  simp only [valN, List.mem_cons, List.not_mem_nil, or_false, not_or] at hb
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, h27⟩ := hb
  simp [fE, ownVal, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25, h26, h27]

theorem clrN_sub : ∀ b ∈ clrN, b ∈ scrN := fun _ hb => (List.mem_filter.mp hb).1

theorem mem_clrN : "r.ok" ∈ clrN ∧ "r.mu1" ∈ clrN ∧ "r.acc" ∈ clrN ∧ "r.ct2" ∈ clrN ∧
    "r.tt" ∈ clrN ∧ "r.go" ∈ clrN ∧ "r.q" ∈ clrN ∧ "r.ql" ∈ clrN := by decide +kernel

theorem not_mem_clrN : "r.ans" ∉ clrN ∧ "r.al" ∉ clrN ∧ "r.used" ∉ clrN := by decide +kernel

theorem Z_not_scrN : "r.Z" ∉ scrN := by decide +kernel

end AdvancedCryptography.ExpLUT.Red.Oracle.Chal

import PE.ExpLUT.ReductionOracleSelChanTail

/-!
# The selection channel: the interface of the middle used here, and names

`SelMid'` is the statement about the middle of `sel` that the proof of `chanOK_sel` uses. It
differs from `SelMid` (`PE.ExpLUT.ReductionOracleSelIface`) in three points:

* the width hypothesis excludes `r.il`: the encoding writes an arbitrary length `il` there, so
  the hypothesis of `SelMid` cannot be discharged from `fE` (and the width conclusion of `SelMid`
  is false for `r.il`);
* the frame conclusion is over the buffers the middle writes (`selMidWrites`), not over the
  scratch buffers: the tail reads `go` and `xb2`, and the final store keeps `r.ans` (after the
  unpacked key) and `r.l`, all scratch buffers that the middle does not write;
* there is no width conclusion (the tail only reads buffers whose contents are known).

The middle writes exactly the buffers `selMidWrites` (by inspection of `ownRaw`'s `sel`).
-/

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Oracle

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf Cslib Arch Dim

/-- The buffers the middle of `sel` writes. -/
def selMidWrites : List String :=
  ["r.mpk2", "r.hh2", "r.ct2", "r.Z2", "r.x1", "r.hs0", "r.hs1", "r.hbz", "r.r1", "r.g2", "r.g3",
   "r.cb", "r.Cm", "r.VA", "r.big2", "r.Gc", "r.big"]

/-- **The middle of `sel`**, as used by `chanOK_sel`: from contents `F0` with the instance, the
constants and the attribute bytes `xb` (and every other scratch buffer zero), the middle draws the
selection coins `cs` and leaves the public key and the ciphertext of the reduction's view
`redView … cs` in `mpk2`, `ct2`, the programming rows in `Z2`, changes only the buffers
`selMidWrites` and keeps the lengths. -/
def SelMid' : Prop :=
  ∀ (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm) (env : String → ℕ)
    (inst : Bridge.CInst C.D) (F0 : String → List ℕ) (s : Store) (xb : List ℕ),
    1 ≤ C.κ → WideEnough C →
    (∀ b ∈ ownNames C, (F0 b).length = ownL C b) →
    (∀ b ∈ ownNames C, b ≠ "r.il" → ∀ v ∈ F0 b, v < 2 ^ ownW C b) →
    F0 "r.iaB" = (instCoefs C.D inst).getD 0 [] → F0 "r.ivB" = (instCoefs C.D inst).getD 1 [] →
    F0 "r.iad" = (instCoefs C.D inst).getD 2 [] → F0 "r.ivd" = (instCoefs C.D inst).getD 3 [] →
    F0 "r.iaH" = (instCoefs C.D inst).getD 4 [] → F0 "r.ivH" = (instCoefs C.D inst).getD 5 [] →
    F0 "r.one" = coefsOf C.D 1 → F0 "r.e10" = coefsL C [1, 0] → F0 "r.e01" = coefsL C [0, 1] →
    F0 "r.g0" = gRow C 0 → F0 "r.g1" = gRow C 1 →
    (∀ b ∈ scratchNames C, b ∉ ["r.q", "r.ql", "r.ok", "r.go", "r.xb2"] →
      F0 b = List.replicate (ownL C b) 0) →
    F0 "r.xb2" = xb → xb.length = C.κ → (∀ v ∈ xb, v < 256) →
    ∃ G : List Bool → String → List ℕ,
      (Node.run (rcircuit C A kA a) kA HB (.seq (selMid C)) env (Eg C F0 ++ s.prefixed ap)).run =
        (BitString.uniformList (selN C.D C.κ (floodBits C.S C.κ))).map
          (fun cs => some (Eg C (G cs) ++ s.prefixed ap)) ∧
      ∀ cs, cs.length = selN C.D C.κ (floodBits C.S C.κ) →
        G cs "r.mpk2" = coefsL C (mpkList (redView C.D C.κ C.S (floodBits C.S C.κ) inst
          (fun t => xb.getD t 0) cs).1) ∧
        G cs "r.ct2" = coefsL C (ctList (redView C.D C.κ C.S (floodBits C.S C.κ) inst
          (fun t => xb.getD t 0) cs).2) ∧
        G cs "r.Z2" = zmOf C cs ∧
        (∀ b ∈ ownNames C, b ∉ selMidWrites → G cs b = F0 b) ∧
        (∀ b ∈ ownNames C, (G cs b).length = ownL C b)

/-! ### Names -/

/-- The names of the scratch buffers, without the constants. -/
def scrL : List String :=
  (rawNames.map (rp ++ ·)).filter (fun n => !(keptNames.map (rp ++ ·)).contains n) ++ ["r.l"]

/-- The names of the buffers `clear1` zeroes, without the constants. -/
def clrL : List String := scrL.filter fun n => !ansNames.contains n

variable (C : Consts)

theorem scratchNames_eq : scratchNames C = scrL := by
  simp only [scratchNames, scratch, scrL, ownBufs, rawNames, List.map_append, List.map_cons,
    List.map_nil, cbuf]
  congr 1

theorem clr1Names_eq : (clr1 C).map (·.name) = clrL := by
  rw [clrL, ← scratchNames_eq C, scratchNames, clr1, List.filter_map]
  rfl

theorem scr_not_val : ∀ b ∈ scrL, b ∉ valNames := by decide +kernel

theorem writes_clr : ∀ b ∈ selMidWrites, b ∈ clrL := by decide +kernel

theorem head_clr : ∀ b ∈ ["r.q", "r.ql", "r.ok", "r.go", "r.xb2"], b ∈ clrL := by decide +kernel

theorem ans_not_clr : ∀ b ∈ ansNames, b ∉ clrL := by decide +kernel

theorem kept_not_clr : ∀ b ∈ ["r.mpk", "r.ct", "r.Zm", "r.xb", "r.sel", "r.Z", "r.Mn", "r.zw"],
    b ∉ clrL := by decide +kernel

theorem scr_of_clr {b : String} (h : b ∈ clrL) : b ∈ scrL := (List.mem_filter.mp h).1

end AdvancedCryptography.ExpLUT.Red.Oracle

end

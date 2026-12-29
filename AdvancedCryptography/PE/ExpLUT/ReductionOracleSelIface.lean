import PE.ExpLUT.ReductionOracleSizes
import PE.ExpLUT.HidingCoins

/-!
# The selection channel: the split of the own algorithm `sel`

The body of `ownNode C "sel"` is a sequence of 31 nodes (`selNodes`): the head (`DecodeAttr`,
`AndNot`: `ok`, `xb2`, `go`), the middle (`selMid`, 22 nodes: the coins and the view `view2` at
`redPub`, `redCore` in `mpk2`, `ct2`, `Z2`) and the tail (`Unpack` of the answer, the four `Mux`,
`Or`, the length). `SelMid` states what the middle computes; it is proved in
`PE.ExpLUT.ReductionOracleSelMid*`.
-/

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Oracle

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf Cslib Arch Dim

variable (C : Consts)

/-- The nodes of the own algorithm `sel`. -/
def selNodes : List Node :=
  match ownNode C "sel" with
  | .seq ns => ns
  | _ => []

/-- The head: `DecodeAttr`, `AndNot`. -/
def selHead : List Node := (selNodes C).take 2

/-- The middle: the coins and the view. -/
def selMid : List Node := ((selNodes C).drop 2).take 22

/-- The tail: the answer, the state, the length. -/
def selTail : List Node := (selNodes C).drop 24

/-- The names of the scratch buffers. -/
def scratchNames : List String := (scratch C).map (·.name)

/-- **The middle of `sel`**: from contents `F0` with the instance, the constants and the attribute
bytes `xb` (and every other scratch buffer zero), the middle draws the selection coins `cs` and
leaves the public key and the ciphertext of the reduction's view `redView … cs` in `mpk2`, `ct2`,
the programming rows in `Z2`, changes only scratch buffers and keeps the lengths and widths. -/
def SelMid : Prop :=
  ∀ (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm) (env : String → ℕ)
    (inst : Bridge.CInst C.D) (F0 : String → List ℕ) (s : Store) (xb : List ℕ),
    1 ≤ C.κ → WideEnough C →
    (∀ b ∈ ownNames C, (F0 b).length = ownL C b) →
    (∀ b ∈ ownNames C, ∀ v ∈ F0 b, v < 2 ^ ownW C b) →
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
        (∀ b ∈ ownNames C, b ∉ scratchNames C → G cs b = F0 b) ∧
        (∀ b ∈ ownNames C, (G cs b).length = ownL C b) ∧
        (∀ b ∈ ownNames C, ∀ v ∈ G cs b, v < 2 ^ ownW C b)

end AdvancedCryptography.ExpLUT.Red.Oracle

end

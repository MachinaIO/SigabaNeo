import PE.ExpLUT.RunBlockSteps

/-!
# The scalar schedule of a block product

All positions in the following schedule are coefficient indices within x1.
The two source rings are staged at 56N and 57N. The normalized answer is
at 52N. The coefficient at 60N provides a persistent zero.
-/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim

def ix (b : ℕ) (ts : List (String × Size) := []) : Index := ⟨.mul (.const b) "N", ts⟩
def extra (b : ℕ) (c : Size) (ts : List (String × Size) := []) : Index :=
  ⟨.add (.mul (.const b) "N") c, ts⟩

def wipe (u : Units) (b : ℕ) (sz : Size) : Node :=
  let r := ix b [("fi",1)]
  repeatNode "fi" sz [instr u .sub r r r]

def load (u : Units) (src : ℕ) : List Node :=
  [wipe u 0 (.mul 8 "N"),
   repeatNode "fj" "fb" [repeatNode "fi" "fm"
     [instr u .add (ix src [("fj","fm"),("fi",1)]) (ix 60) (ix 0 [("fj","fp"),("fi",1)])]]]

def atSlot (b : ℕ) (j : String) : Index := ix b [(j,"fp"),("fi",1)]

def feed (u : Units) (inv : Bool) (src dst : ℕ) : Node :=
  let a := atSlot dst "fk"
  let b := atSlot src "fj"
  let terms : List (String × Size) :=
    if inv then [("fi",1)] else [("fk","fs"),("fi",1)]
  repeatNode "fi" "fp" [instr u .add a b (ix 36 terms), instr u .add a b (extra 36 "fp" terms)]

def pull (u : Units) (inv : Bool) (dst : ℕ) : Node :=
  let source := if inv then ix 36 [("fk","fs"),("fi",1)] else extra 36 "fp" [("fi",1)]
  repeatNode "fi" "fp" [instr u .add source (ix 60) (atSlot dst "fk")]

def pass (u : Units) (inv : Bool) (src dst : ℕ) : Node :=
  let r := atSlot dst "fk"
  repeatNode "fk" "ft"
    [repeatNode "fi" "fp" [instr u .sub r r r],
     repeatNode "fj" "ft" [feed u inv src dst, pull u inv dst]]

def grid (u : Units) : Node :=
  let r := ix 36 [("fi",1),("fj",1)]
  repeatNode "fi" "fp" [repeatNode "fj" "fp"
    [instr u .mul (atSlot 8 "fk") (ix 16 [("fk","fp"),("fj",1)]) (ix 32),
     instr u .add r (ix 32) r]]

def pointwise (u : Units) : Node :=
  repeatNode "fk" "ft" [wipe u 36 (.mul 2 "fp"), grid u,
    repeatNode "fi" "fp"
      [instr u .add (ix 36 [("fi",1)]) (extra 36 "fp" [("fi",1)]) (atSlot 24 "fk")]]

def scatter (u : Units) : Node :=
  let r := ix 52 [("fk","fm"),("fi",1)]
  repeatNode "fk" "ft" [repeatNode "fi" "fa"
    [instr u .sub (atSlot 8 "fk") (extra 8 "fa" [("fk","fp"),("fi",1)]) (ix 32),
     instr u .add r (ix 32) r]]

def reduce3 (u : Units) : Node :=
  let r := ix 52 [("fi",1)]
  repeatNode "fi" "N" [
    instr u .sub r (ix 53 [("fi",1)]) (ix 32),
    instr u .add (ix 32) (ix 54 [("fi",1)]) r]

def normalize (u : Units) : Node :=
  let r := ix 52 [("fi",1)]
  repeatNode "fj" "flg" [repeatNode "fi" "N" [instr u .half r r r]]

def schedule (u : Units) : List Node :=
  [instr u .sub (ix 60) (ix 60) (ix 60)] ++
  load u 56 ++ [pass u false 0 8] ++ load u 57 ++
  [pass u false 0 16, pointwise u, pass u true 24 8, wipe u 52 (.mul 3 "N"),
   scatter u, reduce3 u, normalize u]

variable {D : Dims}
def GridHas (p : Plan) (f : Mem D) (base : ℕ) (x : ℕ → Mem D) : Prop :=
  ∀ k < p.T, Has f (base + k * p.P) p.P (x k)

def Region {R : Type*} (f g : Vec R) (b n c m : ℕ) : Prop :=
  ∀ i, (i < b ∨ b+n ≤ i) → (i < c ∨ c+m ≤ i) → g i = f i

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks

import PE.ExpLUT.Practical.PackedEval.Companion
import PE.ExpLUT.Practical.PackedEval.Sums

namespace AdvancedEncryption.ExpLUT.Practical.PackedEval
open SigabaNeo.Lattices Cslib PackedRing FinitePE
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r t u w : ℕ}
/-- The two public rows plus one row per query. Only a selected
query needs a ciphertext in the logical invariant. -/
abbrev Queries := ℕ → Query
def want (A : State) (r j : ℕ) := if r < 2 then A.1 r j else A.2 j
def Watches (r i : ℕ) := i < 2 ∨ i=r
def Linked (X : Grid) (b r : ℕ) (A : State) :=
  ∀ i, Watches r i → ∀ j < 60, Spectrum false (X i b j) (want A i j)
def Selects (K : Pub) (qs : Queries) (r : ℕ) (C : Cipher) :=
  2 ≤ r → C = ciphertext K (qs (r-2))

variable {K : Pub} {qs : Queries} {C : Cipher} {X : Grid} {A : State}

theorem select_row (hc : Selects K qs r C) (hi : Watches r i) (hn : ¬i < 2) :
    C = ciphertext K (qs (i-2)) := by have he := hi.resolve_left hn;rw [he];exact hc (by omega)

theorem pub_row (hx : Linked X b r A) (hi : i<2) (hj : j<60) :
    Spectrum false (X i b j) (A.1 i j) := by
  have h := hx i (.inl hi) j hj
  rw [want,ite_eq_left hi] at h;exact h

theorem query_row (hx : Linked X b r A) (hi : Watches r i) (hn : ¬i<2) (hj : j<60) :
    Spectrum false (X i b j) (A.2 j) := by
  have h := hx i hi j hj
  rw [want,ite_eq_right hn] at h;exact h

def rowHelper (K : Pub) (qs : Queries) (e i j : ℕ) :=
  if i<2 then pubHelper K i e j else helper K (qs (i-2)) e j

def initial (K : Pub) (qs : Queries) : Grid := fun i _ j => rowHelper K qs 0 i j
def start (K : Pub) (C : Cipher) : State := ((toPublic K).init,Compact.atD C.2.2.1)

theorem init_link (hc : Selects K qs r C) (b : ℕ) :
    Linked (initial K qs) b r (start K C) := by
  intro i hi j hj
  rw [initial,rowHelper,want]
  split
  · exact public_init K i j
  · rename_i hn;rw [select_row hc hi hn];exact init_slots K _ hj

def ccRow (K : Pub) (C : Cipher) (i p j k : ℕ) :=
  if i<2 then (toPublic K).compressed i (compIndex p j k)
  else Compact.atD C.2.2.2.2.2 (compIndex p j k)

def bottomCoeff (K : Pub) (qs : Queries) (i p j : ℕ) := intt (bottomSlots K (qs (i-2)) p j)

def compactRow (K : Pub) (qs : Queries) (i p k j : ℕ) :=
  if i<2 then pubComp K i p k j
  else compactSlots K (qs (i-2)) p k j (bottomCoeff K qs i p j)

theorem compact_row (hc : Selects K qs r C) (hi : Watches r i)
    (hp : p < 32) (hj : j < 60) (hk : k < 60) :
    Spectrum true (compactRow K qs i p k j) (ccRow K C i p j k) := by
  rw [compactRow,ccRow]
  split
  · exact public_comp K i p k j
  · rename_i hn
    rw [select_row hc hi hn]
    exact comp_slots K _ hp hj hk (bottom_slots K _ hp hj).inverse

def rotated (e : ℕ) (A : State) : State :=
  (fun i j => autCoeffs calendar.n (g e) (A.1 i j),fun j => autCoeffs calendar.n (g e) (A.2 j))

def rotGrid (e : ℕ) (X : Grid) : Grid := fun i b j => autoLeft e (X i b j)

theorem rotate_link (hx : Linked X b r A) (e : ℕ) :
    Linked (rotGrid e X) b r (rotated e A) := by
  intro i hi j hj
  refine rel (rotate (hx _ hi _ hj) e) ?_
  change autCoeffs calendar.n (g e) (want A i j) = want (rotated e A) i j
  simp only [rotated,want,apply_ite (autCoeffs calendar.n (g e))]

end
end AdvancedEncryption.ExpLUT.Practical.PackedEval

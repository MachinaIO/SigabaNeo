import PE.ExpLUT.Practical.PackedEval.Rows

namespace AdvancedEncryption.ExpLUT.Practical.PackedEval
open SigabaNeo.Lattices Cslib PackedRing FinitePE
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r t u w : ℕ}
/-- The state passed to a branch is in slots. The first two high
halves are copied before the row loop starts. -/
def coeff (X : Grid) (i b d : ℕ) := intt (X i b (30+d))

def lowMac (X : RowBuf) (base : ℕ) (y acc : Buffer) :=
  batch (fun d : Fin 30 => X (base+d.val))
    (fun d : Fin 30 => ntt (digits y d)) acc

def upperMac (x y acc : Buffer) :=
  batch (fun d : Fin 30 => ntt (digits x d))
    (fun d : Fin 30 => ntt (project y (some d))) acc

def low (K : Pub) (qs : Queries) (X : Grid) (p i b j : ℕ) :=
  let start := lowMac (X i b) 0 (intt (pubTop K p j)) zero
  if i<2 then start else lowMac (X i b) 30 (bottomCoeff K qs i p j) start

def upper (K : Pub) (qs : Queries) (X : Grid) (p i b j : ℕ) (acc : Buffer) (k : ℕ) :=
  upperMac (coeff X (k%2) b (k/2)) (intt (compactRow K qs i p k j)) acc

def macs (K : Pub) (qs : Queries) (X : Grid) (p n : ℕ) : Grid := fun i b j =>
  (List.range n).foldl (upper K qs X p i b j) (low K qs X p i b j)

def lowTerm (A : ℕ → R) (base : ℕ) (Y : R) :=
  ∑ d : Fin 30, negacyclicMul (A (base+d.val)) (Compact.dec calendar d Y)

def hiTerm (x : R) (y : Big) : R :=
  ∑ d : Fin 30, negacyclicMul (Compact.dc calendar y d) (Compact.dec calendar d x)

theorem low_mac {x : RowBuf} {A : ℕ → R} {y v : Buffer} {Y V : R}
    (hx : ∀ d < 30, Spectrum false (x (a+d)) (A (a+d)))
    (hy : Enc false y Y) (hv : Spectrum false v V) :
    Spectrum false (lowMac x a y v) (lowTerm A a Y + V) :=
  Spectrum.batchDot (big := false) (k := 30) (x := fun d => x (a+d.val))
    (y := fun d => ntt (digits y d)) (A := fun d => A (a+d.val))
    (B := fun d => Compact.dec calendar d Y)
    (fun d => hx _ d.isLt) (fun d => (hy.digits d.isLt).forward) hv le_rfl

theorem high_mac {x y v : Buffer} {A V : R} {B : Big}
    (hx : Enc false x A) (hy : Enc true y B) (hv : Spectrum false v V) :
    Spectrum false (upperMac x y v) (hiTerm A B + V) := by
  have he : hiTerm A B = ∑ d : Fin 30, negacyclicMul (Compact.dec calendar d A)
      (Compact.dc calendar B d) :=
    Finset.sum_congr rfl fun _ _ => negacyclicMul_comm _ _
  rw [he]
  exact Spectrum.batchDot (big := false) (k := 30) (x := fun d => ntt (digits x d))
    (y := fun d => ntt (project y (some d))) (A := fun d => Compact.dec calendar d A)
    (B := fun d => Compact.dc calendar B d)
    (fun d => (hx.digits d.isLt).forward) (fun d => (hy.dc d.isLt).forward) hv le_rfl

def lowRef (K : Pub) (C : Cipher) (A : State) (p i j : ℕ) : R :=
  let first := lowTerm (want A i) 0 ((toPublic K).top p j)
  if i<2 then first else first + lowTerm A.2 30 (bottom K C p j)

def hiRef (K : Pub) (C : Cipher) (A : State) (p i j k : ℕ) :=
  hiTerm (A.1 (k%2) (30+k/2)) (ccRow K C i p j k)

variable {K : Pub} {qs : Queries} {C : Cipher} {X : Grid} {A : State}

theorem low_spec (hc : Selects K qs r C) (hx : Linked X b r A)
    (hi : Watches r i) (hp : p < 32) (hj : j < 60) :
    Spectrum false (low K qs X p i b j) (lowRef K C A p i j) := by
  have h := low_mac (x := X i b) (a := 0) (A := want A i)
    (fun _ h => hx _ hi _ (by omega)) (public_top K hp hj).inverse (spectrum_zero false)
  erw [add_zero] at h
  simp only [low,lowRef]
  split
  · exact h
  · rename_i hn
    rw [select_row hc hi hn]
    erw [add_comm]
    exact low_mac (x := X i b) (a := 30) (A := A.2)
      (fun _ h => query_row hx hi hn (by omega)) (bottom_slots K _ hp hj).inverse h

theorem macs_spec (hc : Selects K qs r C) (hx : Linked X b r A)
    (hi : Watches r i) (hp : p < 32) (hj : j < 60) (hn : n ≤ 60) :
    Spectrum false (macs K qs X p n i b j)
      (lowRef K C A p i j + ∑ k ∈ Finset.range n, hiRef K C A p i j k) := by
  induction n with
  | zero =>
    erw [Finset.range_zero,Finset.sum_empty,add_zero];exact low_spec hc hx hi hp hj
  | succ n ih =>
    have h := high_mac (pub_row hx (i := n%2) (by omega) (j := 30+n/2) (by omega)).inverse
      (compact_row hc hi hp hj hn).inverse (ih (by omega))
    rw [macs,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    refine rel h ?_
    change hiRef K C A p i j n + (lowRef K C A p i j +
      ∑ k ∈ Finset.range n, hiRef K C A p i j k) =
      lowRef K C A p i j + ∑ k ∈ Finset.range (n+1), hiRef K C A p i j k
    rw [Finset.sum_range_succ];abel

end
end AdvancedEncryption.ExpLUT.Practical.PackedEval

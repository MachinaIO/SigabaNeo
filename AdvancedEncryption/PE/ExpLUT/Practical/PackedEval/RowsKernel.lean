import PE.ExpLUT.Practical.PackedEval.Transfer

namespace AdvancedEncryption.ExpLUT.Practical.PackedEval
open SigabaNeo.Lattices Cslib PackedRing FinitePE
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r t u w : ℕ}

/-- Compute the entire parent by column rectangle at once. Each row has
a separate destination tile. Its contents become the next accumulator. -/
def tileRows (f : ℕ → Memory) : Grid := fun r b j => read false (f r) (b*60+j)

def lowPass (K : Pub) (qs : Queries) (X : Grid) (p : ℕ) : Grid :=
  tileRows fun i =>
    let top := loRect X i 0 (fun j => intt (pubTop K p j)) (fun _ _ => zero)
    if i<2 then top else
      loRect X i 30 (bottomCoeff K qs i p) (fun b j => read false top (b*60+j))

def highPass (K : Pub) (qs : Queries) (X : Grid) (p : ℕ) (dst : Grid) (k : ℕ) : Grid :=
  tileRows fun i => hiRect X k (fun j => intt (compactRow K qs i p k j)) (dst i)

def rectangleLoop (K : Pub) (qs : Queries) (X : Grid) (p n : ℕ) : Grid :=
  (List.range n).foldl (highPass K qs X p) (lowPass K qs X p)

theorem low_word (K : Pub) (qs : Queries) (X : Grid) (p r b : ℕ)
    (hj : j<60) (hm : m ∈ towers false) (hi : i<N) :
    lowPass K qs X p r b j m i = low K qs X p r b j m i := by
  simp only [lowPass,tileRows,low]
  split
  · exact lo_rect _ _ _ _ _ b hj hm hi
  · rw [lo_rect _ _ _ _ _ _ hj hm hi]
    simp only [lowMac,batch,lo_rect _ _ _ _ _ _ hj hm hi]

theorem rectangle_word (K : Pub) (qs : Queries) (X : Grid) (p r b n : ℕ)
    (hj : j<60) (hm : m ∈ towers false) (hi : i<N) :
    rectangleLoop K qs X p n r b j m i = macs K qs X p n r b j m i := by
  induction n with
  | zero => exact low_word K qs X p r b hj hm hi
  | succ n ih =>
    have h₁ : rectangleLoop K qs X p (n+1) =
        highPass K qs X p (rectangleLoop K qs X p n) n := by
      rw [rectangleLoop,List.range_succ,List.foldl_append];rfl
    have h₂ : macs K qs X p (n+1) r b j =
        upper K qs X p r b j (macs K qs X p n r b j) n := by
      rw [macs,List.range_succ,List.foldl_append];rfl
    rw [h₁,h₂,highPass,tileRows,hi_rect _ _ _ _ _ hj hm hi]
    simp only [upper,upperMac,batch,ih]

variable {K : Pub} {qs : Queries} {C : Cipher} {X : Grid} {A : State}

theorem rectangle_link (hc : Selects K qs r C) (hx : Linked X b r A) (hp : p<32) :
    Linked (rectangleLoop K qs X p 60) b r (FinitePE.multiply K C p A) := by
  intro u hu j hj m hm i
  rw [rectangle_word _ _ _ _ _ _ _ hj hm i.isLt]
  exact mac_link hc hx hp _ hu _ hj _ hm i

def spill (c : ℕ) (X : Grid) : Grid := fun i b j =>
  read false (flattenGrid X c) (i*(c*60)+(b*60+j))

theorem spill_link (hx : Linked X b r A) (hc : c=1 ∨ c=16) (hb : b<c) :
    Linked (spill c X) b r A := by
  intro i hi j hj
  rw [spill,flattenGrid]
  apply Spectrum.store
  have h : (i*(c*60)+(b*60+j))/60/c=i ∧ (i*(c*60)+(b*60+j))/60%c=b ∧
      (i*(c*60)+(b*60+j))%60=j := by rcases hc with rfl|rfl <;> omega
  rw [h.1,h.2.1,h.2.2]
  exact hx _ hi _ hj

end
end AdvancedEncryption.ExpLUT.Practical.PackedEval

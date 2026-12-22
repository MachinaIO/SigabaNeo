import PE.ExpLUT.Practical.PackedEval.Unshuffle

namespace AdvancedEncryption.ExpLUT.Practical.PackedEval
open SigabaNeo.Lattices Cslib PackedRing FinitePE
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r t u w : ℕ}
variable {K : Pub} {qs : Queries} {C : Cipher} {X : Grid} {A : State}

def mixed (K : Pub) (qs : Queries) (e : ℕ) (Y : Grid) : Grid := fun i b j =>
  let d := rhsDigits (fun h => intt (Y h b j))
  let z := dot (fun k : Fin (2*calendar.tau) => rowHelper K qs e i k) d
  if i<2 then z else add (Y i b j) z

def switchRef (K : Pub) (C : Cipher) (e : ℕ) (T : State) : State :=
  (Compact.product calendar ((toPublic K).H (g e)) T.1,
    fun j => T.2 j + Compact.product calendar
      (fun _ l => Compact.atD C.2.2.2.1 (FinitePE.base calendar (g e) l)) T.1 0 j)

theorem mixed_link (hc : Selects K qs r C) (he : e ∈ helperList) (hx : Linked X b r A) :
    Linked (mixed K qs e X) b r (switchRef K C e A) := by
  intro i hi j hj
  have h (k : ℕ) (hk : k<2) : Enc false (intt (X k b j)) (A.1 k j) :=
    (pub_row hx hk hj).inverse
  simp only [mixed,want,switchRef,rowHelper]
  by_cases hn : i<2
  · simp only [ite_eq_left hn]
    exact compact_product (a := pubHelper K i e) (r := i)
      (U := (toPublic K).H (g e)) (V := A.1) (x := fun k => intt (X k b j))
      (fun _ hh => public_helper K he hh i) h
  · simp only [ite_eq_right hn]
    rw [select_row hc hi hn]
    exact (query_row hx hi hn hj).add (compact_product (a := helper K (qs (i-2)) e)
      (r := 0) (U := fun _ l =>
        Compact.atD (ciphertext K (qs (i-2))).2.2.2.1 (FinitePE.base calendar (g e) l))
      (V := A.1) (x := fun k => intt (X k b j))
      (fun _ hh => helper_slots K _ he hh) h)

def branch (K : Pub) (qs : Queries) (X : Grid) (p : ℕ) : Grid :=
  let e := shift p
  let Y := macs K qs (rotGrid e X) p 60
  if e = 0 then Y else mixed K qs e Y

theorem branch_root (hc : Selects K qs r C) (hx : Linked X b r A) (hp : p<2) :
    Linked (branch K qs X p) b r (FinitePE.multiply K C p A) := by
  have hu : p < 32 := by omega
  have hz : rotGrid 0 X = X := by funext i b j;rw [rotGrid,autoLeft,ite_eq_left rfl]
  simp only [branch,(shift_ok hu).1.mpr hp,hz,ite_true]
  exact mac_link hc hx hu

theorem branch_shift (hc : Selects K qs r C) (hx : Linked X b r A)
    (hp : p<32) (hn : 2 ≤ p) :
    Linked (branch K qs X p) b r
      (switchRef K C (shift p) (FinitePE.multiply K C p (rotated (shift p) A))) := by
  have he := shift_ok hp
  simp only [branch,ite_eq_right (mt he.1.mp (not_lt.mpr hn))]
  exact mixed_link hc (he.2.2 hn).1 (mac_link hc (rotate_link hx _) hp)

def digitBranch (K : Pub) (qs : Queries) (X : Grid) (t d : ℕ) :=
  if d=0 then X else branch K qs X (pkgAt t d)

def routeStep (K : Pub) (C : Cipher) (t d : ℕ) (A : State) :=
  if d=0 then A else switchRef K C (d*16^t)
    (FinitePE.multiply K C (pkgAt t d) (rotated (d*16^t) A))

theorem digit_link (hc : Selects K qs r C) (hx : Linked X b r A) (ht : t<2) (hd : d<16) :
    Linked (digitBranch K qs X t d) b r (routeStep K C t d A) := by
  rw [digitBranch,routeStep]
  split
  · exact hx
  · rename_i hn
    obtain ⟨hp,hu,he,_⟩ := radix_pkg ht hd hn
    rw [← he]
    exact branch_shift hc hx hp hu

theorem route_eq (K : Pub) (C : Cipher) (A : State) (hl : l<16) (hh : k<16) :
    route K C A (l+16*k) = routeStep K C 1 k (routeStep K C 0 l A) := by
  change routeStep K C 1 ((l+16*k)/16%16) (routeStep K C 0 ((l+16*k)/1%16) A) = _
  rw [show (l+16*k)/16%16=k by omega,show (l+16*k)/1%16=l by omega]

end
end AdvancedEncryption.ExpLUT.Practical.PackedEval

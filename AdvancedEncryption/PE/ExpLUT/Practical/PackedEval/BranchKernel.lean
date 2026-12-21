import PE.ExpLUT.Practical.PackedEval.RowsKernel

namespace AdvancedEncryption.ExpLUT.Practical.PackedEval
open SigabaNeo.Lattices Cslib PackedRing FinitePE
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r t u w : ℕ}

def rowBranch (K : Pub) (qs : Queries) (c : ℕ) (X : Grid) (p : ℕ) : Grid :=
  let e := shift p
  let Y := spill c (rectangleLoop K qs (rotGrid e X) p 60)
  if e=0 then Y else
    spill c (fun i b j => columnSweep K qs e Y b 60 i j)

variable {K : Pub} {qs : Queries} {C : Cipher} {X : Grid} {A : State}

theorem row_root (hc : Selects K qs r C) (hx : Linked X 0 r A) (hp : p<2) :
    Linked (rowBranch K qs 1 X p) 0 r (FinitePE.multiply K C p A) := by
  have hz : rotGrid 0 X = X := by funext i b j;rw [rotGrid,autoLeft,ite_eq_left rfl]
  have hu : p<32 := by omega
  simp only [rowBranch,(shift_ok hu).1.mpr hp,hz,ite_true]
  exact spill_link (rectangle_link hc hx hu) (.inl rfl) (by decide)

theorem row_digit (hc : Selects K qs r C) (hx : Linked X b r A)
    (ht : t<2) (hd : d<16) (hw : c=1 ∨ c=16) (hb : b<c) :
    Linked (if d=0 then X else rowBranch K qs c X (pkgAt t d)) b r
      (routeStep K C t d A) := by
  rw [routeStep]
  by_cases hz : d=0
  · rw [ite_eq_left hz,ite_eq_left hz];exact hx
  obtain ⟨hp,hu,he,_⟩ := radix_pkg ht hd hz
  have hs := shift_ok hp
  rw [ite_eq_right hz,ite_eq_right hz,← he]
  simp only [rowBranch,ite_eq_right (mt hs.1.mp (not_lt.mpr hu))]
  refine spill_link ?_ hw hb
  have h := mixed_link hc (hs.2.2 hu).1
    (spill_link (rectangle_link hc (rotate_link hx (shift (pkgAt t d))) hp) hw hb)
  intro i hi j hj
  dsimp only
  erw [sweep_result _ _ _ _ _ _ hj]
  exact h _ hi _ hj

def lowFamily (K : Pub) (qs : Queries) (X : Grid) :=
  spill 16 (fun i lo j => (if lo=0 then X else rowBranch K qs 1 X (1+lo)) i 0 j)

def highFamily (K : Pub) (qs : Queries) (low : Grid) (hi : ℕ) :=
  if hi=0 then low else rowBranch K qs 16 low (16+hi)

theorem family_link (hc : Selects K qs r C) (hx : Linked X 0 r A)
    (hl : l<16) (hh : k<16) :
    Linked (highFamily K qs (lowFamily K qs X) k) l r (route K C A (l+16*k)) := by
  rw [route_eq K C A hl hh]
  have h : Linked (lowFamily K qs X) l r (routeStep K C 0 l A) := by
    refine spill_link ?_ (.inr rfl) hl
    have h := row_digit hc hx (by decide : 0<2) hl (.inl rfl) (by decide)
    intro i hi j hj
    by_cases he : l=0
    · simp only [ite_eq_left he] at h ⊢;exact h _ hi _ hj
    rw [(radix_pkg (by decide : 0<2) hl he).2.2.2.1 rfl] at h
    exact h i hi j hj
  have v := row_digit hc h (by decide : 1<2) hh (.inr rfl) hl
  unfold highFamily
  by_cases he : k=0
  · simp only [ite_eq_left he] at v ⊢;exact v
  rw [(radix_pkg (by decide : 1<2) hh he).2.2.2.2 rfl] at v
  exact v

end
end AdvancedEncryption.ExpLUT.Practical.PackedEval

import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WideCorrect

/-!
# Both compiled correction branches and their skip paths
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.WideDivision
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {s : Site} {w : Window} {ρ : SymRegs} {z : Thread}
  {d k a b c e f q x n : ℕ}

theorem adjust_lt (d x : ℕ) (hq : q < 2^32) : adjust x d q < 2^32 := by
  unfold adjust
  split <;> omega

/-- Advance across a single correction even if the estimate needs no change. -/
theorem correctOnce (last : Bool) (code : (P.env t).code = s.code) (win : (P.env t).window = 0)
    (keep : ∀ r ∈ ρ, s.uses r.1 = false) (wd : w.d = u d)
    (hx : x < 2^64) (hd : d < 2^32) (hq : q < 2^32) (hc : c < 2^32)
    (h : Abs z (s.test last) (s.diff w (u q) (words x d q c) ++ ρ)) :
    ∃ y, Lane P t R M N z y blank ∧
      Abs y (s.next last) (s.corrected last w (u (adjust x d q)) (words x d (adjust x d q) c) ++ ρ) := by
  obtain ⟨m,l,hm⟩ := (s.checkFlag w (u q) (words x d q c) last).run
    (R := R) (M := M) (N := N) code win keep h
  have test : look (s.afterTest last w (u q) (words x d q c) ++ ρ) (s.pred last) =
      some (nonzero (u (flag x d q))) := by
    simp only [Site.afterTest,List.cons_append,look,Nat.beq_refl,Bool.cond_true,words]
  by_cases big : x < q*d
  · rw [flag,ite_eq_left big] at test
    obtain ⟨m',l',hm'⟩ := fall (R := R) (M := M) (N := N) hm code (s.checkBranch last)
      (show look _ _ = some 0 from test)
    obtain ⟨y,ly,hy⟩ := (s.fixDigit w (u q) (words x d q c) last).run
      (R := R) (M := M) (N := N) code win keep (s.dropTest w (u q) (words x d q c) last keep hm')
    have pos : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at big)
    have adjustEq : adjust x d q = q-1 := ite_eq_left big
    rw [adjustEq]
    rw [wd, decrement_eq hq pos] at hy
    have eq : restore (u d) (words x d q c).next (words x d q c).lower
        (words x d q c).upper = words x d (q-1) c := restore_eq hx hd hq hc big
    rw [eq] at hy
    exact ⟨y,l.before (l'.before ly),hy⟩
  · rw [flag,ite_eq_right big] at test
    obtain ⟨y,ly,hy⟩ := taken (R := R) (M := M) (N := N) hm code (s.checkBranch last)
      (v := 1) test (by decide)
    rw [show adjust x d q = q from ite_eq_right big]
    exact ⟨y,l.before ly,s.dropTest w (u q) (words x d q c) last keep hy⟩

theorem correctedDigit (code : (P.env t).code = s.code) (win : (P.env t).window = 0)
    (keep : ∀ r ∈ ρ, s.uses r.1 = false) (wd : w.d = u d)
    (validDK : valid d k) (ha : a < d) (hb : b < 2^32) (hc : c < 2^32)
    (h : Abs z (s.test false) (s.diff w (u (guess d k a b))
      (words (a*2^32+b) d (guess d k a b) c) ++ ρ)) :
    ∃ y, Lane P t R M N z y blank ∧
      Abs y (s.next true) (s.remRegs w (u (part d a b)) (u c) (u (rest d a b)) 0 ++ ρ) := by
  have hd := valid_lt validDK
  have hx : a*2^32+b < 2^64 := by omega
  have hq : guess d k a b < 2^32 := lt_of_le_of_lt (min_le_left _ _) (by decide)
  obtain ⟨m,l,hm⟩ := correctOnce (R := R) (M := M) (N := N) false code win keep wd hx hd hq hc h
  obtain ⟨y,ly,hy⟩ := correctOnce (R := R) (M := M) (N := N) true code win keep wd hx hd
    (adjust_lt d _ hq) hc hm
  have e : adjust (a*2^32+b) d (adjust (a*2^32+b) d (guess d k a b)) = (a*2^32+b)/d :=
    corrected validDK ha hb
  have result := WideDivision.exact (x := a*2^32+b) (by omega : 0 < d) hd
  simp only [e,Site.corrected,ite_true,words,result.1,result.2] at hy
  exact ⟨y,l.before ly,hy⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.WideDivision

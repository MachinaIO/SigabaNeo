import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WidePropose
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WideAdjust

/-!
# The quotient digit and exact partial remainder from the PTX inputs
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.WideDivision
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {s : Site} {w : Window} {ρ : SymRegs} {z : Thread}
  {d k a b c e f q x n : ℕ}

theorem proposeDigit (code : (P.env t).code = s.code) (win : (P.env t).window = 0)
    (keep : ∀ r ∈ ρ, s.uses r.1 = false) (wd : w.d = u d) (wk : w.k = u k)
    (validDK : valid d k) (ha : a < d) (hb : b < 2^32) (hc : c < 2^32)
    (h : Abs z s.start (s.initial w (u a) (u b) (u c) ++ ρ)) :
    ∃ y, Lane P t R M N z y blank ∧
      Abs y (s.next true) (s.remRegs w (u (part d a b)) (u c) (u (rest d a b)) 0 ++ ρ) := by
  have hd := valid_lt validDK
  have hq : guess d k a b < 2^32 := lt_of_le_of_lt (min_le_left _ _) (by decide)
  obtain ⟨m,l,hm⟩ := (s.propose w (u a) (u b) (u c)).run (R := R) (M := M) (N := N)
    code win keep h
  have div : s.divisor w.d = w.d := by
    rw [wd]
    cases s
    · exact drop_word hd
    · rfl
    · rfl
  have eq : estimate w.d w.k (u a) (u b) (u c) = u (guess d k a b) := by
    rw [wd,wk,estimate_eq validDK ha hb hc]
  rw [div,eq] at hm
  obtain ⟨m',l',hm'⟩ := (s.times w (u a) (u b) (u c) (u (guess d k a b))).run
    (R := R) (M := M) (N := N) code win keep hm
  rw [wd, products_eq hq hd] at hm'
  obtain ⟨n,ln,hn⟩ := (s.minus w (u a) (u b) (u c) (u (guess d k a b)) _ _ _).run
    (R := R) (M := M) (N := N) code win keep hm'
  rw [difference_eq (ha.trans hd) hb hc hq hd] at hn
  obtain ⟨y,ly,hy⟩ := correctedDigit (R := R) (M := M) (N := N) code win keep wd
    validDK ha hb hc hn
  exact ⟨y,l.before (l'.before (ln.before ly)),hy⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.WideDivision

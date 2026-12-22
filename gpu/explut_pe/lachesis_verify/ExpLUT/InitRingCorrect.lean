import ExpLUT.InitRingExtra

namespace ExpLUT.InitPTX.Ring
open Lachesis Lachesis.Front Verify
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

namespace Initial
variable {a : Basis} {e : Env} {l n t : Nat}

theorem move {side shift i : Nat} {x : T} {u : Nat}
    (h : Initial a e l) (ht : t < 2*l) (hs : side < 2)
    (hx : e.z.reg 4 = e.p.x.toNat) (hy : e.z.reg 5 = e.p.y.toNat)
    (hshift : shift = 2*(sideBit e.p side).toNat) (hi : i < 16) (hu : Matches e a.table t x u) :
    Matches e a.table t (Codegen.move side shift i t x) ((a.ops e.z.words).move side shift i t u) := by
  subst shift
  have hm := h.modulus _ ht
  constructor
  · change ExpLUT.sel (T.val e x) (sub (e.z.words .cfg (Layout.modulus t) % B) (T.val e x))
      (AluOp.apply (.or 1) [T.val e (Codegen.nonwrap side i),
        AluOp.apply (.setp .eq 64 true) [T.val e x,0]]) = _
    rw [hu.1,hm,Codegen.gate_ok hx hy hs hi,Codegen.signed_move _ _ _ hu.2 (h.size t ht).2];rfl
  change (if _ ∨ u = 0 then u else a.table.q t-u) < a.table.q t
  have := hu.2
  split <;> omega

theorem repack {x : T} {v : Nat} (h : Initial a e l) (ht : t < 2*l) (hv : Matches e a.table t x v) :
    Matches e a.table t (.combine (.low x) (.high x)) v := by
  refine ⟨?_,hv.2⟩
  change pack32 (T.val e x % 2^32) (T.val e x / 2^32) = v
  rw [hv.1]
  have := hv.2;have := (h.size t ht).2
  unfold pack32;omega

theorem digit {x : T} {v d : Nat} (h : Initial a e l) (ht : t < l)
    (hd : d < 3*l) (hv : Matches e a.table (d/3) x v) :
    Matches e a.table t (Codegen.extract (d/3) (d%3) t x)
      ((a.ops e.z.words).extract (d/3) (d%3) t v) := by
  have small := h.low t ht
  have hm : T.val e (Codegen.q (d/3)) = a.table.q (d/3) := h.modulus _ (by omega)
  have hn : T.val e (Codegen.q t) = a.table.q t := h.modulus _ (by omega)
  refine ⟨Codegen.extract_val _ _ _ _ _ (by omega) hv.1 hm hn hv.2
    (h.size _ (by omega)).2 ⟨small,(h.size _ (by omega)).2⟩,?_⟩
  change Codegen.balancedResidue _ _ _ _ < _
  unfold Codegen.balancedResidue
  have := Int.emod_lt_of_pos (Digit.pick (centered v (a.table.q (d/3))) (d%3))
    (show (0:Int) < a.table.q t by omega)
  omega

theorem correct (h : Initial a e l) (x : Expr) (hn : n ≤ 2*l)
    (ready : x.Ready a e.z.words e l n) : Compatible a e l n x := by
  have hom := h.toEncoded.hom
  unfold Compatible
  induction x generalizing n <;> rw [Expr.Ready] at ready <;> rw [Expr.eval,Expr.eval]
  case zero =>
    intro t ht j hj;simp only [layer,memo_eq];exact hom.zero _ (by omega)
  case load b u =>
    intro t ht j hj;simp only [Codegen.extra,Codegen.load,Basis.ops,layer,memo_eq]
    exact ⟨rfl,ready _ ht _ hj⟩
  case repack _ ih =>
    intro t ht j hj; simp only [layer,memo_eq]
    exact h.repack (by omega) (ih hn ready t ht j hj)
  case add _ _ ix iy =>
    intro t ht j hj; simp only [layer,memo_eq]
    exact hom.plus _ (by omega) (ix hn ready.1 _ ht _ hj) (iy hn ready.2 _ ht _ hj)
  case sub _ _ ix iy =>
    intro t ht j hj; simp only [layer,memo_eq]
    exact hom.minus _ (by omega) (ix hn ready.1 _ ht _ hj) (iy hn ready.2 _ ht _ hj)
  case mul _ _ ix iy =>
    intro t ht; simp only [memo_eq]
    exact hom.mul (by omega) (ix hn ready.1 _ ht) (iy hn ready.2 _ ht)
  case aut k _ ih =>
    intro t ht; simp only [memo_eq,Ops.aut]
    apply hom.inverse (by omega)
    intro j hj; simp only [memo_eq]
    exact hom.forward (by omega) (ih hn ready t ht) _ (slot_lt _ _)
  case digit d _ ih =>
    intro t ht j hj; simp only [layer,memo_eq];split
    · exact h.digit ‹t < l› ready.1 (ih (by omega) ready.2 (d/3) (by have := ready.1;omega) j hj)
    exact hom.zero _ (by omega)
  case project d _ ih =>
    obtain ⟨le,read,wt⟩ := ready
    have hv := ih (Nat.le_refl _) read
    intro t ht
    refine hom.down ?_ t (by omega)
    intro u hu j hj
    simp only [layer,memo_eq]
    exact h.toEncoded.time hu (hv u hu j hj) (wt _ hu)
  case move side shift _ ih =>
    obtain ⟨hs,hshift,hx,hy,read⟩ := ready
    intro t ht j hj; simp only [layer,memo_eq]
    exact h.move (by omega) hs hx hy hshift (by omega)
      (ih hn read t ht ((16+j-shift)%16) (by omega))
  case pad _ ih =>
    intro t ht j hj; simp only [layer,memo_eq];split
    · exact ih (by omega) ready t ‹t < l› j hj
    exact hom.zero _ (by omega)

end Initial
end ExpLUT.InitPTX.Ring

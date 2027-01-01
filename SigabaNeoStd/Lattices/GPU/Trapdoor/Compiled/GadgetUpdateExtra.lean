import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetUpdate
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetResidue
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Remainder

/-!
# Extra digits update the syndrome and its modular weight

The first two signed divisions reduce the sampled value and its scaled
product. The kernel subtracts the product remainder before adding the
modulus. The third division thus acts on a nonnegative operand.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Update
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 6500000

open Entry (Params Id machine coeff lane)
open SigabaNeo.Lattices.Trapdoor.MP12 Geometric
open LiftFix (lo hi Yields)
open Distance.Trace (block enter push)
open LoopState (early descending)

variable {p : Params} {t : Id p} {s : Thread} {R : WriteSet} {M N : Mem}
  {d : LoopState} {i k : ℕ} {v : ZMod 2013265921} {x j : ℤ}

variable {b a : ℕ}

def reduce (b i : ℕ) (v : ZMod 2013265921) (j : ℤ) : ZMod 2013265921 :=
  v - (scaleAt b i : ZMod 2013265921) * (j : ZMod 2013265921)

theorem scale_cast (b i : ℕ) :
    (scaleAt b i : ZMod 2013265921) = (b : ZMod 2013265921)^(Nat.clog b 2013265921+i) := by
  rw [scaleAt,ZMod.natCast_mod,Nat.cast_pow]

theorem scale_next (b i : ℕ) :
    (scaleAt b (i+1) : ZMod 2013265921) = (scaleAt b i : ZMod 2013265921) * b := by
  rw [scale_cast,scale_cast,← Nat.add_assoc,pow_succ]

private theorem scale_word (hb : b < 2^32) :
    low32 (modQ (u (scaleAt b i)*u b)) = u (scaleAt b (i+1)) := by
  have hs := scale_lt b i
  have prod := Nat.mul_lt_mul_of_lt_of_lt (show scaleAt b i < 2^32 by omega) hb
  have lt : scaleAt b i*b < 2^64 := prod
  have e : (modQ (u (scaleAt b i)*u b)).toNat = scaleAt b (i+1) := by
    rw [modQ_eq,UInt64.toNat_mul,toNat_ofNat_lt (by omega),toNat_ofNat_lt (by omega),
      Nat.mod_eq_of_lt lt,scaleAt,scaleAt,← Nat.add_assoc,pow_succ,Nat.mod_mul_mod]
  rw [low32,e,Nat.mod_eq_of_lt ((scale_lt _ _).trans (by decide : 2013265921 < 2^32))]

open Gadget.Residue (rem)

private theorem cast_rem (x : ℤ) :
    (rem false x : ZMod 2013265921) = (x : ZMod 2013265921) := by
  rw [rem,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  change _ - _ * ((2013265921:ℕ) : ZMod 2013265921) = _
  rw [ZMod.natCast_self,mul_zero,sub_zero]

private def product (j : ℤ) (a : ℕ) := rem false j * a

private theorem fits (ha : a < 2013265921) (j : ℤ) :
    -2^63 ≤ product j a ∧ product j a < 2^63 := by
  have r := Residue.rem_lt false j
  change -(2013265921:ℤ) < rem false j ∧ rem false j < 2013265921 at r
  have l := mul_le_mul_of_nonneg_right r.1.le (Int.natCast_nonneg a)
  have u := mul_le_mul_of_nonneg_right r.2.le (Int.natCast_nonneg a)
  unfold product
  omega

private def offset (v : ZMod 2013265921) (x : ℤ) : ℤ := v.val - rem false x + 2013265921

private theorem offset_eq (v : ZMod 2013265921) (x : ℤ) (h : -2^63 ≤ x ∧ x < 2^63) :
    (AluOp.add 64).apply [(AluOp.add 64).apply [v.val,(AluOp.sub 64).apply
      [Residue.multiple false true (lo x),lo x]],2013265921] = lo (offset v x) := by
  have hv := v.val_lt
  rw [Residue.multiple_eq false true h (by simp),Distance.difference]
  simp only [offset,rem,AluOp.apply,lo,ofInt]
  omega

private theorem reduce_eq (v : ZMod 2013265921) (j : ℤ) :
    Residue.remainder false false (lo (offset v (product j (scaleAt b i)))) =
      (reduce b i v j).val := by
  have r := Residue.rem_lt false (product j (scaleAt b i))
  have hv := v.val_lt
  have h : 0 ≤ offset v (product j (scaleAt b i)) ∧ offset v (product j (scaleAt b i)) < 2^63 := by
    simp only [Roots.modulus,Bool.false_eq_true,ite_false,Nat.cast_ofNat] at r
    unfold offset
    omega
  have z : (offset v (product j (scaleAt b i)) : ZMod 2013265921) = reduce b i v j := by
    rw [offset,Int.cast_add,Int.cast_sub,cast_rem,product,Int.cast_mul,cast_rem,
      Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val]
    have q : ((2013265921:ℤ) : ZMod 2013265921) = 0 := by
      exact_mod_cast (ZMod.natCast_self 2013265921)
    rw [q,add_zero,mul_comm,reduce]
  rw [Residue.positive false h,← z,← Int.toNat_natCast
    ((offset v (product j (scaleAt b i)) : ZMod 2013265921)).val,ZMod.val_intCast]
  rfl

private def written (i : ℕ) := decide (i = 138 ∨ 2385 ≤ i)

private theorem update (hj : |j| ≤ (limit p.base : ℤ))
    (start : Distance.Trace (machine p) t R M N written s 2680
      [(236,lo j),(138,v.val),(120,scaleAt p.base i)]) :
    Distance.Trace (machine p) t R M N written s 2704
      [(138,(reduce p.base i v j).val),(2392,scaleAt p.base i)] := by
  let b := p.base
  let a := scaleAt b i
  let x := product j a
  have ha := scale_lt b i
  have hv := v.val_lt
  have r : Yields (block 2680 8) [(236,lo j),(138,v.val),(120,a)]
      [(2385,v.val),(2391,lo (rem false j)),(2392,a)] :=
    ⟨_,rfl,congrArg some (widen32 (by omega)),
      congrArg some (Residue.remainder_eq false true (Guard.signed hj) (by simp)),
      congrArg some (widen32 (by dsimp [a]; omega)),trivial⟩
  have m : Yields (block 2688 9) [(2385,v.val),(2391,lo (rem false j)),(2392,a)]
      [(2401,lo (offset v x)),(2392,a)] := by
    refine Yields.alu (ws := [lo (rem false j),a]) (v := lo x) rfl rfl rfl (mul_low _ _) ?_
    exact ⟨_,rfl,congrArg some (offset_eq v x (fits ha j)),rfl,trivial⟩
  have n : Yields (block 2697 7) [(2401,lo (offset v x)),(2392,a)]
      [(138,(reduce b i v j).val),(2392,a)] := by
    have eq : (AluOp.cvt 32 64 false).apply [Residue.remainder false false (lo (offset v x))] =
        (reduce b i v j).val := by
      rw [show x = product j (scaleAt b i) from rfl,reduce_eq]
      exact narrow32 ((reduce b i v j).val_lt.trans (by decide))
    exact ⟨_,rfl,congrArg some eq,rfl,trivial⟩
  have a₁ := start.more (Entry.code t) 8 rfl r
  have a₂ := a₁.more (Entry.code t) 9 rfl m
  exact a₂.more (Entry.code t) 7 rfl n

theorem extra (h : Config p) (bound : Entry.Bounded p) (hi : i < extraCount p.base p.width)
    (hj : |j| ≤ (limit p.base : ℤ)) (hs : Abs s 2680 (Context.done t (early p i v) j k)) :
    ∃ z, Lane (machine p) t R M N s z blank ∧
      Abs z 166 (Context.loop t (early p (i+1) (reduce p.base i v j)) k) := by
  let D := early p i v
  let γ := (142,u k)::(116,u (lo D.x))::(127,u (LiftFix.hi D.x))::(121,u D.weight)::
    (125,u D.norm)::(141,u i)::Context.fixed t
  have keep : Abs s 2680 γ := hs.sub (Live.sub (by live))
  have r := enter (P := machine p) (t := t) (R := R) (M := M) (N := N)
    (ρ := [(236,lo j),(138,v.val),(120,scaleAt p.base i)]) written hs
    ⟨Hint.lo_lt _,v.val_lt.trans (by decide),(scale_lt _ _).trans (by decide),trivial⟩ (by live)
  have a := update hj r
  obtain ⟨y,l,hy⟩ := a.leave ⟨(reduce p.base i v j).val_lt.trans (by decide),
    (scale_lt _ _).trans (by decide),trivial⟩ keep (by
      simp [γ,Context.fixed,Context.complete,Context.destination,Entry.initial,written])
  let D' := early p (i+1) (reduce p.base i v j)
  obtain ⟨z,m,hz⟩ := straight (R := R) (M := M) (N := N) hy (Entry.code t)
    (Entry.window t) 9 [] (pending t D' k) rfl
    ⟨rfl,rfl,rfl,rfl,congrArg some (scale_word bound.base),by live⟩
  have size := count h
  have step : D'.i < p.width := by change i+1 < _; omega
  obtain ⟨f,n,hf⟩ := advance (R := R) (M := M) (N := N) (Nat.succ_pos _) step.le bound.width.2 hz
  rw [ite_eq_left step] at hf
  exact ⟨f,l.before (m.before n),hf⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Update

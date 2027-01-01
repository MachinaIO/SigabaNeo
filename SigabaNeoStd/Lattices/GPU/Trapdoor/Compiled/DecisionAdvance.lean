import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionLoad
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionTerm
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillAdvance

/-!
# Signed accumulation by the leader and the next-plane branch
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

open PtxSym.Block.Straight
open Refill (list liveAt result sumReg recover initialFrame)

variable {base w j x i : ℕ} {work : Buffer} {T : Type} {P : Machine T} {t : T} {s : Thread}
  {R : WriteSet} {M N : Mem} {y : ℤ}

def update (base x : ℕ) (y : ℤ) (j : ℕ) :=
  (Accumulator.addTerm x y (208-Decision.shift base+j*Decision.shift base)).toNat

theorem accumulate (hc : (P.env t).code = (kernel base w).body)
    (hj : j < 3) (hy : |y| < 2^127)
    (h : Abs s 235 (liveAt (result (pass base)) y (regs base w work j x) 0)) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z 555 (list (regs base w work j (update base x y j)) 0) := by
  have read := h.2.2
  have old (k : ℕ) (hk : k < 11) : s.regs (sumReg k) = some (Fixed.word x k) := by
    rw [← DecisionFirst.word_nat x k]
    apply read
    interval_cases k <;> rfl
  have known : Known s 0 (Term.input x y j) := by
    refine ⟨(read 166 (u (lo y)) rfl).trans (congrArg some (word_lo _)),
      (read 167 (u (hi y)) rfl).trans (congrArg some (word_hi _)),
      (read 40 (u j) rfl).trans (congrArg some (toNat_ofNat_lt (by omega))),
      old 0 (by decide),
      old 1 (by decide),
      old 2 (by decide),
      old 3 (by decide),
      old 4 (by decide),
      old 5 (by decide),
      old 6 (by decide),
      old 7 (by decide),
      old 8 (by decide),
      old 9 (by decide),
      old 10 (by decide),trivial⟩
  obtain ⟨z,path,safe,loc,f,keep⟩ :=
    (Term.all base w x y (Decision.shift base) j (Decision.shift_le base) hj).run (R := R) (M := M) (N := N)
    hc h.1 h.2.1 known
  refine ⟨z,path,recover safe loc ?_⟩
  have same (r : ℕ) (v : UInt64) (hp : Term.writes r = false)
      (hr : look (liveAt (result (pass base)) y (regs base w work j x) 0) r = some v) :
      z.regs r = some v.toNat := (keep r hp).trans (read r v hr)
  have written (k : ℕ) (hk : k < 11) :
      z.regs (sumReg k) = some (u (Fixed.word (update base x y j) k)).toNat := by
    rw [DecisionFirst.word_nat,update,← Refill.Term.word_eq hy _ _ hk]
    have a := f.tracks
    have pos : find (Term.output x y (Decision.shift base) j) (sumReg k) = some (Refill.Term.result x y (208-Decision.shift base+j*Decision.shift base) k) := by
      interval_cases k <;> rfl
    simpa using a _ _ pos
  exact ⟨same 18 _ rfl rfl,
    same 15 _ rfl rfl,
    same 40 _ rfl rfl,
    same 6 _ rfl rfl,
    same 7 _ rfl rfl,
    same 29 _ rfl rfl,
    same 33 _ rfl rfl,
    same 35 _ rfl rfl,
    same 39 _ rfl rfl,
    written 0 (by decide),
    written 1 (by decide),
    written 2 (by decide),
    written 3 (by decide),
    written 4 (by decide),
    written 5 (by decide),
    written 6 (by decide),
    written 7 (by decide),
    written 8 (by decide),
    written 9 (by decide),
    written 10 (by decide),trivial⟩

theorem addPlane (hc : (P.env t).code = (kernel base w).body) (hw : (P.env t).window = 0)
    (hi : i < 256) (hj : j < 3) (hy : |y| < 2^127) {b : ℤ} (hb : i = 0 → b = y)
    (h : Abs s 233 (liveAt (result (pass base)) b (regs base w work j x) i)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 555 (list (regs base w work j (update base x y j)) i) := by
  obtain ⟨a,q,ha⟩ := straight (R := R) (M := M) (N := N) h hc hw 1 []
    ((240,ne i)::liveAt (result (pass base)) b (regs base w work j x) i) rfl (by live)
  rw [ne_eq hi] at ha
  by_cases hz : i = 0
  · subst i
    rw [hb rfl,ite_eq_left rfl] at ha
    obtain ⟨v,p,hv⟩ := fall (R := R) (M := M) (N := N) (p := 240) (dest := 555) ha hc rfl rfl
    obtain ⟨z,r,hn⟩ := accumulate (R := R) (M := M) (N := N) hc hj hy (hv.tail rfl)
    exact ⟨z,q.before (p.before r),hn⟩
  · rw [ite_eq_right hz] at ha
    obtain ⟨z,p,hz'⟩ := taken (R := R) (M := M) (N := N) (p := 240) (dest := 555)
      (v := 1) ha hc rfl rfl (by decide)
    have he : list (regs base w work j (update base x y j)) i = list (regs base w work j x) i := by
      simp [regs,list,initialFrame,hz,Function.comp_def]
    rw [he]
    exact ⟨z,q.before p,hz'.sub (Live.sub (by live))⟩

theorem nextPlane (hc : (P.env t).code = (kernel base w).body)
    (hw : (P.env t).window = 0) (width : w ≤ 60) (hj : j < count base)
    (h : Abs s 555 (list (regs base w work j x) i)) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z (if j+1 < count base then 46 else 559) (list (regs base w work (j+1) x) i) := by
  have n := count_range base
  have next : low32 (u j+1) = u (j+1) := by
    change low32 (u j + u 1) = _
    rw [← UInt64.ofNat_add,low32,toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  have flag : (if (low32 (u j+1)).toNat % 2^32 < (u (count base)).toNat % 2^32 then
      (1:UInt64) else 0) = if j+1 < count base then 1 else 0 := by
    rw [next,toNat_ofNat_lt (by omega),toNat_ofNat_lt (by omega),
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  have move : plane base w work j + u (16*i) + u (64*w) =
      plane base w work (j+1) + u (16*i) := by
    have join (a b : ℕ) : u (a+b) = u a + u b := UInt64.ofNat_add _ _
    unfold plane
    rw [UInt64.add_assoc,UInt64.add_comm (u (16*i)),← UInt64.add_assoc,Nat.mul_succ,← Nat.add_assoc,
      UInt64.add_assoc (u work.addr),← join]
  obtain ⟨v,p,hv⟩ := straight (R := R) (M := M) (N := N) h hc hw 3 []
    ((525,if j+1 < count base then 1 else 0)::list (regs base w work (j+1) x) i) rfl
    (Immediate.add (k := 64*w) (by omega) rfl
      ⟨congrArg some flag,rfl,rfl,congrArg some next,rfl,rfl,rfl,rfl,rfl,congrArg some move,by live⟩)
  by_cases more : j+1 < count base
  · rw [ite_eq_left more] at hv ⊢
    obtain ⟨z,q,hz⟩ := taken (R := R) (M := M) (N := N) (p := 525) (dest := 46)
      (v := 1) hv hc rfl rfl (by decide)
    exact ⟨z,p.before q,hz.tail rfl⟩
  · rw [ite_eq_right more] at hv ⊢
    obtain ⟨z,q,hz⟩ := fall (R := R) (M := M) (N := N) (p := 525) (dest := 46) hv hc rfl rfl
    exact ⟨z,p.before q,hz.tail rfl⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst

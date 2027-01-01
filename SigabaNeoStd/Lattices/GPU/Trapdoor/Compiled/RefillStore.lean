import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillTree

/-!
# The reuse barrier and the eight 128-bit writes before the second barrier
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

open PtxSym.Block.Warp

variable {σ : Shape} {base width : ℕ} {T : Type} {P : Machine T} {t : T} {s : Thread} {M N : Mem}
    {R : WriteSet}
  {a : UInt64} {i j x c : ℕ} {v : ℕ → ℤ}

def beforeStore (σ : Shape) (j : ℕ) : ℕ := if j = 0 then σ.pc 157 else σ.pc 156

theorem guard (hc : (P.env t).code = (σ.kernel base width).body) (hw : (P.env t).window = 0)
    (hj : j < 11) {z : ℤ} (hs : Abs s (σ.pc 154) (liveAt (subtotal σ) z (frame a j x) i)) :
    ∃ b, Lane P t R M N s b blank ∧
      Abs b (beforeStore σ j) (liveAt (subtotal σ) z (frame a j x) i) := by
  shapes σ <;>
  · have e : (if (u j).toNat % 2^32 = 0 then (1:UInt64) else 0) = if j = 0 then 1 else 0 := by
      rw [toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    obtain ⟨b,p,hb⟩ := straight (R := R) (M := M) (N := N) hs hc hw 1 []
      ((σ.reg 156,if j = 0 then 1 else 0)::liveAt (subtotal σ) z (frame a j x) i) rfl
      ⟨congrArg some e,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    rw [beforeStore]
    split
    · rename_i h
      rw [ite_eq_left h] at hb
      obtain ⟨b',q,h'⟩ := taken (R := R) (M := M) (N := N) (p := σ.reg 156) (dest := σ.pc 157)
        (v := 1) hb hc rfl rfl (by decide)
      exact ⟨b',p.before q,h'.tail rfl⟩
    · rename_i h
      rw [ite_eq_right h] at hb
      obtain ⟨b',q,h'⟩ := fall (R := R) (M := M) (N := N) (p := σ.reg 156) (dest := σ.pc 157)
        hb hc rfl rfl
      exact ⟨b',p.before q,h'.tail rfl⟩

def waiting (σ : Shape) (a : UInt64) (j x i : ℕ) : SymRegs :=
  (σ.reg 158,gt i 31)::list (frame a j x) i

theorem warpFlag (hc : (P.env t).code = (σ.kernel base width).body)
    (hw : (P.env t).window = 0) (hs : Abs s (σ.pc 160) (list (frame a j x) i)) :
    ∃ b, Lane P t blank M N s b blank ∧ Abs b (σ.pc 161) (waiting σ a j x i) := by
  cases σ <;> exact
    straight hs hc hw 1 [] _ rfl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem write (hc : (P.env t).code = (σ.kernel base width).body)
    (hw : (P.env t).window = 0) (tbl : Table (P.env t) c) (snap : Snapshot c v N)
    (hi : i < 256)
    (hs : Abs s (σ.pc 157) (liveAt (subtotal σ) (inWarp v (i/32) (i%32)) (frame a j x) i)) :
    ∃ b, Lane P t blank M N s b (share c i) ∧ Abs b (σ.pc 161) (waiting σ a j x i) := by
  shapes σ <;>
  · obtain ⟨b,p,hb⟩ := straight (R := blank) (M := M) (N := N) hs hc hw 1 []
      ((σ.reg 157,valueTest i)::liveAt (subtotal σ) (inWarp v (i/32) (i%32)) (frame a j x) i) rfl
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    rw [valueTest_eq _ hi] at hb
    unfold share
    by_cases h : i%32 = 0
    · rw [ite_eq_left h]
      let w := i/32
      have hl : w < 8 := by unfold w;omega
      have hp : i = 32*w := by unfold w;omega
      have hr : inWarp v (i/32) (i%32) = Reduction.totals v w := by
        rw [h,Reduction.totals,ite_eq_left hl]
        rfl
      rw [ite_eq_left h,hr] at hb
      obtain ⟨d,r,hd⟩ := fall (R := blank) (M := M) (N := N) hb hc
        (p := σ.reg 157) (dest := σ.pc 160) rfl rfl
      have mem := snap.write tbl hl
      rw [← putAt_eq hl,← hp] at mem
      obtain ⟨q,wr,hq⟩ := Block.block (R := blank) (M := M) (N := N)
        hd hc hw 1 [] [slot c w] (list (frame a j x) i) rfl
        (fun _ _ e => e.elim) ⟨mem,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩
      have e : written [slot c w] = slot c w := by funext l;simp [written,blank]
      rw [e] at wr
      obtain ⟨z,last,hz⟩ := warpFlag (M := M) (N := N) hc hw hq
      exact ⟨z,p.before (r.before (wr.after last (fun _ _ e => e.elim))),hz⟩
    · rw [ite_eq_right h] at hb ⊢
      obtain ⟨d,r,hd⟩ := taken (R := blank) (M := M) (N := N) hb hc
        (p := σ.reg 157) (v := 1) (dest := σ.pc 160) rfl rfl (by decide)
      have clean : Abs d (σ.pc 160) (list (frame a j x) i) := hd.sub (Live.sub
        (ρ := (σ.reg 157,1)::liveAt (subtotal σ) (inWarp v (i/32) (i%32)) (frame a j x) i)
        ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
      obtain ⟨z,last,hz⟩ := warpFlag (M := M) (N := N) hc hw clean
      exact ⟨z,p.before (r.before last),hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill

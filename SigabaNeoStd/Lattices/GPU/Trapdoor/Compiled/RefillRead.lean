import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillStore

/-!
# Loading the eight warp totals after the block barrier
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

theorem selectWarp (hc : (P.env t).code = (σ.kernel base width).body)
    (hw : (P.env t).window = 0) (hi : i < 256)
    (hs : Abs s (σ.pc 162) (waiting σ a j x i)) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z (if i < 32 then σ.pc 165 else σ.pc 232) (liveAt (result σ) 0 (frame a j x) i) := by
  shapes σ <;>
  · obtain ⟨b,p,hb⟩ := straight (R := R) (M := M) (N := N) hs hc hw 2 []
      ((σ.reg 158,gt i 31)::liveAt (result σ) 0 (frame a j x) i) rfl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    rw [gt_eq hi (by decide)] at hb
    split <;> rename_i h
    · rw [ite_eq_right (by omega : ¬31 < i)] at hb
      obtain ⟨b',q,h'⟩ := fall (R := R) (M := M) (N := N) (p := σ.reg 158) (dest := σ.pc 232)
        hb hc rfl rfl
      exact ⟨b',p.before q,h'.tail rfl⟩
    · rw [ite_eq_left (by omega : 31 < i)] at hb
      obtain ⟨b',q,h'⟩ := taken (R := R) (M := M) (N := N) (p := σ.reg 158) (dest := σ.pc 232)
        (v := 1) hb hc rfl rfl (by decide)
      exact ⟨b',p.before q,h'.tail rfl⟩

theorem read (hc : (P.env t).code = (σ.kernel base width).body)
    (hw : (P.env t).window = 0) (tbl : Table (P.env t) c) (snap : Snapshot c v M)
    (hi : i < 32) (hs : Abs s (σ.pc 162) (waiting σ a j x i)) :
    ∃ z, Lane P t (area c) M N s z blank ∧
      Abs z (σ.pc 170) (liveAt (totals σ) (Reduction.totals v i) (frame a j x) i) := by
  shapes σ <;>
  · obtain ⟨b,p,hb⟩ := selectWarp (R := area c) (M := M) (N := N) hc hw (by omega) hs
    rw [ite_eq_left hi] at hb
    obtain ⟨d,q,hd⟩ := straight (R := area c) (M := M) (N := N) hb hc hw 3 []
      ((σ.reg 161,gt i 7)::liveAt (totals σ) 0 (frame a j x) i) rfl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    rw [gt_eq (by omega : i < 256) (by decide)] at hd
    by_cases he : i < 8
    · rw [ite_eq_right (by omega : ¬7 < i)] at hd
      obtain ⟨k,r,hk⟩ := fall (R := area c) (M := M) (N := N) (p := σ.reg 161)
        (dest := σ.pc 170) hd hc rfl rfl
      have mem := snap.read tbl he
      rw [← readAt_eq he] at mem
      obtain ⟨z,fetch,hz⟩ := straight (R := area c) (M := M) (N := N) hk hc hw
        1 [u (lo (Reduction.totals v i)),u (Sum.hi (Reduction.totals v i))]
        (liveAt (totals σ) (Reduction.totals v i) (frame a j x) i) rfl ⟨rfl,mem,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩
      exact ⟨z,p.before (q.before (r.before fetch)),hz⟩
    · rw [ite_eq_left (by omega : 7 < i)] at hd
      obtain ⟨z,r,hz⟩ := taken (R := area c) (M := M) (N := N) (p := σ.reg 161)
        (dest := σ.pc 170)
        (v := 1) hd hc rfl rfl (by decide)
      rw [Reduction.totals,ite_eq_right he]
      exact ⟨z,p.before (q.before r),hz.tail rfl⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill

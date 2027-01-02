import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionStore

/-! # Loading shared slots into warp zero on both decision paths -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open PtxSym.Block.Warp Pass

set_option maxRecDepth 28672
set_option maxHeartbeats 11500000

variable {m : Mode} {T : Type} {P : Machine T} {t : T} {s : Thread} {M N : Mem}
    {R : WriteSet}
  {a n : ℕ} {i j x c : ℕ} {v : ℕ → ℤ}

theorem selectWarp (hc : (P.env t).code = m.code)
    (hw : (P.env t).window = 0) (hi : i < 256)
    (hs : Abs s (m.atSite 216 199) (waiting m a n j x i)) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z (if i < 32 then m.atSite 219 202 else m.result.pc) (liveAt (m.result) 0 (m.finalFrame a n j x) i) := by
  modes m <;>
  · obtain ⟨b,p,hb⟩ := straight (R := R) (M := M) (N := N) hs hc hw 2 []
      ((m.atSite 217 189,gt i 31)::liveAt (m.result) 0 (m.finalFrame a n j x) i) rfl (by live)
    rw [gt_eq hi (by decide)] at hb
    split <;> rename_i h
    · rw [ite_eq_right (by omega : ¬31 < i)] at hb
      obtain ⟨b',q,h'⟩ := fall (R := R) (M := M) (N := N) (p := m.atSite 217 189) (dest := m.result.pc)
        hb hc rfl rfl
      exact ⟨b',p.before q,h'.tail rfl⟩
    · rw [ite_eq_left (by omega : 31 < i)] at hb
      obtain ⟨b',q,h'⟩ := taken (R := R) (M := M) (N := N) (p := m.atSite 217 189) (dest := m.result.pc)
        (v := 1) hb hc rfl rfl (by decide)
      exact ⟨b',p.before q,h'.tail rfl⟩

theorem read (hc : (P.env t).code = m.code)
    (hw : (P.env t).window = 0) (tbl : Table (P.env t) c) (snap : Snapshot c v M)
    (hi : i < 32) (hs : Abs s (m.atSite 216 199) (waiting m a n j x i)) :
    ∃ z, Lane P t (area c) M N s z blank ∧
      Abs z (m.totals.pc) (liveAt (m.totals) (Reduction.totals v i) (m.finalFrame a n j x) i) := by
  modes m <;>
  · obtain ⟨b,p,hb⟩ := selectWarp (R := area c) (M := M) (N := N) hc hw (by omega) hs
    rw [ite_eq_left hi] at hb
    obtain ⟨d,q,hd⟩ := straight (R := area c) (M := M) (N := N) hb hc hw 3 []
      ((m.atSite 220 192,gt i 7)::liveAt (m.totals) 0 (m.finalFrame a n j x) i) rfl (by live)
    rw [gt_eq (by omega : i < 256) (by decide)] at hd
    by_cases he : i < 8
    · rw [ite_eq_right (by omega : ¬7 < i)] at hd
      obtain ⟨k,r,hk⟩ := fall (R := area c) (M := M) (N := N) (p := m.atSite 220 192)
        (dest := m.totals.pc) hd hc rfl rfl
      have mem := snap.read tbl he
      rw [← readAt_eq he] at mem
      obtain ⟨z,fetch,hz⟩ := straight (R := area c) (M := M) (N := N) hk hc hw
        1 [u (lo (Reduction.totals v i)),u (Sum.hi (Reduction.totals v i))]
        (liveAt (m.totals) (Reduction.totals v i) (m.finalFrame a n j x) i) rfl ⟨rfl,mem,(by live)⟩
      exact ⟨z,p.before (q.before (r.before fetch)),hz⟩
    · rw [ite_eq_left (by omega : 7 < i)] at hd
      obtain ⟨z,r,hz⟩ := taken (R := area c) (M := M) (N := N) (p := m.atSite 220 192)
        (dest := m.totals.pc)
        (v := 1) hd hc rfl rfl (by decide)
      rw [Reduction.totals,ite_eq_right he]
      exact ⟨z,p.before (q.before r),hz.tail rfl⟩


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

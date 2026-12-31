import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SplitFrame

/-!
# Loading the warp totals for each split reduction
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Split
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Refill (Saved liveAt)

variable {T : Type} {P : Machine T} {t : T} {M N : Mem} {s : Thread} {i c pc n flag : ℕ}
  {C : List PInstr} {v : Values} {ρ : Saved} {ready : ℕ → SymRegs} {a b : Stage}

/-- The first warp reloads the eight totals. The other warps skip the
second tree, keeping the zero pair assigned before the branch. -/
structure LoadSite (C : List PInstr) (pc n flag : ℕ) (ready : ℕ → SymRegs)
    (a b : Stage) (ρ : Saved) : Prop where
  select : ∀ i, Pure C pc n (ready i) (liveAt b 0 ρ i)
  warp : ∀ i, look (liveAt b 0 ρ i) 201 = some (gt i 31)
  branch : C[pc+n]? = some (some (201,true),.bra b.pc)
  setup : ∀ i, Pure C (pc+n+1) 4 (liveAt b 0 ρ i) ((flag,gt i 7)::liveAt a 0 ρ i)
  fresh : ∀ i, look (liveAt a 0 ρ i) flag = none
  skip : C[pc+n+1+4]? = some (some (flag,true),.bra a.pc)
  len : ((C.drop (pc+n+1+4+1)).take 1).length = 1
  next : pc+n+1+4+1+1 = a.pc
  fetch : ∀ e M N i x R, ReadVector e R M (.sp .shared) 8 (readAt i).toNat
      [u (lo x),u (hi x)] →
    Block.check e R M N ((C.drop (pc+n+1+4+1)).take 1)
      ((flag,0)::liveAt a 0 ρ i) [u (lo x),u (hi x)] [] (fun z => Live z (liveAt a x ρ i))

theorem LoadSite.other (h : LoadSite C pc n flag ready a b ρ)
    (hc : (P.env t).code = C) (hw : (P.env t).window = 0) (hi : i < 256) (large : ¬i < 32)
    (hs : Abs s pc (ready i)) :
    ∃ z, Lane P t blank M N s z blank ∧ Abs z b.pc (liveAt b 0 ρ i) := by
  obtain ⟨y,p,hy⟩ := (h.select i).run (R := blank) (M := M) (N := N) hc hw hs
  have warp := h.warp i
  rw [gt_eq hi (by decide),ite_eq_left (by omega : 31 < i)] at warp
  obtain ⟨z,q,hz⟩ := taken (R := blank) (M := M) (N := N) hy hc h.branch warp (by decide)
  exact ⟨z,p.before q,hz⟩

theorem LoadSite.read (h : LoadSite C pc n flag ready a b ρ)
    (hc : (P.env t).code = C) (hw : (P.env t).window = 0) (tbl : Table (P.env t) c)
    (snap : Snapshot c v M) (hi : i < 32) (hs : Abs s pc (ready i)) :
    ∃ z, Lane P t (area c) M N s z blank ∧ Abs z a.pc (liveAt a (Reduction.totals v i) ρ i) := by
  have small : i < 256 := by omega
  obtain ⟨y,p,hy⟩ := (h.select i).run (R := area c) (M := M) (N := N) hc hw hs
  have warp := h.warp i
  rw [gt_eq small (by decide),ite_eq_right (by omega : ¬31 < i)] at warp
  obtain ⟨d,q,hd⟩ := fall (R := area c) (M := M) (N := N) hy hc h.branch warp
  obtain ⟨k,r,hk⟩ := (h.setup i).run (R := area c) (M := M) (N := N) hc hw hd
  rw [gt_eq small (by decide)] at hk
  have pre := p.before (q.before r)
  have top (w : UInt64) : look ((flag,w)::liveAt a 0 ρ i) flag = some w := by
    rw [look,Nat.beq_refl,Bool.cond_true]
  by_cases read : i < 8
  · rw [ite_eq_right (by omega : ¬7 < i)] at hk
    obtain ⟨l,g,hl⟩ := fall (R := area c) (M := M) (N := N) hk hc h.skip (top _)
    have mem := snap.read tbl read
    rw [← readAt_eq read] at mem
    obtain ⟨z,f,hz⟩ := straight (R := area c) (M := M) (N := N) hl hc hw 1
      [u (lo (Reduction.totals v i)),u (Sum.hi (Reduction.totals v i))]
      (liveAt a (Reduction.totals v i) ρ i) h.len (h.fetch _ _ _ _ _ _ mem)
    rw [h.next] at hz
    exact ⟨z,pre.before (g.before f),hz⟩
  · rw [ite_eq_left (by omega : 7 < i)] at hk
    obtain ⟨z,g,hz⟩ := taken (R := area c) (M := M) (N := N) hk hc h.skip (top _) (by decide)
    rw [Reduction.totals,ite_eq_right read]
    exact ⟨z,pre.before g,hz.tail (h.fresh i)⟩

theorem LoadSite.consume {m : ℕ} {G : Machine (CTA m)} {x : State (CTA m)} {group : Fin m}
    (h : LoadSite C pc n flag ready a b ρ) (dev : Device G C)
    (ha : a.saved = []) (hb : b.saved = []) (tree : Path C (Refill.bank ρ 0) a b 3)
    (snap : Snapshot group v x.mem) (hs : At group x pc (fun t => ready t.2.val)) :
    Pass.Ready G group x (area group) (Pass.Reduced b v ρ) :=
  Pass.consume hs dev ha hb tree
    (fun t ht hi _ => h.read (dev.code t) (dev.window t) (dev.localTable ht) snap hi)
    (fun t _ hi _ => h.other (dev.code t) (dev.window t) t.2.isLt hi)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Split

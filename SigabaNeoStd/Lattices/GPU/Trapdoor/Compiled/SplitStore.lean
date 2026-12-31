import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SplitFrame

/-!
# Writing three partials to the same eight shared pairs
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Split
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Refill (Saved liveAt)
open Pass

variable {T : Type} {P : Machine T} {t : T} {M N : Mem} {s : Thread} {i c pc : ℕ}
  {C : List PInstr} {st : Stage} {v : Values} {ρ : Saved}

/-- The predicate and byte address are computed once, before the first
store. The other two stores reuse them after a barrier. -/
structure StoreSite (C : List PInstr) (pc : ℕ) (st : Stage) (ρ : Saved) : Prop where
  branch : C[pc]? = some (some (193,true),.bra (pc+2))
  flag : ∀ x i, look (liveAt st x ρ i) 193 = some (valueTest i)
  skip : ∀ x i, Live (liveAt st x ρ i) (Refill.list ρ i)
  len : ((C.drop (pc+1)).take 1).length = 1
  write : ∀ e M N i x W, WriteVector e N (.sp .shared) 8 (putAt i).toNat
      [u (lo x),u (hi x)] W →
    Block.check e blank M N ((C.drop (pc+1)).take 1)
      (liveAt st x ρ i) [] [W] (fun z => Live z (Refill.list ρ i))

theorem StoreSite.run (h : StoreSite C pc st ρ)
    (hc : (P.env t).code = C) (hw : (P.env t).window = 0)
    (tbl : Table (P.env t) c) (snap : Snapshot c v N) (hi : i < 256)
    (hs : Abs s pc (Pass.totals st v ρ i)) :
    ∃ z, Lane P t blank M N s z (share c i) ∧ Abs z (pc+2) (Refill.list ρ i) := by
  have he := h.flag (inWarp v (i/32) (i%32)) i
  rw [valueTest_eq _ hi] at he
  unfold share
  by_cases h0 : i%32 = 0
  · rw [ite_eq_left h0] at he ⊢
    have hl : i/32 < 8 := by omega
    have hr : inWarp v (i/32) (i%32) = Reduction.totals v (i/32) := by
      rw [h0,Reduction.totals,ite_eq_left hl]
      rfl
    obtain ⟨b,p,hb⟩ := fall (R := blank) (M := M) (N := N) hs hc h.branch he
    have mem := snap.write tbl hl
    rw [← putAt_eq hl,show 32*(i/32) = i by omega,← hr] at mem
    obtain ⟨z,r,hz⟩ := Block.block (R := blank) (M := M) (N := N) hb hc hw 1 []
      [slot c (i/32)] (Refill.list ρ i) h.len (fun _ _ e => e.elim) (h.write _ _ _ _ _ _ mem)
    have eq : written [slot c (i/32)] = slot c (i/32) := by funext l;simp [written,blank]
    rw [eq] at r
    exact ⟨z,p.before r,hz⟩
  · rw [ite_eq_right h0] at he ⊢
    obtain ⟨z,r,hz⟩ := taken (R := blank) (M := M) (N := N) hs hc h.branch he (by decide)
    exact ⟨z,r,hz.sub (h.skip _ _).sub⟩

variable (f : Form) (base w : ℕ) (a b : Values) (block : ℕ) (p : UInt64)

theorem firstStore : StoreSite (program f base w).body 183 firstSum (afterStore a b block) := by
  cases f <;> exact ⟨rfl,fun _ _ => rfl,fun _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩,
    rfl,fun _ _ _ _ _ _ mem => ⟨mem,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩⟩

theorem crossStore : StoreSite (program f base w).body 381 crossSum (later b p) := by
  cases f <;> exact ⟨rfl,fun _ _ => rfl,fun _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩,
    rfl,fun _ _ _ _ _ _ mem => ⟨mem,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩⟩

theorem highStore : StoreSite (program f base w).body 563 highSum (later b p) := by
  cases f <;> exact ⟨rfl,fun _ _ => rfl,fun _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩,
    rfl,fun _ _ _ _ _ _ mem => ⟨mem,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩⟩

def waitFirst (a b : Values) (block i : ℕ) :=
  (198,u i)::Refill.list (afterStore a b block) i

theorem initialStore (hc : (P.env t).code = (program f base w).body)
    (hw : (P.env t).window = 0) (tbl : Table (P.env t) c)
    (snap : Snapshot c v N) (hi : i < 256)
    (hs : Abs s 177 (Pass.totals firstSum v (firstFrame f a b block) i)) :
    ∃ z, Lane P t blank M N s z (share c i) ∧ Abs z 186 (waitFirst a b block i) := by
  obtain ⟨y,r,hy⟩ := straight (R := blank) (M := M) (N := N) hs hc hw 6 []
    (Pass.totals firstSum v (afterStore a b block) i) (by cases f <;> rfl)
    (by cases f <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  obtain ⟨d,q,hd⟩ := (firstStore f base w a b block).run (M := M) hc hw tbl snap hi hy
  obtain ⟨z,u,hz⟩ := straight (R := blank) (M := M) (N := N) hd hc hw 1 []
    (waitFirst a b block i) (by cases f <;> rfl)
    (by cases f <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  exact ⟨z,r.before (q.after u (fun _ _ e => e.elim)),hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Split

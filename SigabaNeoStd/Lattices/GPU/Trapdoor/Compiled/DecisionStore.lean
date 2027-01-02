import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionFrame

/-! # Storing the eight plane totals and guarding reuse of shared memory -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open PtxSym.Block.Warp Pass

set_option maxRecDepth 28672
set_option maxHeartbeats 11500000

macro "modes " m:ident : tactic =>
  `(tactic| (
    cases $m:ident
    on_goal 1 => (let $m : Mode := .first)
    on_goal 2 => (let $m : Mode := .refill)))

variable {m : Mode} {T : Type} {P : Machine T} {t : T} {s : Thread} {M N : Mem}
    {R : WriteSet}
  {a n : ℕ} {i j x c : ℕ} {v : ℕ → ℤ}

def beforeStore (m : Mode) (j : ℕ) : ℕ := if j = 0 then m.atSite 210 194 else m.atSite 209 193

theorem guard (hc : (P.env t).code = m.code) (hw : (P.env t).window = 0)
    (hj : j < 11) {z : ℤ} (hs : Abs s (m.subtotal.pc) (liveAt (m.subtotal) z (m.frame a n j x) i)) :
    ∃ b, Lane P t R M N s b blank ∧
      Abs b (beforeStore m j) (liveAt (m.subtotal) z (m.frame a n j x) i) := by
  modes m <;>
  · have e : (if (u j).toNat % 2^32 = 0 then (1:UInt64) else 0) = if j = 0 then 1 else 0 := by
      rw [toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    obtain ⟨b,p,hb⟩ := straight (R := R) (M := M) (N := N) hs hc hw 1 []
      ((m.atSite 214 187,if j = 0 then 1 else 0)::liveAt (m.subtotal) z (m.frame a n j x) i) rfl
      ⟨congrArg some e,by live⟩
    rw [beforeStore]
    split
    · rename_i h
      rw [ite_eq_left h] at hb
      obtain ⟨b',q,h'⟩ := taken (R := R) (M := M) (N := N) (p := m.atSite 214 187) (dest := m.atSite 210 194)
        (v := 1) hb hc rfl rfl (by decide)
      exact ⟨b',p.before q,h'.tail rfl⟩
    · rename_i h
      rw [ite_eq_right h] at hb
      obtain ⟨b',q,h'⟩ := fall (R := R) (M := M) (N := N) (p := m.atSite 214 187) (dest := m.atSite 210 194)
        hb hc rfl rfl
      exact ⟨b',p.before q,h'.tail rfl⟩

def waiting (m : Mode) (a n j x i : ℕ) : SymRegs :=
  (m.atSite 217 189,gt i 31)::list (m.finalFrame a n j x) i

theorem threadNarrow (hi : i < 256) : low32 (u i) = u i := by
  unfold low32
  rw [toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega)]

theorem warpFlag (hi : i < 256) (hc : (P.env t).code = m.code)
    (hw : (P.env t).window = 0) (hs : Abs s (m.atSite 213 197) (list (m.frame a n j x) i)) :
    ∃ b, Lane P t blank M N s b blank ∧ Abs b (m.atSite 215 198) (waiting m a n j x i) := by
  cases m
  · obtain ⟨d,q,hd⟩ := straight (R := blank) (M := M) (N := N) hs hc hw 1 []
      ((216,u i)::list (Mode.first.frame a n j x) i) rfl ⟨congrArg some (threadNarrow hi),by live⟩
    obtain ⟨b,r,hb⟩ := straight (R := blank) (M := M) (N := N) hd hc hw 1 []
      (waiting .first a n j x i) rfl (by live)
    exact ⟨b,q.before r,hb⟩
  · exact straight hs hc hw 1 [] _ rfl (by live)

theorem write (hc : (P.env t).code = m.code)
    (hw : (P.env t).window = 0) (tbl : Table (P.env t) c) (snap : Snapshot c v N)
    (hi : i < 256)
    (hs : Abs s (m.atSite 210 194) (liveAt (m.subtotal) (inWarp v (i/32) (i%32)) (m.frame a n j x) i)) :
    ∃ b, Lane P t blank M N s b (share c i) ∧ Abs b (m.atSite 215 198) (waiting m a n j x i) := by
  modes m <;>
  · obtain ⟨b,p,hb⟩ := straight (R := blank) (M := M) (N := N) hs hc hw 1 []
      ((m.atSite 215 188,valueTest i)::liveAt (m.subtotal) (inWarp v (i/32) (i%32)) (m.frame a n j x) i) rfl
      (by live)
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
        (p := m.atSite 215 188) (dest := m.atSite 213 197) rfl rfl
      have mem := snap.write tbl hl
      rw [← putAt_eq hl,← hp] at mem
      obtain ⟨q,wr,hq⟩ := Block.block (R := blank) (M := M) (N := N)
        hd hc hw 1 [] [slot c w] (list (m.frame a n j x) i) rfl
        (fun _ _ e => e.elim) ⟨mem,(by live)⟩
      have e : written [slot c w] = slot c w := by funext l;simp [written,blank]
      rw [e] at wr
      obtain ⟨z,last,hz⟩ := warpFlag (M := M) (N := N) hi hc hw hq
      exact ⟨z,p.before (r.before (wr.after last (fun _ _ e => e.elim))),hz⟩
    · rw [ite_eq_right h] at hb ⊢
      obtain ⟨d,r,hd⟩ := taken (R := blank) (M := M) (N := N) hb hc
        (p := m.atSite 215 188) (v := 1) (dest := m.atSite 213 197) rfl rfl (by decide)
      have clean : Abs d (m.atSite 213 197) (list (m.frame a n j x) i) := hd.sub (Live.sub
        (ρ := (m.atSite 215 188,1)::liveAt (m.subtotal) (inWarp v (i/32) (i%32)) (m.frame a n j x) i)
        (by live))
      obtain ⟨z,last,hz⟩ := warpFlag (M := M) (N := N) hi hc hw clean
      exact ⟨z,p.before (r.before last),hz⟩


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

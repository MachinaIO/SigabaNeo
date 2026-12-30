import SigabaNeoStd.Lattices.GPU.Run.Matrix.Common

namespace SigabaNeo.Lattices.GPU.Matrix

open PtxSym PtxSym.Grid SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {Q : Prog Unit Nat Nat Loc Reg} {WL : Loc → Prop}
  {p : Shape} {m : Op} {a : ℕ} {M : Fin a → ℕ} {ins : Fin a → ByteArray}
  {pA iD oD : UInt64} {inA : Fin a → UInt64} {outA sA : UInt64}
  {c t i : ℕ} {s : TState Reg}

private theorem global_index (c : ℕ) (ht : t < 256) :
    UInt64.ofNat (c * 256) + low32 (UInt64.ofNat t) = UInt64.ofNat (c*256+t) := by
  rw [low32_ofNat (by omega), UInt64.ofNat_add]

/-- The first 15 instructions are shared, including the branch around
the status store for every thread except global id 0. -/
theorem boot (X : Context Q WL m.code p.words p.params M ins pA iD oD inA outA sA)
    (hc : c < 2^31) (ht : t < 256) (h : Abs s 0 (initial c t)) :
    ∃ z, Prologue Q WL s z (c*256+t) ∧ Abs z 15 (pointers pA iD oD (c*256+t)) := by
  have hC := X.code
  obtain ⟨s1, r1, h1⟩ := h.block (WL := WL) hC 6 [pA,iD,oD,sA]
    [(3,pA),(4,iD),(5,oD),(6,sA),(7,UInt64.ofNat c),(8,256),(2,UInt64.ofNat t)]
    (by cases m <;> rfl) (by
      have h0 := X.p0
      have h1 := X.p1
      have h2 := X.p2
      have h5 := X.p5
      cases m <;> exact ⟨h0, h1, h2, h5, by live⟩)
  obtain ⟨s2, r2, h2⟩ := Index.wide (WL := WL) h1 hC (dst := 9) (a := .reg 7) (b := .reg 8)
    (by cases m <;> rfl) c 256 (by omega) (by decide) rfl
  let i := c*256+t
  have hi : i < 2^64 := index64 hc ht
  let guard : UInt64 := if UInt64.ofNat i = 0 then 0 else 1
  obtain ⟨s3, r3, h3⟩ := h2.block (WL := WL) hC 4 []
    ((13,guard)::(6,sA)::pointers pA iD oD i) (by cases m <;> rfl) (by
      have he := global_index c ht
      have eq : (if UInt64.ofNat (c*256) + low32 (UInt64.ofNat t) = 0 then (0 : UInt64) else 1) =
          guard := by rw [he]
      cases m <;> exact ⟨congrArg some eq, rfl, rfl, rfl, rfl, congrArg some he, trivial⟩)
  have before := r1.andThen (r2.andThen r3)
  have hb : m.code[11]? = some (some (13,true), .bra 15) := by cases m <;> rfl
  by_cases hz : i = 0
  · have hg : guard = 0 := by simp [guard, hz]
    obtain ⟨s4, r4, h4⟩ := h3.fall (WL := WL) hC hb (congrArg some hg)
    obtain ⟨s5, r5, h5⟩ := h4.block (WL := WL) hC 2 []
      ((14,sA)::(15,0)::pointers pA iD oD i) (by cases m <;> rfl) (by cases m <;> live)
    have hst : (Q.env default).code[s5.pc]? =
        some (none, .st .weak (.sp .global) 4 (.disp 14 64 0) [.reg 15]) := by
      rw [hC,h5.2.1]; cases m <;> rfl
    refine ⟨s5.adv, Prologue.zero (before.andThen (r4.andThen r5)) hz h5.1 hst
      (symSrc_sound (P := Q) h5 rfl) (symSrc_sound (P := Q) (x := 0) h5 rfl)
      X.status X.statusWrites, ?_⟩
    have z := h5.sub (ρ' := pointers pA iD oD i) (Live.sub (by live))
    exact ⟨z.1, congrArg (· + 1) z.2.1, z.2.2⟩
  · have hg : guard ≠ 0 := by
      have hn : UInt64.ofNat i ≠ 0 := fun e => hz ((toNat_ofNat_lt hi).symm.trans (congrArg UInt64.toNat e))
      simp [guard, hn]
    obtain ⟨s4, r4, h4⟩ := h3.taken (WL := WL) hC hb rfl hg
    exact ⟨s4, Prologue.skip (before.andThen r4) hz, h4.sub (Live.sub (by live))⟩

private theorem product (p : Shape) :
    UInt64.ofNat p.degree * UInt64.ofNat p.limbs * UInt64.ofNat p.polys = UInt64.ofNat p.words := by
  rw [Shape.words, Nat.mul_comm p.limbs, UInt64.ofNat_mul, UInt64.ofNat_mul]

/-- Length and bounds check. Inactive lanes still follow the compiled
branch to the exit. All memory accesses before that branch are checked. -/
theorem guard_lane (X : Context Q WL m.code p.words p.params M ins pA iD oD inA outA sA)
    (hp : ValidShape p) (hi : i < 2^64) (h : Abs s 15 (pointers pA iD oD i))
    {v : UInt64}
    (active : i < p.words → ∀ z, Abs z 23 (args iD oD i p) → Body Q WL z i p.words v) :
    Body Q WL s i p.words v := by
  have hC := X.code
  have h0 := X.prm 0 (by simp [Shape.params])
  have h1 := X.prm 1 (by simp [Shape.params])
  have h2 := X.prm 2 (by simp [Shape.params])
  let g : UInt64 := if p.words ≤ i then 1 else 0
  have he : (if (UInt64.ofNat p.degree * UInt64.ofNat p.limbs *
      UInt64.ofNat p.polys).toNat ≤ (UInt64.ofNat i).toNat then 1 else 0) = g := by
    rw [product, toNat_ofNat_lt hp.bounds.1, toNat_ofNat_lt hi]
  obtain ⟨z, rz, hz⟩ := h.block (WL := WL) hC 7 [UInt64.ofNat p.limbs,
    UInt64.ofNat p.degree, UInt64.ofNat p.polys] ((22,g)::args iD oD i p)
    (by cases m <;> rfl) (by
      cases m <;> exact ⟨h0,h1,h2,congrArg some he,by live⟩)
  have hb : m.code[22]? = some (some (22,true), .bra m.exitPC) := by cases m <;> rfl
  by_cases hl : i < p.words
  · have hg : g = 0 := by simp [g, not_le.mpr hl]
    obtain ⟨z',r',hz'⟩ := hz.fall (WL := WL) hC hb (congrArg some hg)
    exact (active hl z' (hz'.sub (Live.sub (by live)))).prepend (rz.andThen r')
  · have hg : g ≠ 0 := by simp [g, le_of_not_gt hl]
    obtain ⟨z',r',hz'⟩ := hz.taken (WL := WL) hC hb rfl hg
    refine ⟨z', ?_, hz'.1, by rw [hC, hz'.2.1]; exact m.exit⟩
    rw [ite_eq_right hl]
    exact rz.andThen r'

theorem load_table (hC : (Q.env default).code = m.code)
    (h : Abs s 23 (args iD oD i p)) {tableA : UInt64}
    (hr : RdG Q WL (off iD (16*m.tableSlot)) tableA) :
    ∃ z, Reach Q WL s z [] ∧ Abs z 25 (startData iD oD i p tableA) := by
  exact h.block (WL := WL) hC 2 [tableA] _ (by cases m <;> rfl)
    (by cases m <;> exact ⟨hr,by live⟩)

end SigabaNeo.Lattices.GPU.Matrix

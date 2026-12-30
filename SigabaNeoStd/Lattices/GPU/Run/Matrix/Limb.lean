import SigabaNeoStd.Lattices.GPU.Run.Matrix.Common

namespace SigabaNeo.Lattices.GPU.Matrix

open PtxSym PtxSym.Grid SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-! nvcc emitted the same ten-instruction pattern twice. One occurrence
divides the lane index by the degree and the next takes the remainder
modulo the limb count. Both wide and narrow paths are proved. -/

variable {Q : Prog Unit Nat Nat Loc Reg} {WL : Loc → Prop}
  {m : Op} {s : TState Reg}

private def pc (r : Bool) := if r then 35 else 25
private def dst (r : Bool) := if r then 35 else 28
private def lhs (r : Bool) := if r then 28 else 12
private def rhs (r : Bool) := if r then 17 else 18

private def saved (r : Bool) (iD oD tbl : UInt64) (i l : ℕ) : SymRegs :=
  let rest := [(5,oD), (12,UInt64.ofNat i), (23,iD), (24,tbl)]
  if r then rest else (17,UInt64.ofNat l)::rest

private def operands (r : Bool) (x y : ℕ) : SymRegs :=
  [(lhs r,UInt64.ofNat x), (rhs r,UInt64.ofNat y)]

private theorem divrem (hC : (Q.env default).code = m.code) (r : Bool)
    (x y : ℕ) (hx : x < 2^64) (hy : y < 2^64) (hp : 0 < y)
    (iD oD tbl : UInt64) (i l : ℕ)
    (matchX : r = false → x = i)
    (h : Abs s (pc r) (operands r x y ++ saved r iD oD tbl i l)) :
    ∃ z, Reach Q WL s z [] ∧ Abs z (pc r + 10)
      ((dst r, UInt64.ofNat (Index.quotient r x y)) :: saved r iD oD tbl i l) := by
  let a := UInt64.ofNat x
  let b := UInt64.ofNat y
  let g : UInt64 := if ((a ||| b) &&& 18446744069414584320) = 0 then 1 else 0
  let keep := saved r iD oD tbl i l
  have hmask : ((a ||| b) &&& 18446744069414584320) = 0 ↔ x < 2^32 ∧ y < 2^32 := by
    rw [Index.high_mask, toNat_ofNat_lt hx, toNat_ofNat_lt hy]
  obtain ⟨z, rz, hz⟩ := h.block (WL := WL) hC 3 []
    ((dst r-1,g)::(operands r x y ++ keep))
    (by cases m <;> cases r <;> rfl) (by
      cases r
      · obtain rfl := matchX rfl
        cases m <;> live
      · cases m <;> live)
  have hb : m.code[pc r+3]? = some (some (dst r-1,true), .bra (pc r+6)) := by
    cases m <;> cases r <;> rfl
  by_cases hn : x < 2^32 ∧ y < 2^32
  · have hg : g ≠ 0 := by simp [g, hmask.mpr hn]
    obtain ⟨u,ru,hu⟩ := hz.taken (WL := WL) hC hb (v := g) (by cases r <;> rfl) hg
    obtain ⟨v,rv,hv⟩ := hu.block (WL := WL) hC 2 []
      ((dst r+1,low32 b)::(dst r+2,low32 a)::keep)
      (by cases m <;> cases r <;> rfl) (by
        cases r
        · obtain rfl := matchX rfl
          cases m <;> live
        · cases m <;> live)
    have hd : m.code[pc r+8]? = some (none, .alu (Index.quotOp r 32) (dst r+3)
        [.reg (dst r+2),.reg (dst r+1)]) := by cases m <;> cases r <;> rfl
    obtain ⟨w,rw',hw⟩ := Index.divide (WL := WL) hv hC r 32 hd x y (by decide) hn.1 hn.2 hp (by
      dsimp only [a,b]
      rw [low32_ofNat hn.1, low32_ofNat hn.2]
      cases r <;> rfl)
    have hq : Index.quotient r x y < 2^32 := by
      cases r
      · exact lt_of_le_of_lt (Nat.div_le_self _ _) hn.1
      · exact lt_of_le_of_lt (Nat.mod_le _ _) hn.1
    obtain ⟨z',rz',hz'⟩ := hw.block (WL := WL) hC 1 []
      ((dst r,low32 (UInt64.ofNat (Index.quotient r x y)))::keep)
      (by cases m <;> cases r <;> rfl) (by cases m <;> cases r <;> live)
    rw [low32_ofNat hq] at hz'
    exact ⟨z',rz.andThen (ru.andThen (rv.andThen (rw'.andThen rz'))), hz'⟩
  · have hg : g = 0 := by simp [g, mt hmask.mp hn]
    obtain ⟨u,ru,hu⟩ := hz.fall (WL := WL) hC hb (by cases r <;> exact congrArg some hg)
    have hd : m.code[pc r+4]? = some (none, .alu (Index.quotOp r 64) (dst r)
        [.reg (lhs r),.reg (rhs r)]) := by cases m <;> cases r <;> rfl
    obtain ⟨v,rv,hv⟩ := Index.divide (WL := WL) hu hC r 64 hd x y le_rfl hx hy hp (by cases r <;> rfl)
    have hj : m.code[pc r+5]? = some (none, .bra (pc r+10)) := by cases m <;> cases r <;> rfl
    obtain ⟨w,rw',hw⟩ := hv.jump (WL := WL) hC hj
    refine ⟨w,rz.andThen (ru.andThen (rv.andThen rw')), hw.sub (Live.sub ?_)⟩
    cases r
    · obtain rfl := matchX rfl
      live
    · live

def atLimb (iD oD tableA : UInt64) (i : ℕ) (p : Shape) : SymRegs :=
  [(35,UInt64.ofNat (p.limb i)),(5,oD),(12,UInt64.ofNat i),(23,iD),(24,tableA)]

theorem find_limb (hC : (Q.env default).code = m.code)
    {p : Shape} (hp : ValidShape p) {i : ℕ} (hi : i < p.words)
    {iD oD tbl : UInt64} (h : Abs s 25 (startData iD oD i p tbl)) :
    ∃ z, Reach Q WL s z [] ∧ Abs z 45 (atLimb iD oD tbl i p) := by
  obtain ⟨hN,hl,hd,_⟩ := hp.bounds
  obtain ⟨u, ru, hu⟩ := divrem (WL := WL) hC false i p.degree (hi.trans hN) hd
    hp.degree_pos iD oD tbl i p.limbs (fun _ => rfl) (h.sub (Live.sub (by live)))
  obtain ⟨v,rv,hv⟩ := divrem (WL := WL) hC true (i / p.degree) p.limbs
    (lt_of_le_of_lt (Nat.div_le_self _ _) (hi.trans hN)) hl hp.limbs_pos iD oD tbl i p.limbs
    (by simp) (hu.sub (Live.sub (by live)))
  exact ⟨v,ru.andThen rv,hv⟩

end SigabaNeo.Lattices.GPU.Matrix

import SigabaNeoStd.Lattices.GPU.Run.Switching.Lift

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000


namespace Lift

variable {m : Mode} {p : Param m} {P : Machine (GridId p)} {x : Data} {L : Layout m}
    {t : GridId p} {c : Fin p.grid} {s : Thread} {i j : ℕ}


/-! The control-flow checks depend only on the decoded program. The
snapshots separately check the actual operand registers and every live
value of the surrounding unrolled computation. -/

def Shape (C : List PInstr) (a : Site) (d : ℕ) : Prop :=
  C[a.test]? = some (some (a.flag,true),.bra a.donePC) ∧
  ((C.drop (a.test+1)).take a.checkSize).length = a.checkSize ∧
  C[a.selectPC]? = some (some (a.fits,true),.bra a.smallPC) ∧
  ((C.drop (a.selectPC+1)).take a.extra).length = a.extra ∧
  C[a.widePC]? = some (none,.alu (.rem 64 false) a.dest [.reg a.wideNum,.reg d]) ∧
  C[a.widePC+1]? = some (none,.bra a.donePC) ∧
  ((C.drop a.smallPC).take (a.extra+2)).length = a.extra+2 ∧
  C[a.narrowPC]? = some (none,.alu (.rem 32 false) a.narrowOut
    [.reg a.narrowNum,.reg a.narrowDen]) ∧
  ((C.drop (a.narrowPC+1)).take 1).length = 1

theorem shape (m : Mode) (r : Fin 8) : Shape (code m) (site m r) (denom m) := by
  cases m <;> fin_cases r <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def Verified (C : List PInstr) (a : Site) (d : ℕ) (e : Env Reg Loc) (R : WriteSet)
    (M N : Mem) (ρ : SymRegs) (v q z : UInt64) :=
  let run := fun pc n before after =>
    check e R M N ((C.drop pc).take n) before [] [] (fun σ => Live σ after)
  let start := beginRem a d v q ρ
  let test := chooseRem a d v q ρ
  let small := narrowRem a d v q ρ
  let big := bigRem a d v q ρ
  look start a.flag = some (bit ((mag v).toNat < q.toNat)) ∧
  Live start (words a d v q (mag v) ρ) ∧
  run (a.test+1) a.checkSize start test ∧
  look test a.fits = some (smallTest v q) ∧
  run (a.selectPC+1) a.extra test big ∧
  look big a.wideNum = some (mag v) ∧
  look big d = some q ∧
  Live ((a.dest,z)::big) (words a d v q z ρ) ∧
  run a.smallPC (a.extra+2) test small ∧
  look small a.narrowNum = some (low32 (mag v)) ∧
  look small a.narrowDen = some (low32 q) ∧
  run (a.narrowPC+1) 1 ((a.narrowOut,z)::small) (words a d v q (low32 z) ρ)

theorem verified (p : Param m) (L : Layout m) (t : GridId p) (r : Fin 8)
    (e : Env Reg Loc) (R : WriteSet) (M N : Mem) (v q z : UInt64) :
    Verified (code m) (site m r) (denom m) e R M N (frame p L t r) v q z := by
  have proof :=
    And.intro (Eq.refl (some (bit ((mag v).toNat < q.toNat)))) <|
    And.intro (expect (words (site m r) (denom m) v q (mag v) (frame p L t r))) <|
    And.intro (expect (chooseRem (site m r) (denom m) v q (frame p L t r))) <|
    And.intro (Eq.refl (some (smallTest v q))) <|
    And.intro (expect (bigRem (site m r) (denom m) v q (frame p L t r))) <|
    And.intro (Eq.refl (some (mag v))) <|
    And.intro (Eq.refl (some q)) <|
    And.intro (expect (words (site m r) (denom m) v q z (frame p L t r))) <|
    And.intro (expect (narrowRem (site m r) (denom m) v q (frame p L t r))) <|
    And.intro (Eq.refl (some (low32 (mag v)))) <|
    And.intro (Eq.refl (some (low32 q))) <|
    expect (words (site m r) (denom m) v q (low32 z) (frame p L t r))
  cases m <;> fin_cases r <;> ptx_trace proof

end Lift

end SigabaNeo.Lattices.GPU.Switching

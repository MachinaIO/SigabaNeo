import SigabaNeoStd.Lattices.GPU.Run.Project.U32.Tail

namespace SigabaNeo.Lattices.GPU.Project.U32
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

open Raw
variable {p : Param} {P : Machine (Id p)} {t : Id p} {L : Layout}
  {f : Data} {s : Thread} {N M : Mem} {j : ℕ}


/-! The projection flag is zero twice. Each occurrence is a signed
eight-bit parameter load followed by a sign extension in the decoded PTX. -/

def nextRegs (t : Id p) (L : Layout) : SymRegs :=
  (486,1)::postRegs t L

theorem projection (D : Narrow p P L f) (h : Abs s 290 (postRegs t L)) :
    ∃ a, Last P t 4 f s a blank ∧ Abs a 556 (postRegs t L) := by
  obtain ⟨a,r₀,h₀⟩ := straight (R := lastReads 4 t) (M := work p 4 P f) (N := result p 4 P f)
    h (D.codeEq t) (D.window t) 1 [0] ((257,0)::postRegs t L) rfl
    ⟨again (D.flag t),by live⟩
  obtain ⟨b,r₁,h₁⟩ := extend_flag (R := lastReads 4 t) (M := work p 4 P f) (N := result p 4 P f)
    h₀ (D.codeEq t) (r := 257) rfl rfl
  obtain ⟨c,r₂,h₂⟩ := straight (R := lastReads 4 t) (M := work p 4 P f) (N := result p 4 P f)
    h₁ (D.codeEq t) (D.window t) 2 [] ((258,1)::(259,0)::postRegs t L) rfl (by live)
  obtain ⟨a',r₃,h₃⟩ := taken (R := lastReads 4 t) (M := work p 4 P f) (N := result p 4 P f)
    h₂ (D.codeEq t) (p := 258) (dest := 296) (v := 1) rfl rfl (by decide)
  obtain ⟨b',r₄,h₄⟩ := straight (R := lastReads 4 t) (M := work p 4 P f) (N := result p 4 P f)
    h₃ (D.codeEq t) (D.window t) 1 [] ((260,1)::(259,0)::postRegs t L) rfl (by live)
  obtain ⟨c',r₅,h₅⟩ := taken (R := lastReads 4 t) (M := work p 4 P f) (N := result p 4 P f)
    h₄ (D.codeEq t) (p := 260) (dest := 535) (v := 1) rfl rfl (by decide)
  obtain ⟨u,r₆,h₆⟩ := straight (R := lastReads 4 t) (M := work p 4 P f) (N := result p 4 P f)
    h₅ (D.codeEq t) (D.window t) 4 [] (nextRegs t L) rfl (by live)
  obtain ⟨v,r₇,h₇⟩ := taken (R := lastReads 4 t) (M := work p 4 P f) (N := result p 4 P f)
    h₆ (D.codeEq t) (p := 486) (dest := 556) (v := 1) rfl rfl (by decide)
  exact ⟨_,r₀.before (r₁.before (r₂.before (r₃.before (r₄.before
    (r₅.before (r₆.before r₇)))))),h₇.sub (Live.sub (by live))⟩

def targetRegs (t : Id p) (L : Layout) : SymRegs :=
  (501,u p.target)::(503,u (idx t/p.degree))::postRegs t L

def dstRegs (t : Id p) (L : Layout) (j : ℕ) : SymRegs :=
  [(798,u j),(507,u (row t)),(514,u (col t))] ++ targetRegs t L

theorem destination (D : Narrow p P L f) (ha : Active t) (h : Abs s 556 (postRegs t L)) :
    ∃ a, Last P t 4 f s a blank ∧ Abs a 885 (dstRegs t L 0) := by
  have hp : idx t/p.degree < 2^32 := (Nat.div_le_self _ _).trans_lt (Nat.lt_trans ha p.nlt)
  have hc := p.clt
  have hr : (u (idx t/p.degree)).toNat = idx t/p.degree := toNat_ofNat_lt (by omega)
  have hs : (u p.matrix.cols).toNat = p.matrix.cols := toNat_ofNat_lt (by omega)
  have pos := p.cols
  have nz := eq_zero p.dst.1 (by have := p.dst.2.trans p.src.2;omega)
  have mask : (if (0+u (idx t/p.degree) ||| u p.matrix.cols) &&& 18446744069414584320 = 0
      then (1:UInt64) else 0) = 1 := by
    rw [UInt64.zero_add,ite_eq_left (high hp hc)]
  obtain ⟨a,r₀,h₀⟩ := straight (R := lastReads 4 t) (M := work p 4 P f) (N := result p 4 P f)
    h (D.codeEq t) (D.window t) 7 [u p.target] ((506,1)::targetRegs t L) rfl
    ⟨again (table_length D t true),congrArg some nz,congrArg some mask,rfl,
     congrArg some (UInt64.zero_add (u (idx t/p.degree))),by live⟩
  obtain ⟨b,r₁,h₁⟩ := taken (R := lastReads 4 t) (M := work p 4 P f) (N := result p 4 P f)
    h₀ (D.codeEq t) (p := 506) (dest := 566) (v := 1) rfl rfl (by decide)
  let args : SymRegs := (509,u (idx t/p.degree))::(508,u p.matrix.cols)::targetRegs t L
  obtain ⟨c,r₂,h₂⟩ := straight (R := lastReads 4 t) (M := work p 4 P f) (N := result p 4 P f)
    h₁ (D.codeEq t) (D.window t) 2 [] args rfl
    ⟨congrArg some (low32_ofNat hp),congrArg some (low32_ofNat hc),by live⟩
  obtain ⟨a',r₃,h₃⟩ := unsigned (R := lastReads 4 t) (M := work p 4 P f) (N := result p 4 P f)
    h₂ (D.codeEq t) true 32 510 509 508 (u (idx t/p.degree)) (u p.matrix.cols) rfl rfl rfl
    (by omega) (by omega) (by omega)
  obtain ⟨b',r₄,h₄⟩ := straight (R := lastReads 4 t) (M := work p 4 P f) (N := result p 4 P f)
    h₃ (D.codeEq t) (D.window t) 2 [0] ((511,0)::(507,u (row t))::targetRegs t L) rfl
    ⟨again (D.flag t),rfl,congrArg some (div_word hp hc),by live⟩
  obtain ⟨c',r₅,h₅⟩ := extend_flag (R := lastReads 4 t) (M := work p 4 P f) (N := result p 4 P f)
    h₄ (D.codeEq t) (r := 511) rfl rfl
  let before : SymRegs := (512,1)::(514,u (col t))::(507,u (row t))::targetRegs t L
  obtain ⟨u',r₆,h₆⟩ := straight (R := lastReads 4 t) (M := work p 4 P f) (N := result p 4 P f)
    h₅ (D.codeEq t) (D.window t) 3 [] before rfl
    ⟨rfl,congrArg some (rem_word (idx t/p.degree) p.matrix.cols),by live⟩
  obtain ⟨v,r₇,h₇⟩ := taken (R := lastReads 4 t) (M := work p 4 P f) (N := result p 4 P f)
    h₆ (D.codeEq t) (p := 512) (dest := 884) (v := 1) rfl rfl (by decide)
  obtain ⟨z,r₈,h₈⟩ := straight (R := lastReads 4 t) (M := work p 4 P f) (N := result p 4 P f)
    h₇ (D.codeEq t) (D.window t) 1 [] (dstRegs t L 0) rfl (by live)
  exact ⟨_,r₀.before (r₁.before (r₂.before (r₃.before (r₄.before
    (r₅.before (r₆.before (r₇.before r₈))))))),h₈⟩

end SigabaNeo.Lattices.GPU.Project.U32

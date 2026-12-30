import SigabaNeoStd.Lattices.GPU.Run.Project.U64.Copy

namespace SigabaNeo.Lattices.GPU.Project.U64
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

open Raw
variable {p : Param} {P : Machine (Id p)} {t : Id p} {L : Layout}
  {f : Data} {s : Thread} {N M : Mem} {j : ℕ}


/-! The first check of round_scale takes the zero-discard path. The second
check is inside the target loop in this instance of the template. -/

def nextRegs (t : Id p) (L : Layout) : SymRegs :=
  (712,1)::postRegs t L

theorem projection (D : Wide p P L f) (h : Abs s 478 (postRegs t L)) :
    ∃ a, Last P t 8 f s a blank ∧ Abs a 926 (postRegs t L) := by
  obtain ⟨a,r₀,h₀⟩ := straight (R := lastReads 8 t) (M := work p 8 P f) (N := result p 8 P f)
    h (D.codeEq t) (D.window t) 1 [0] ((376,0)::postRegs t L) rfl
    ⟨again (D.flag t),by live⟩
  obtain ⟨b,r₁,h₁⟩ := extend_flag (R := lastReads 8 t) (M := work p 8 P f) (N := result p 8 P f)
    h₀ (D.codeEq t) (r := 376) rfl rfl
  obtain ⟨c,r₂,h₂⟩ := straight (R := lastReads 8 t) (M := work p 8 P f) (N := result p 8 P f)
    h₁ (D.codeEq t) (D.window t) 2 [] ((377,1)::(378,0)::postRegs t L) rfl (by live)
  obtain ⟨a',r₃,h₃⟩ := taken (R := lastReads 8 t) (M := work p 8 P f) (N := result p 8 P f)
    h₂ (D.codeEq t) (p := 377) (dest := 484) (v := 1) rfl rfl (by decide)
  obtain ⟨b',r₄,h₄⟩ := straight (R := lastReads 8 t) (M := work p 8 P f) (N := result p 8 P f)
    h₃ (D.codeEq t) (D.window t) 1 [] ((379,1)::(378,0)::postRegs t L) rfl (by live)
  obtain ⟨c',r₅,h₅⟩ := taken (R := lastReads 8 t) (M := work p 8 P f) (N := result p 8 P f)
    h₄ (D.codeEq t) (p := 379) (dest := 907) (v := 1) rfl rfl (by decide)
  obtain ⟨u,r₆,h₆⟩ := straight (R := lastReads 8 t) (M := work p 8 P f) (N := result p 8 P f)
    h₅ (D.codeEq t) (D.window t) 4 [] (nextRegs t L) rfl (by live)
  obtain ⟨v,r₇,h₇⟩ := taken (R := lastReads 8 t) (M := work p 8 P f) (N := result p 8 P f)
    h₆ (D.codeEq t) (p := 712) (dest := 926) (v := 1) rfl rfl (by decide)
  exact ⟨_,r₀.before (r₁.before (r₂.before (r₃.before (r₄.before
    (r₅.before (r₆.before r₇)))))),h₇.sub (Live.sub (by live))⟩

def dstRegs (t : Id p) (L : Layout) (j : ℕ) : SymRegs :=
  (727,u j)::postRegs t L

theorem destination (D : Wide p P L f) (h : Abs s 926 (postRegs t L)) :
    ∃ a, Last P t 8 f s a blank ∧ Abs a 930 (dstRegs t L 0) := by
  have nz := eq_zero p.dst.1 (by have := p.dst.2.trans p.src.2;omega)
  exact straight h (D.codeEq t) (D.window t) 4 [u p.target] (dstRegs t L 0) rfl
    ⟨again (table_length D t true),congrArg some nz,by live⟩

def selectedRegs (t : Id p) (L : Layout) (f : Data) (j : ℕ) : SymRegs :=
  (737,p.value 8 f (idx t) (p.keep j))::dstRegs t L j

theorem pick (D : Wide p P L f) (hj : j < p.target) (h : Abs s 930 (dstRegs t L j)) :
    ∃ a, Last P t 8 f s a blank ∧ Abs a 1729 (selectedRegs t L f j) := by
  have keep := p.retained j hj
  have small := hj.trans_le (p.dst.2.trans p.src.2)
  have rd := (load D t true keep).transport (S := lastReads 8 t) (N := work p 8 P f)
    (fun _ => Or.inr) (fun _ _ => rfl)
  rw [← local_addr true (keep.trans_le p.src.2)] at rd
  have modulus := meta64 D t (197+j) (by omega)
  rw [← meta_offset L small] at modulus
  obtain ⟨a,r₀,h₀⟩ := straight (R := lastReads 8 t) (M := work p 8 P f) (N := result p 8 P f)
    h (D.codeEq t) (D.window t) 1 [0] ((728,0)::dstRegs t L j) rfl
    ⟨again (D.flag t),by live⟩
  obtain ⟨b,r₁,h₁⟩ := extend_flag (R := lastReads 8 t) (M := work p 8 P f) (N := result p 8 P f)
    h₀ (D.codeEq t) (r := 728) rfl rfl
  obtain ⟨c,r₂,h₂⟩ := straight (R := lastReads 8 t) (M := work p 8 P f) (N := result p 8 P f)
    h₁ (D.codeEq t) (D.window t) 9
    [p.metadata 8 (197+j),u (p.keep j),p.value 8 f (idx t) (p.keep j)]
    ((729,1)::selectedRegs t L f j) rfl
    ⟨again modulus,again (read_keep D t hj),rd,by live⟩
  obtain ⟨z,r₃,h₃⟩ := taken (R := lastReads 8 t) (M := work p 8 P f) (N := result p 8 P f)
    h₂ (D.codeEq t) (p := 729) (dest := 1729) (v := 1) rfl rfl (by decide)
  exact ⟨z,r₀.before (r₁.before (r₂.before r₃)),h₃.sub (Live.sub (by live))⟩

def addressRegs (t : Id p) (L : Layout) (f : Data) (j : ℕ) : SymRegs :=
  (1354,u (row t))::(1360,524288)::(1362,u (col t))::selectedRegs t L f j

theorem destinationIndex (D : Wide p P L f) (ha : Active t)
    (h : Abs s 1729 (selectedRegs t L f j)) :
    ∃ a, Last P t 8 f s a blank ∧ Abs a 1746 (addressRegs t L f j) := by
  have hp : idx t/p.degree < 2^32 := (Nat.div_le_self _ _).trans_lt (Nat.lt_trans ha p.nlt)
  have hc := p.clt
  have hr : (u (idx t/p.degree)).toNat = idx t/p.degree := toNat_ofNat_lt (by omega)
  have hs : (u p.matrix.cols).toNat = p.matrix.cols := toNat_ofNat_lt (by omega)
  have pos := p.cols
  have mask : (if (0+u (idx t/p.degree) ||| u p.matrix.cols) &&& 18446744069414584320 = 0
      then (1:UInt64) else 0) = 1 := by
    rw [UInt64.zero_add,ite_eq_left (high hp hc)]
  obtain ⟨a,r₀,h₀⟩ := straight (R := lastReads 8 t) (M := work p 8 P f) (N := result p 8 P f)
    h (D.codeEq t) (D.window t) 4 [] ((1352,1)::selectedRegs t L f j) rfl
    ⟨congrArg some mask,by live⟩
  obtain ⟨b,r₁,h₁⟩ := taken (R := lastReads 8 t) (M := work p 8 P f) (N := result p 8 P f)
    h₀ (D.codeEq t) (p := 1352) (dest := 1737) (v := 1) rfl rfl (by decide)
  let args : SymRegs := (1357,u (idx t/p.degree))::(1356,u p.matrix.cols)::selectedRegs t L f j
  have low : low32 (0+u (idx t/p.degree)) = u (idx t/p.degree) := by
    rw [UInt64.zero_add,low32_ofNat hp]
  obtain ⟨c,r₂,h₂⟩ := straight (R := lastReads 8 t) (M := work p 8 P f) (N := result p 8 P f)
    h₁ (D.codeEq t) (D.window t) 3 [] args rfl
    ⟨congrArg some low,congrArg some (low32_ofNat hc),by live⟩
  obtain ⟨a',r₃,h₃⟩ := unsigned (R := lastReads 8 t) (M := work p 8 P f) (N := result p 8 P f)
    h₂ (D.codeEq t) true 32 1358 1357 1356 (u (idx t/p.degree)) (u p.matrix.cols) rfl rfl rfl
    (by omega) (by omega) (by omega)
  have div := div_word hp hc
  have rem : 0+u (idx t/p.degree) - low32 (u (idx t/p.degree) / u p.matrix.cols)*u p.matrix.cols =
      u (col t) := by rw [UInt64.zero_add,div,Raw.rem_word];rfl
  obtain ⟨z,r₄,h₄⟩ := straight (R := lastReads 8 t) (M := work p 8 P f) (N := result p 8 P f)
    h₃ (D.codeEq t) (D.window t) 5 [] (addressRegs t L f j) rfl
    ⟨congrArg some div,rfl,congrArg some rem,by live⟩
  exact ⟨_,r₀.before (r₁.before (r₂.before (r₃.before r₄))),h₄⟩


end SigabaNeo.Lattices.GPU.Project.U64

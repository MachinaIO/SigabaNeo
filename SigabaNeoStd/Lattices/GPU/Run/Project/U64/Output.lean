import SigabaNeoStd.Lattices.GPU.Run.Project.U64.Destination

namespace SigabaNeo.Lattices.GPU.Project.U64
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

open Raw
variable {p : Param} {P : Machine (Id p)} {t : Id p} {L : Layout}
  {f : Data} {s : Thread} {N M : Mem} {j : ℕ}


def storeRegs (t : Id p) (L : Layout) (f : Data) (j : ℕ) : SymRegs :=
  (1376,0)::(1374,address 8 L true t j)::selectedRegs t L f j

def dstInv (t : Id p) (L : Layout) (j : ℕ) (s : Thread) :=
  Abs s (if j < p.target then 948 else 1805) (dstRegs t L j)

theorem prepare (D : Wide p P L f) (hj : j < p.target) (h : Abs s 1782 (addressRegs t L f j)) :
    ∃ a, Last P t 8 f s a blank ∧ Abs a 1796 (storeRegs t L f j) := by
  exact straight h (D.codeEq t) (D.window t) 14 (fields 8 p L true j)
    (storeRegs t L f j) rfl
    ⟨again (field_read D t true hj 1 (by decide)),again (field_read D t true hj 0 (by decide)),
     again (field_read D t true hj 2 (by decide)),again (field_read D t true hj 3 (by decide)),
     again (width_read D t true hj),by live⟩

theorem emit (D : Wide p P L f) (ha : Active t) (hj : j < p.target) (h : dstInv t L j s) :
    ∃ a, Last P t 8 f s a (cellBytes 8 t j) ∧ dstInv t L (j+1) a := by
  rw [dstInv,ite_eq_left hj] at h
  obtain ⟨a,r₀,h₀⟩ := pick D hj h
  obtain ⟨b,r₁,h₁⟩ := destinationIndex D ha h₀
  obtain ⟨c,r₂,h₂⟩ := prepare D hj h₁
  obtain ⟨a',r₃,h₃⟩ := fall (R := lastReads 8 t) (M := work p 8 P f) (N := result p 8 P f)
    h₂ (D.codeEq t) (p := 1376) (dest := 1798) rfl rfl
  obtain ⟨b',r₄,h₄⟩ := branch (R := lastReads 8 t) (M := work p 8 P f) (N := result p 8 P f)
    h₃ (D.codeEq t) (g := none) (dest := 1800) rfl rfl
  have free := dst_free 8 t j
  have eq := written_one (cellBytes 8 t j)
  let out : SymRegs := (1378,if j+1 < p.target then 1 else 0)::dstRegs t L (j+1)
  have hl := test_next hj (by have := p.dst.2.trans p.src.2;omega)
  obtain ⟨c',r₅,h₅⟩ := block (R := lastReads 8 t) (M := work p 8 P f) (N := result p 8 P f)
    h₄ (D.codeEq t) (D.window t) 4 [u p.target] [cellBytes 8 t j] out rfl
    (by rw [eq];exact free)
    ⟨output D ha hj,again (table_length D t true),congrArg some hl,congrArg some (increment j),by live⟩
  rw [eq] at r₅
  obtain ⟨z,r₆,h₆⟩ := repeatIf (R := lastReads 8 t) (M := work p 8 P f) (N := result p 8 P f)
    (j+1 < p.target) h₅ (D.codeEq t) (dst := 948) rfl (by live)
  exact ⟨_,r₀.before (r₁.before (r₂.before (r₃.before (r₄.before (r₅.after r₆ free))))),h₆⟩

theorem project (D : Wide p P L f) (ha : Active t) (h : Abs s 487 (postRegs t L)) :
    ∃ a, Last P t 8 f s a (outgoing 8 t) ∧ Abs a 1808 [] := by
  obtain ⟨a,r₀,h₀⟩ := projection D h
  obtain ⟨b,r₁,h₁⟩ := destination D h₀
  have start : dstInv t L 0 b := by rw [dstInv,ite_eq_left p.dst.1];exact h₁
  obtain ⟨c,r₂,h₂⟩ := Lane.mapStores (n := p.target) (dstInv t L) (cellBytes 8 t)
    (fun _ hj _ => emit D ha hj) (fun j _ => dst_free 8 t j) start
  rw [dstInv,ite_eq_right (Nat.lt_irrefl _)] at h₂
  obtain ⟨z,r₃,h₃⟩ := straight (R := lastReads 8 t) (M := work p 8 P f) (N := result p 8 P f)
    h₂ (D.codeEq t) (D.window t) 3 [] [] rfl ⟨rfl,trivial⟩
  exact ⟨z,r₀.before (r₁.before (r₂.after r₃ (outgoing_free _ _))),h₃⟩

theorem lane (D : Wide p P L f) (t : Id p) : Finished P t 8 f := by
  obtain ⟨a,r,h⟩ := boot D t
  by_cases ha : Active t
  · obtain ⟨b,r₁,h₁⟩ := degree D ha h
    obtain ⟨c,r₂,h₂⟩ := columns D ha h₁
    obtain ⟨a',r₃,h₃⟩ := source D ha h₂
    obtain ⟨b',r₄,h₄⟩ := choosePath D h₃
    obtain ⟨c',r₅,h₅⟩ := copied D h₄
    obtain ⟨z,r₆,h₆⟩ := project D ha h₅
    exact finish ha (r.before (r₁.before (r₂.before (r₃.after r₄ (private_ro _ _ _)))))
      r₅ r₆ h₆ (D.codeEq t) rfl
  · have flag : (if p.count ≤ idx t then (1:UInt64) else 0) = 1 :=
      ite_eq_left (Nat.le_of_not_lt ha)
    obtain ⟨b,r',h'⟩ := taken (R := Block.ro 1) (M := P.init) (N := work p 8 P f)
      h (D.codeEq t) (p := 21) (dest := 1808) (v := 1) rfl (congrArg some flag) (by decide)
    exact idle ha (r.before r') h' (D.codeEq t) rfl

theorem runs (f : Data) :
    (p.bind 8).Executes (p.call 8 f) project64_kernel ByteArray.empty
      (Reply.single 0 (p.output 8 f)) :=
  terminates image (by decide +kernel) (fun j _ => (p.q j).toNat_lt) f lane

end SigabaNeo.Lattices.GPU.Project.U64

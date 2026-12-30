import SigabaNeoStd.Lattices.GPU.Run.Project.U32.Destination

namespace SigabaNeo.Lattices.GPU.Project.U32
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

open Raw
variable {p : Param} {P : Machine (Id p)} {t : Id p} {L : Layout}
  {f : Data} {s : Thread} {N M : Mem} {j : ℕ}


def storeRegs (t : Id p) (L : Layout) (f : Data) (j : ℕ) : SymRegs :=
  (818,1)::(816,address 4 L true t j)::(804,p.value 4 f (idx t) (p.keep j))::dstRegs t L j

def dstInv (t : Id p) (L : Layout) (j : ℕ) (s : Thread) :=
  Abs s (if j < p.target then 885 else 915) (dstRegs t L j)

theorem pick (D : Narrow p P L f) (hj : j < p.target) (h : Abs s 885 (dstRegs t L j)) :
    ∃ a, Last P t 4 f s a blank ∧ Abs a 905 (storeRegs t L f j) := by
  have keep := p.retained j hj
  have rd := (load D t true keep).transport (S := lastReads 4 t) (N := work p 4 P f)
    (fun _ => Or.inr) (fun _ _ => rfl)
  rw [← local_addr true (keep.trans_le p.src.2)] at rd
  exact straight h (D.codeEq t) (D.window t) 20
    (u (p.keep j) :: p.value 4 f (idx t) (p.keep j) :: fields 4 p L true j)
    (storeRegs t L f j) rfl
    ⟨again (read_keep D t hj),rd,again (field_read D t true hj 1 (by decide)),
     again (field_read D t true hj 0 (by decide)),again (field_read D t true hj 2 (by decide)),
     again (field_read D t true hj 3 (by decide)),again (width_read D t true hj),by live⟩

theorem emit (D : Narrow p P L f) (ha : Active t) (hj : j < p.target) (h : dstInv t L j s) :
    ∃ a, Last P t 4 f s a (cellBytes 4 t j) ∧ dstInv t L (j+1) a := by
  rw [dstInv,ite_eq_left hj] at h
  obtain ⟨a,r₀,h₀⟩ := pick D hj h
  obtain ⟨b,r₁,h₁⟩ := taken (R := lastReads 4 t) (M := work p 4 P f) (N := result p 4 P f)
    h₀ (D.codeEq t) (p := 818) (dest := 907) (v := 1) rfl rfl (by decide)
  have free := dst_free 4 t j
  have eq := written_one (cellBytes 4 t j)
  obtain ⟨c,r₂,h₂⟩ := block (R := lastReads 4 t) (M := work p 4 P f) (N := result p 4 P f)
    h₁ (D.codeEq t) (D.window t) 1 [] [cellBytes 4 t j] (dstRegs t L j) rfl
    (by rw [eq];exact free) ⟨output D ha hj,by live⟩
  rw [eq] at r₂
  obtain ⟨a',r₃,h₃⟩ := branch (R := lastReads 4 t) (M := work p 4 P f) (N := result p 4 P f)
    h₂ (D.codeEq t) (g := none) (dest := 911) rfl rfl
  let out : SymRegs := (821,if j+1 < p.target then 1 else 0)::dstRegs t L (j+1)
  have hl := test_next hj (by have := p.dst.2.trans p.src.2;omega)
  obtain ⟨b',r₄,h₄⟩ := straight (R := lastReads 4 t) (M := work p 4 P f) (N := result p 4 P f)
    h₃ (D.codeEq t) (D.window t) 3 [u p.target] out rfl
    ⟨again (table_length D t true),congrArg some hl,congrArg some (increment j),by live⟩
  obtain ⟨c',r₅,h₅⟩ := repeatIf (R := lastReads 4 t) (M := work p 4 P f) (N := result p 4 P f)
    (j+1 < p.target) h₄ (D.codeEq t) (dst := 885) rfl (by live)
  exact ⟨_,r₀.before (r₁.before (r₂.after (r₃.before (r₄.before r₅)) free)),h₅⟩

theorem project (D : Narrow p P L f) (ha : Active t) (h : Abs s 290 (postRegs t L)) :
    ∃ a, Last P t 4 f s a (outgoing 4 t) ∧ Abs a 918 [] := by
  obtain ⟨a,r₀,h₀⟩ := projection D h
  obtain ⟨b,r₁,h₁⟩ := destination D ha h₀
  have start : dstInv t L 0 b := by rw [dstInv,ite_eq_left p.dst.1];exact h₁
  obtain ⟨c,r₂,h₂⟩ := Lane.mapStores (n := p.target) (dstInv t L) (cellBytes 4 t)
    (fun _ hj _ => emit D ha hj) (fun j _ => dst_free 4 t j) start
  rw [dstInv,ite_eq_right (Nat.lt_irrefl _)] at h₂
  obtain ⟨z,r₃,h₃⟩ := straight (R := lastReads 4 t) (M := work p 4 P f) (N := result p 4 P f)
    h₂ (D.codeEq t) (D.window t) 3 [] [] rfl ⟨rfl,trivial⟩
  exact ⟨z,r₀.before (r₁.before (r₂.after r₃ (outgoing_free _ _))),h₃⟩

theorem lane (D : Narrow p P L f) (t : Id p) : Finished P t 4 f := by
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
    obtain ⟨b,r',h'⟩ := taken (R := Block.ro 1) (M := P.init) (N := work p 4 P f)
      h (D.codeEq t) (p := 22) (dest := 918) (v := 1) rfl (congrArg some flag) (by decide)
    exact idle ha (r.before r') h' (D.codeEq t) rfl

theorem runs (fits : p.Fits 4) (f : Data) :
    (p.bind 4).Executes (p.call 4 f) project32_kernel ByteArray.empty
      (Reply.single 0 (p.output 4 f)) :=
  terminates image (by decide +kernel) fits f lane

end SigabaNeo.Lattices.GPU.Project.U32

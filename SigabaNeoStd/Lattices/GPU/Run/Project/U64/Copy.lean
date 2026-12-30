import SigabaNeoStd.Lattices.GPU.Run.Project.U64.Source

namespace SigabaNeo.Lattices.GPU.Project.U64
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

open Raw
variable {p : Param} {P : Machine (Id p)} {t : Id p} {L : Layout}
  {f : Data} {s : Thread} {N M : Mem} {j : ℕ}



/-! With no gadget scaling, the second loop copies one private u64
per iteration. Metadata reads in this loop observe the original table. -/

def postRegs (t : Id p) (L : Layout) : SymRegs :=
  [(71,0),(73,1),(74,u (idx t/p.degree)),(75,u p.matrix.cols),
   (30,u (coeff t)),(10,u (L.inAddrs 1)),(12,2359808)]

def copyRegs (t : Id p) (L : Layout) (j : ℕ) : SymRegs :=
  (78,u j)::(76,u p.source)::(3,2359296)::postRegs t L

theorem choosePath (D : Wide p P L f) (h : Abs s 82 (srcRegs t L p.source)) :
    ∃ a, First P t 8 f s a blank ∧ Abs a 92 (copyRegs t L 0) := by
  have nz := eq_zero p.src.1 (by have := p.src.2;omega)
  have sel : (if (if (0:UInt64) = 0 then (1:UInt64) else 0) = 0 then (0:UInt64) else 1) = 1 := rfl
  exact straight h (D.codeEq t) (D.window t) 10 [0,u p.source] (copyRegs t L 0) rfl
    ⟨no_digits D t,table_length D t false,congrArg some nz,rfl,rfl,rfl,rfl,
     congrArg some sel,congrArg some (UInt64.one_mul (u (idx t/p.degree))),
     congrArg some (UInt64.one_mul (u p.matrix.cols)),by live⟩

theorem copy_free (t : Id p) (hj : j < p.source) (l : Loc)
    (h : privateWord 8 t true j l) : ¬copyReads 8 t l := by
  rintro (a|a)
  · obtain ⟨_,_,rfl⟩ := h
    exact a
  · exact planes_disjoint t _ a ⟨j,hj,h⟩

def copyInv (t : Id p) (L : Layout) (j : ℕ) (s : Thread) :=
  Abs s (if j < p.source then 92 else 478) (copyRegs t L j)

theorem copyStep (D : Wide p P L f) (hj : j < p.source) (h : copyInv t L j s) :
    ∃ a, CopyWithArgs P t 8 f s a (privateWord 8 t true j) ∧ copyInv t L (j+1) a := by
  rw [copyInv,ite_eq_left hj] at h
  have noScale := (no_digits D t).transport (S := copyReads 8 t) (N := work p 8 P f)
    (fun _ => Or.inl) (fun _ a => (on_ro p 8 f _ _ a).symm)
  have rd := (load D t false hj).transport (S := copyReads 8 t) (N := work p 8 P f)
    (fun _ => Or.inr) (fun _ _ => rfl)
  have st := store D t true hj
  rw [← local_addr false (hj.trans_le p.src.2)] at rd
  rw [← local_addr true (hj.trans_le p.src.2)] at st
  let saved : SymRegs := (81,1)::(82,shl64 (u j) 3)::(84,p.value 8 f (idx t) j)::copyRegs t L j
  obtain ⟨a,r₀,h₀⟩ := straight (R := copyReads 8 t) (M := work p 8 P f) (N := work p 8 P f)
    h (D.codeEq t) (D.window t) 6 [0,p.value 8 f (idx t) j] saved rfl ⟨noScale,rd,by live⟩
  obtain ⟨b,r₁,h₁⟩ := taken (R := copyReads 8 t) (M := work p 8 P f) (N := work p 8 P f)
    h₀ (D.codeEq t) (p := 81) (dest := 473) (v := 1) rfl rfl (by decide)
  have free := copy_free t hj
  have eq := written_one (privateWord 8 t true j)
  have hl := test_next hj (by have := p.src.2;omega)
  let out : SymRegs := (375,if j+1 < p.source then 1 else 0)::copyRegs t L (j+1)
  obtain ⟨c,r₂,h₂⟩ := block (R := copyReads 8 t) (M := work p 8 P f) (N := work p 8 P f)
    h₁ (D.codeEq t) (D.window t) 4 [] [privateWord 8 t true j] out rfl
    (by rw [eq];exact free) ⟨st,congrArg some hl,congrArg some (increment j),by live⟩
  rw [eq] at r₂
  obtain ⟨z,r₃,h₃⟩ := repeatIf (R := copyReads 8 t) (M := work p 8 P f) (N := work p 8 P f)
    (j+1 < p.source) h₂ (D.codeEq t) (dst := 92) rfl (by live)
  exact ⟨_,r₀.before (r₁.before (r₂.after r₃ free)),h₃⟩

theorem copied (D : Wide p P L f) (h : Abs s 92 (copyRegs t L 0)) :
    ∃ a, CopyWithArgs P t 8 f s a (plane 8 t true) ∧ Abs a 478 (postRegs t L) := by
  have start : copyInv t L 0 s := by rw [copyInv,ite_eq_left p.src.1];exact h
  obtain ⟨a,run,finish⟩ := Lane.mapStores (n := p.source) (copyInv t L) (privateWord 8 t true)
    (fun _ hj _ => copyStep D hj) (fun _ hj => copy_free t hj) start
  rw [copyInv,ite_eq_right (Nat.lt_irrefl _)] at finish
  exact ⟨a,run,finish.sub (Live.sub (by live))⟩


end SigabaNeo.Lattices.GPU.Project.U64

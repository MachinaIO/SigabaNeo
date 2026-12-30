import SigabaNeoStd.Lattices.GPU.Run.Project.U32.Vectors

namespace SigabaNeo.Lattices.GPU.Project.U32
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

open Raw
variable {p : Param} {P : Machine (Id p)} {t : Id p} {L : Layout}
  {f : Data} {s : Thread} {N M : Mem} {j : ℕ}



def pieces (t : Id p) (j n : ℕ) : List WriteSet :=
  (List.range n).map fun i => privateWord 4 t true (j+i)

theorem pieces_eq (t : Id p) (j n : ℕ) :
    written (pieces t j n) = group 4 t j n := by
  funext l
  have e (is : List ℕ) : written (is.map fun i => privateWord 4 t true (j+i)) l ↔
      ∃ i ∈ is, privateWord 4 t true (j+i) l := by
    induction is with
    | nil => simp [written,blank]
    | cons i is ih => simp [written,ih,List.mem_cons,or_and_right,exists_or]
  exact propext (by simp only [pieces,e,group,List.mem_range])

theorem tail_addr (b : Bool) {i : ℕ} (hi : j+i < 64) :
    (off (u (if b then 2359552 else 2359296) + shl64 (u j) 2) (4*i)).toNat =
      locAddr 4 b (j+i) := by
  rw [off_eq,UInt64.toNat_add,local_addr b (by omega),toNat_ofNat_lt (by omega)]
  cases b <;> simp [locAddr,offset] <;> omega

theorem pair (D : Narrow p P L f) (t : Id p) {i : ℕ} (h : j+i < p.source) :
    Load (P.env t) (plane 4 t false) (work p 4 P f) (.sp .local) 4
      (off (u 2359296 + shl64 (u j) 2) (4*i)).toNat (p.value 4 f (idx t) (j+i)).toNat ∧
    Store (P.env t) (work p 4 P f) (.sp .local) 4
      (off (u 2359552 + shl64 (u j) 2) (4*i)).toNat (p.value 4 f (idx t) (j+i)).toNat
      (privateWord 4 t true (j+i)) := by
  have rd := load D t false h
  have wr := store D t true h
  rw [← tail_addr false (h.trans_le p.src.2)] at rd
  rw [← tail_addr true (h.trans_le p.src.2)] at wr
  exact ⟨rd,wr⟩

theorem scalar (D : Narrow p P L f) (h : Abs s 275 (tailRegs t L j))
    (bound : j+p.source%4 = p.source) :
    ∃ a, Copy P t 4 f s a (group 4 t j (p.source%4)) ∧ Abs a 290 (postRegs t L) := by
  unfold tailRegs layoutRegs at h
  have small : p.source%4 < 4 := by omega
  generalize hn : p.source%4 = n at h bound small ⊢
  have eq := pieces_eq t j n
  have free := group_free t j n (by omega)
  have ok : ∀ l, written (pieces t j n) l → ¬plane 4 t false l := by rw [eq];exact free
  interval_cases n
  · obtain ⟨a,r,h₀⟩ := block (R := plane 4 t false) (M := work p 4 P f) (N := work p 4 P f)
      h (D.codeEq t) (D.window t) 1 (values 4 t f j 0) (pieces t j 0) (((248:ℕ),1)::postRegs t L)
      rfl ok (by live)
    rw [eq] at r
    obtain ⟨b,r',h₁⟩ := taken (R := plane 4 t false) (M := work p 4 P f) (N := work p 4 P f)
      h₀ (D.codeEq t) (p := 248) (dest := 290) (v := 1) rfl rfl (by decide)
    exact ⟨_,r.after r' free,h₁.sub (Live.sub (by live))⟩
  · obtain ⟨a,r,h₀⟩ := block (R := plane 4 t false) (M := work p 4 P f) (N := work p 4 P f)
      h (D.codeEq t) (D.window t) 8 (values 4 t f j 1) (pieces t j 1) (((253:ℕ),1)::postRegs t L)
      rfl ok ⟨rfl,
       (pair D t (show j+0 < p.source by omega)).1,
       (pair D t (show j+0 < p.source by omega)).2,
       by live⟩
    rw [eq] at r
    obtain ⟨b,r',h₁⟩ := taken (R := plane 4 t false) (M := work p 4 P f) (N := work p 4 P f)
      h₀ (D.codeEq t) (p := 253) (dest := 290) (v := 1) rfl rfl (by decide)
    exact ⟨_,r.after r' free,h₁.sub (Live.sub (by live))⟩
  · obtain ⟨a,r,h₀⟩ := block (R := plane 4 t false) (M := work p 4 P f) (N := work p 4 P f)
      h (D.codeEq t) (D.window t) 12 (values 4 t f j 2) (pieces t j 2) (((255:ℕ),1)::postRegs t L)
      rfl ok ⟨rfl,
       (pair D t (show j+0 < p.source by omega)).1,
       (pair D t (show j+0 < p.source by omega)).2,
       rfl,
       (pair D t (show j+1 < p.source by omega)).1,
       (pair D t (show j+1 < p.source by omega)).2,
       by live⟩
    rw [eq] at r
    obtain ⟨b,r',h₁⟩ := taken (R := plane 4 t false) (M := work p 4 P f) (N := work p 4 P f)
      h₀ (D.codeEq t) (p := 255) (dest := 290) (v := 1) rfl rfl (by decide)
    exact ⟨_,r.after r' free,h₁.sub (Live.sub (by live))⟩
  · obtain ⟨a,r,h₀⟩ := block (R := plane 4 t false) (M := work p 4 P f) (N := work p 4 P f)
      h (D.codeEq t) (D.window t) 15 (values 4 t f j 3) (pieces t j 3) (postRegs t L)
      rfl ok ⟨rfl,
       (pair D t (show j+0 < p.source by omega)).1,
       (pair D t (show j+0 < p.source by omega)).2,
       rfl,
       (pair D t (show j+1 < p.source by omega)).1,
       (pair D t (show j+1 < p.source by omega)).2,
       rfl,
       (pair D t (show j+2 < p.source by omega)).1,
       (pair D t (show j+2 < p.source by omega)).2,
       by live⟩
    rw [eq] at r
    exact ⟨_,r,h₀⟩

theorem copied (D : Narrow p P L f) (h : Abs s 261 (chooseRegs t L)) :
    ∃ a, CopyWithArgs P t 4 f s a (plane 4 t true) ∧ Abs a 290 (postRegs t L) := by
  obtain ⟨a,r,ha⟩ := prefixCopy D h
  obtain ⟨b,r',hb⟩ := scalar D ha (Nat.div_add_mod _ _)
  have run := r.append r' (group_free t _ _ (by omega))
  have eq : (fun l => group 4 t 0 (4*(p.source/4)) l ∨
      group 4 t (4*(p.source/4)) (p.source%4) l) = plane 4 t true := by
    funext l
    apply propext
    constructor
    · rintro (⟨i,hi,e⟩|⟨i,hi,e⟩) <;> exact ⟨_,by omega,e⟩
    · rintro ⟨i,hi,e⟩
      by_cases a : i < 4*(p.source/4)
      · exact .inl ⟨i,a,by rw [Nat.zero_add];exact e⟩
      · exact .inr ⟨i-4*(p.source/4),by omega,by rw [Nat.add_sub_of_le (by omega)];exact e⟩
  rw [eq] at run
  exact ⟨_,Spec.inputs run (fun _ => Or.inr),hb⟩

end SigabaNeo.Lattices.GPU.Project.U32

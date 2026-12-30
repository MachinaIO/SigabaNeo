import SigabaNeoStd.Lattices.GPU.Run.Project.U32.Source

namespace SigabaNeo.Lattices.GPU.Project.U32
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

open Raw
variable {p : Param} {P : Machine (Id p)} {t : Id p} {L : Layout}
  {f : Data} {s : Thread} {N M : Mem} {j : ℕ}


/-! With gadget_digits = 0 the CUDA unrolled copy at PC 261 is
selected. It moves four u32s per aligned vector access, followed by
a tail of at most three scalar accesses. -/

def postRegs (t : Id p) (L : Layout) : SymRegs :=
  [(75,0),(77,1),(78,u (idx t/p.degree)),(79,u p.matrix.cols),
   (31,u (coeff t)),(5,524288),(11,u (L.inAddrs 1)),(13,2359552)]

def layoutRegs (t : Id p) (L : Layout) : SymRegs :=
  (86,u (p.source%4))::(12,2359296)::postRegs t L

def chooseRegs (t : Id p) (L : Layout) : SymRegs :=
  (84,1)::(85,u (p.source-1))::(80,u p.source)::layoutRegs t L

def checkRegs (t : Id p) (L : Layout) : SymRegs :=
  (237,if p.source < 4 then 1 else 0)::(238,0)::chooseRegs t L

def tailRegs (t : Id p) (L : Layout) (j : ℕ) : SymRegs :=
  (238,u j)::layoutRegs t L

def vecRegs (t : Id p) (L : Layout) (k : ℕ) : SymRegs :=
  (239,u (4*(p.source/4-k)))::tailRegs t L (4*k)

theorem decrement1 {x : ℕ} (hx : 0 < x) : u x + 18446744073709551615 = u (x-1) := by
  rw [show (18446744073709551615:UInt64) = -u 1 from rfl,← UInt64.sub_eq_add_neg,
    ← UInt64.ofNat_sub hx]

theorem choosePath (D : Narrow p P L f) (h : Abs s 85 (srcRegs t L p.source)) :
    ∃ a, First P t 4 f s a blank ∧ Abs a 261 (chooseRegs t L) := by
  have nz := eq_zero p.src.1 (by have := p.src.2;omega)
  have sel : (if (if (0:UInt64) = 0 then (1:UInt64) else 0) = 0 then (0:UInt64) else 1) = 1 := rfl
  have mask : u p.source &&& 3 = u (p.source%4) := and_low (e := 2) _ (by decide)
  obtain ⟨a,r,h₀⟩ := straight (R := Block.ro 1) (M := P.init) (N := work p 4 P f)
    h (D.codeEq t) (D.window t) 15 [0,u p.source,0] (chooseRegs t L) rfl
    ⟨no_digits D t,table_length D t false,congrArg some nz,no_digits D t,
     rfl,congrArg some (decrement1 p.src.1),rfl,congrArg some mask,rfl,rfl,
     congrArg some sel,congrArg some (UInt64.one_mul (u (idx t/p.degree))),
     congrArg some (UInt64.one_mul (u p.matrix.cols)),by live⟩
  obtain ⟨b,r',h₁⟩ := taken (R := Block.ro 1) (M := P.init) (N := work p 4 P f)
    h₀ (D.codeEq t) (dest := 261) (p := 84) (v := 1) rfl rfl (by decide)
  exact ⟨b,r.before r',h₁⟩

theorem group_free (t : Id p) (j n : ℕ) (h : j+n ≤ p.source) (l : Loc)
    (hl : group 4 t j n l) : ¬plane 4 t false l := by
  obtain ⟨i,hi,v⟩ := hl
  exact fun a => planes_disjoint t _ a ⟨j+i,by omega,v⟩

theorem vector_step {k : ℕ} (D : Narrow p P L f) (hk : k < p.source/4)
    (h : Abs s 266 (vecRegs t L k)) :
    ∃ a, Copy P t 4 f s a (group 4 t (4*k) 4) ∧
      Abs a (if k+1 < p.source/4 then 266 else 275) (vecRegs t L (k+1)) := by
  have small := p.src.2
  have le : 4*k+4 ≤ p.source := by omega
  have rd := load_group D t le rfl (by omega)
  have wr := store_group D t le rfl (by omega)
  rw [← local_addr false (by omega)] at rd
  rw [← local_addr true (by omega)] at wr
  have eq := written_one (group 4 t (4*k) 4)
  have free := group_free t (4*k) 4 le
  have next : u (4*k)+4 = u (4*(k+1)) := by
    rw [Nat.mul_succ];exact (UInt64.ofNat_add _ _).symm
  have dec : u (4*(p.source/4-k))+18446744073709551612 =
      u (4*(p.source/4-(k+1))) := by
    rw [show (18446744073709551612:UInt64) = -u 4 from rfl,← UInt64.sub_eq_add_neg,
      ← UInt64.ofNat_sub (by omega),show 4*(p.source/4-k)-4 = 4*(p.source/4-(k+1)) by omega]
  have test : (if u (4*(p.source/4-k))+18446744073709551612 = 0 then (0:UInt64) else 1) =
      (if k+1 < p.source/4 then 1 else 0) := by
    have e : (u (4*(p.source/4-(k+1))) = 0) ↔ 4*(p.source/4-(k+1)) = 0 := by
      rw [← UInt64.toNat_inj,toNat_ofNat_lt (by omega),UInt64.toNat_zero]
    simp only [dec,e]
    split_ifs <;> first | rfl | omega
  let out : SymRegs := (247,if k+1 < p.source/4 then 1 else 0)::vecRegs t L (k+1)
  obtain ⟨a,r₀,h₀⟩ := block (R := plane 4 t false) (M := work p 4 P f) (N := work p 4 P f)
    h (D.codeEq t) (D.window t) 8 (values 4 t f (4*k) 4) [group 4 t (4*k) 4] out rfl
    (by rw [eq];exact free) ⟨rfl,rd,wr,congrArg some test,congrArg some dec,
      congrArg some next,by live⟩
  rw [eq] at r₀
  obtain ⟨b,r₁,h₁⟩ := repeatIf (R := plane 4 t false) (M := work p 4 P f) (N := work p 4 P f)
    (k+1 < p.source/4) h₀ (D.codeEq t) (dst := 266) rfl (by live)
  exact ⟨_,r₀.after r₁ free,h₁⟩

theorem vectors (D : Narrow p P L f) (h : Abs s 266 (vecRegs t L 0)) (hn : 4 ≤ p.source) :
    ∃ a, Copy P t 4 f s a (group 4 t 0 (4*(p.source/4))) ∧
      Abs a 275 (tailRegs t L (4*(p.source/4))) := by
  let I := fun k s => Abs s (if k < p.source/4 then 266 else 275) (vecRegs t L k)
  have start : I 0 s := by simp only [I,show 0 < p.source/4 by omega,↓reduceIte];exact h
  have eq : (fun l => ∃ k < p.source/4,group 4 t (4*k) 4 l) =
      group 4 t 0 (4*(p.source/4)) := by
    funext l
    apply propext
    simp only [group,Nat.zero_add]
    constructor
    · rintro ⟨k,hk,i,hi,h⟩
      exact ⟨4*k+i,by omega,h⟩
    · rintro ⟨i,hi,h⟩
      exact ⟨i/4,by omega,i%4,by omega,by rw [Nat.div_add_mod];exact h⟩
  have part : ∀ k < p.source/4, ∀ a, I k a → ∃ b,
      Copy P t 4 f a b (group 4 t (4*k) 4) ∧ I (k+1) b := by
    intro k hk a h
    rw [show I k a = Abs a 266 (vecRegs t L k) by simp [I,hk]] at h
    exact vector_step D hk h
  obtain ⟨a,r,ha⟩ := Lane.mapStores I (fun k => group 4 t (4*k) 4)
    part (fun k hk => group_free _ _ _ (by omega)) start
  rw [eq] at r
  simp only [I,lt_self_iff_false,↓reduceIte] at ha
  exact ⟨a,r,ha.sub (Live.sub (by live))⟩

theorem prefixCopy (D : Narrow p P L f) (h : Abs s 261 (chooseRegs t L)) :
    ∃ a, Copy P t 4 f s a (group 4 t 0 (4*(p.source/4))) ∧
      Abs a 275 (tailRegs t L (4*(p.source/4))) := by
  have small := p.src.2
  have pos := p.src.1
  have test : (if (u (p.source-1)).toNat < (3:UInt64).toNat then (1:UInt64) else 0) =
      (if p.source < 4 then 1 else 0) := by
    rw [toNat_ofNat_lt (by omega),show (3:UInt64).toNat = 3 from rfl]
    split_ifs <;> first | rfl | omega
  obtain ⟨a,r,h₀⟩ := straight (R := plane 4 t false) (M := work p 4 P f) (N := work p 4 P f)
    h (D.codeEq t) (D.window t) 2 [] (checkRegs t L) rfl ⟨congrArg some test,by live⟩
  by_cases hs : p.source < 4
  · obtain ⟨b,r',h₁⟩ := taken (R := plane 4 t false) (M := work p 4 P f) (N := work p 4 P f)
      h₀ (D.codeEq t) (p := 237) (dest := 275) (v := 1) rfl
      (by simp [checkRegs,look,hs]) (by decide)
    have e : 4*(p.source/4) = 0 := by omega
    rw [e,show group 4 t 0 0 = blank by funext l;simp [group,blank]]
    exact ⟨_,r.before r',h₁.sub (Live.sub (by live))⟩
  · have sub : u p.source - u (p.source%4) = u (4*(p.source/4-0)) := by
      rw [← UInt64.ofNat_sub (by omega),show p.source-p.source%4 = 4*(p.source/4-0) by omega]
    obtain ⟨b,r',h₁⟩ := straight (R := plane 4 t false) (M := work p 4 P f) (N := work p 4 P f)
      h₀ (D.codeEq t) (D.window t) 3 [] (vecRegs t L 0) rfl
      ⟨congrArg some (show (if p.source < 4 then (1:UInt64) else 0) = 0 from ite_eq_right hs),congrArg some sub,by live⟩
    obtain ⟨c,r'',h₂⟩ := vectors D h₁ (by omega)
    exact ⟨_,r.before (r'.before r''),h₂⟩

end SigabaNeo.Lattices.GPU.Project.U32

import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CutoffRegions

/-!
# Composing the branching portions of the fixed-point routine
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Cutoff
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 3800000

open PtxSym.Block.Straight
open Mac (Site)

set_option exponentiation.threshold 1024

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet}
  {M N : Mem} {c : Site} {C : List PInstr} {s : Thread}

def cells (n : ℕ) (r : ℕ → Reg) (v : ℕ → ℕ) : Straight.File ℕ :=
  (List.range n).map fun i => (r i,v i)

theorem known_append {b : ℕ} {ρ σ : Straight.File ℕ} :
    Known s b (ρ ++ σ) ↔ Known s b ρ ∧ Known s b σ := by
  induction ρ with
  | nil => simp [Known]
  | cons a ρ ih =>
    rcases a with ⟨r,v⟩
    simp only [List.cons_append,Known,ih,and_assoc]

theorem known_cells {b n : ℕ} {r : ℕ → Reg} {v : ℕ → ℕ} :
    Known s b (cells n r v) ↔ ∀ i < n, s.regs (b+r i) = some (v i) := by
  induction n with
  | zero => simp [cells,Known]
  | succ n ih =>
    rw [show cells (n+1) r v = cells n r v ++ [(r n,v n)] by simp [cells,List.range_succ],
      known_append,ih]
    simp only [Known,and_true]
    exact ⟨fun ⟨h,k⟩ i hi => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim
      (h i) (by rintro rfl;exact k),
      fun h => ⟨fun i hi => h _ (by omega),h n (by omega)⟩⟩

/-- Abstract data on entry to an instruction. The first 36 registers
are the bytes of the argument and bucket. Only the latter four have
to remain live during both products and the 224 squarings. -/
def Ready (c : Site) (s : Thread) (i : ℕ) (ρ : Straight.File ℕ) :=
  s.fault = false ∧ s.pc = c.entryPc+i ∧ Known s c.base ρ

def Keep (c : Site) (s z : Thread) :=
  ∀ a < c.base+36, z.regs a = s.regs a

theorem Keep.trans {u z : Thread} (h : Keep c s u) (g : Keep c u z) : Keep c s z :=
  fun _ ha => (g _ ha).trans (h _ ha)

def Segment (i k : ℕ) (ρ σ : Straight.File ℕ) :=
  Checked (body i k) k 36 ρ σ

variable {i k test dest v : ℕ} {ρ σ : Straight.File ℕ}

theorem Slice.run (site : Slice c C i k) (hc : (P.env t).code = C)
    (ok : Segment i k ρ σ) (h : Ready c s i ρ) :
    ∃ z, Lane P t R M N s z blank ∧ Ready c z (i+k) σ ∧ Keep c s z := by
  obtain ⟨z,path,hz,pc,out,keep⟩ := Straight.run (R := R) (M := M) (N := N)
    hc h.1 h.2.1 site ok h.2.2
  exact ⟨z,path,⟨hz,pc.trans (Nat.add_assoc _ _ _),out⟩,keep⟩

theorem Gate.run (site : Gate c C i k test dest) (hc : (P.env t).code = C)
    (ok : Segment i k ρ ((test,v)::σ)) (h : Ready c s i ρ) :
    ∃ z, Lane P t R M N s z blank ∧
      Ready c z (if v = 0 then i+k+1 else dest) σ ∧ Keep c s z := by
  obtain ⟨a,path,ha,pc,out,keep⟩ := Straight.run (R := R) (M := M) (N := N)
    hc h.1 h.2.1 site.alu ok h.2.2
  rw [Known] at out
  obtain ⟨z,last,hz,hpc,regs⟩ := Straight.jump (R := R) (M := M) (N := N)
    hc ha pc site.jump out.1
  refine ⟨z,path.before last,⟨hz,?_,?_⟩,?_⟩
  · rw [hpc];by_cases he : v = 0 <;> simp [he,Nat.add_assoc]
  · have eq : ∀ q : Straight.File ℕ, Known z c.base q ↔ Known a c.base q := by
      intro q
      induction q with
      | nil => rfl
      | cons x q ih =>
        rcases x with ⟨r,w⟩
        simp only [Known,regs,ih]
    exact (eq _).mpr out.2
  · exact fun j hj => by rw [regs];exact keep _ hj

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Cutoff

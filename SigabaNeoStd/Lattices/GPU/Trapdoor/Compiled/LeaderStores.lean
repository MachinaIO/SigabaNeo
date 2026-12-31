import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.PairStores

/-!
# Branching to the two stores at the end of a reduction
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {n : ℕ} {P : Machine (CTA n)} {C : List PInstr} {p : Ports}
    {c : Fin n} {rs : SymRegs} {v : ℕ → ℤ} {R W : WriteSet} {M N : Mem}

theorem whenLeader (dev : Device P C) (flag dest : ℕ)
    (test : ∀ i z, Pure C p.result.pc 1 (regs p p.result i z rs)
      ((flag,ne i)::regs p p.result i z rs))
    (branch : C[p.result.pc+1]? = some (some (flag,true),.bra dest))
    (exit : C[dest]? = some (none,.exit))
    (post : ∀ t, blockOf c t → t.2.val = 0 → ∀ a,
      Abs a (p.result.pc+1+1) ((flag,0)::regs p p.result 0 (Reduction.block v) rs) →
        ∃ b, Lane P t R M N a b W ∧ Abs b dest []) :
    Return P p c rs v R W M N := by
  intro t ht s z hs hz
  have hc := dev.code t
  obtain ⟨a,r,ha⟩ := (test t.2.val z).run (M := M) (N := N) (R := blank) hc (dev.window t) hs
  rw [ne_eq t.2.isLt] at ha
  by_cases he : t.2.val = 0
  · rw [ite_eq_left he,he,hz he] at ha
    obtain ⟨b,f,hb⟩ := Block.fall (M := M) (N := N) (R := blank) ha hc branch
      (by rw [look,Nat.beq_refl,Bool.cond_true])
    obtain ⟨y,g,hy⟩ := post t ht he b hb
    simp only [leader,ite_eq_left he]
    have pre : Lane P t R M N s b blank := Block.Spec.inputs (r.before f) (fun _ a => a.elim)
    exact stop (pre.before g) hy hc exit
  · rw [ite_eq_right he] at ha
    obtain ⟨b,g,hb⟩ := Block.taken (M := M) (N := N) (R := blank) ha hc branch (v := 1)
      (by rw [look,Nat.beq_refl,Bool.cond_true]) (by decide)
    simp only [leader,ite_eq_right he]
    exact stop (r.before g) hb hc exit

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum

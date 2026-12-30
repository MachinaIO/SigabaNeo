import SigabaNeoStd.Lattices.GPU.Run.Concat.Copy

namespace SigabaNeo.Lattices.GPU.Concat
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

open Raw

variable {p : Param} {P : Machine (Id p)} {t : Id p} {L : Layout}
  {f : Data} {s : Thread} {N : Mem} {j : ℕ}

/-! Entry, two early returns, both word widths and the final readback
for every interleaving of the 3-D grid. -/

def Finished (P : Machine (Id p)) (t : Id p) (f : Data) :=
  ∃ a, LaneOf P t f (P.env t).start a (writes t) ∧
    a.pc = (P.env t).code.length ∧ a.fault = false

theorem finish (D : Device p P L f) {ρ : SymRegs}
    (run : LaneOf P t f (P.env t).start s (writes t)) (hs : Abs s 71 ρ) :
    Finished P t f := by
  have e : (P.env t).code[s.pc]? = some (none,.exit) := by rw [D.codeEq t,hs.2.1];rfl
  exact ⟨_,run.after (Lane.exit hs.1 e) (free t),rfl,hs.1⟩

theorem idle (D : Device p P L f) {ρ : SymRegs} {pc pred : ℕ}
    (run : LaneOf P t f (P.env t).start s blank) (hs : Abs s pc ρ)
    (instr : code[pc]? = some (some (pred,true),.bra 71)) (test : look ρ pred = some 1)
    (off : ¬ Active t) : Finished P t f := by
  obtain ⟨a,r,h⟩ := taken (R := Block.ro 1) (M := P.init)
    (N := results P.init 0 (fun _ : Fin 1 => p.output f)) hs (D.codeEq t) instr test (by decide)
  have eq : writes t = blank := by funext l;simp [writes,blank,off]
  exact finish D (by rw [eq];exact run.before r) h

theorem lane (D : Device p P L f) (t : Id p) : Finished P t f := by
  obtain ⟨b,r,hb⟩ := boot D t
  by_cases hk : k t < p.degree
  · obtain ⟨a,r₁,ha⟩ := window D hb hk
    by_cases hy : y t < (shape t).polys
    · have active : Active t := ⟨hk,hy⟩
      obtain ⟨c,r₂,hc⟩ := columns D ha hy
      obtain ⟨d,r₃,hd⟩ := divide D hc
      obtain ⟨e,r₄,he⟩ := source D hd
      obtain ⟨u,r₅,hu⟩ := read D active he
      obtain ⟨v,r₆,hv⟩ := destination D hu
      obtain ⟨w,r₇,hw⟩ := write D active hv
      exact finish D (r.before (r₁.before (r₂.before (r₃.before (r₄.before
        (r₅.before (r₆.before r₇))))))) hw
    · apply idle D (r.before r₁) ha (pred := 24) rfl _ (fun h => hy h.2)
      change some (if (shape t).polys ≤ y t then (1:UInt64) else 0) = some 1
      rw [ite_eq_left (Nat.le_of_not_lt hy)]
  · apply idle D r hb (pred := 17) rfl _ (fun h => hk h.1)
    change some (if p.degree ≤ k t then (1:UInt64) else 0) = some 1
    rw [ite_eq_left (Nat.le_of_not_lt hk)]

theorem execute (D : Device p P L f)
    (clear : p.bind.clear = true → ∀ j, P.init (.heap 6 j) = .num 0) :
    Executes P p.sizes 0 (fun _ => p.output f) := by
  have go := lane D
  unfold Finished at go
  choose stop run halt using go
  let W (l : Loc) := ∃ t : Id p, writes t l
  let last : State (Id p) := ⟨stop,results P.init 0 (fun _ : Fin 1 => p.output f)⟩
  have per : Spec P (fun _ => True) 0 (Block.ro 1) W (initial P) last :=
    lanes id writes (by simp) Function.injective_id (fun _ => Iff.rfl) free
      (fun _ _ => unique) run (fun t _ => .inl (halt t).1)
  refine per.readback D.codeEq (by decide) ?_ halt D.zero
    (fun _ => Raw.length p.hw p.total _) (fun _ _ => rfl) ?_
  · rintro _ ⟨_,_,_,_,rfl⟩;rfl
  · intro i j hj hw
    fin_cases i
    obtain ⟨hd,hj'⟩ := uncovered hj f hw
    rw [hj']
    exact clear hd j

theorem terminates (p : Param) (f : Data) :
    p.bind.Executes (p.call f) copyBatch_kernel ByteArray.empty (Reply.single 0 (p.output f)) := by
  refine ⟨p.dim.gx,p.dim.gy,p.dim.gz,p.dim.bx,Nat.zero_lt_one,Nat.zero_lt_one,?_⟩
  intro L ok scratch outs
  exact ⟨admission ok, execute (device ok)
    (fun h j => Native.cleared (d := copyBatch_kernel) ok h j)⟩

end SigabaNeo.Lattices.GPU.Concat

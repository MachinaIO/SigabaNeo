import SigabaNeoStd.Lattices.GPU.Runtime.AutomorphismClear
import SigabaNeoStd.Lattices.GPU.Runtime.AutomorphismBody
import SigabaNeoStd.Lattices.GPU.Runtime.AutomorphismStart

namespace SigabaNeo.Lattices.GPU.Runtime.Automorphism
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 6400000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 2 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}

/-! The first lane is the sole owner of the error code. All lanes write
their slice of the output on either path. -/

abbrev outputs (v : Input) : Jobs v.call := Jobs.linear rfl

def rejected (v : Input) : Jobs v.call where
  owns i l := (outputs v).owns i l ∨ i = 0 ∧ stat l
  writable i hi l h := h.elim ((outputs v).writable i hi l) (fun p => .inr (.inr p.2))
  separate i hi j hj l x y := by
    rcases x with x|⟨rfl,x⟩ <;> rcases y with y|⟨rfl,y⟩
    · exact (outputs v).separate i hi j hj l x y
    · obtain ⟨_,_,rfl⟩ := y;obtain ⟨_,_,e⟩ := x;cases e
    · obtain ⟨_,_,rfl⟩ := x;obtain ⟨_,_,e⟩ := y;cases e
    · rfl
  cover j b := by
    obtain ⟨i,hi,own⟩ := (outputs v).cover j b
    exact ⟨i,hi,.inl own⟩

theorem clear (h : Valid v) (d : Device v.call P L code) (bad : v.gcd ≠ 1)
    (t : v.call.Id) :
    ∃ m, Through P t ((rejected v).read t) ((rejected v).write t) P.init (v.call.start t) m
        (finish v L t) ∧ (outputs v).Done v.value 2 t v.call.work m := by
  let g := rejected v
  suffices ∀ fuel i M, v.call.work ≤ i+fuel → i%v.call.step = v.call.index t →
      Through P t (g.read t) (g.write t) P.init (v.call.start t) M (clearing v L t i) →
      Accesses P.init M (g.read t) → (outputs v).Done v.value 2 t i M →
      ∃ m, Through P t (g.read t) (g.write t) P.init (v.call.start t) m (finish v L t) ∧
        (outputs v).Done v.value 2 t v.call.work m from
    this v.call.work _ _ (Nat.le_add_left ..) (Nat.mod_eq_of_lt (v.call.index_lt t))
      (beginClear h d bad (g.initialAccess _ _)) (g.initialAccess _ _) ((outputs v).initial _ _ _ _)
  intro fuel
  induction fuel
  all_goals
    intro i M lim ix run r done
    by_cases stop : v.call.work ≤ i
    · change v.s.count ≤ i at stop
      rw [clearing,ite_eq_right (Nat.not_lt_of_le stop)] at run
      exact ⟨M,run,fun _ hj b => done _ hj (b.trans_le stop)⟩
  · omega
  · rename_i fuel ih
    have active : Jobs.Active (p:=v.call) t i := ⟨by omega,ix⟩
    have path := eraseWord h d active.1 r (W:=g.write t) (t:=t) (fun l w => ⟨i,active,.inl w⟩)
    have pos := v.call.step_pos h.pos
    refine ih (i+v.call.step) _ (by omega) (by rw [Nat.add_mod_right,ix])
      (run.chain path) (r.put (k:=6) rfl ..) ((outputs v).advance active done ?_ Word.frame)
    apply Jobs.publish (p:=v.call) (k:=i) active.1
    change 0%_ = v.value i%_
    rw [Input.value,ite_eq_right bad]
    rfl

theorem failure (h : Valid v) (d : Device v.call P L code) (bad : v.gcd ≠ 1) :
    Executes P v.call.call.outputBytes 2 (fun _ => (v.call.output v.value).encode) := by
  refine Jobs.grid (g:=rejected v) d rfl h.pos
    (.inr (fun j hj => ⟨0,h.pos,.inr ⟨rfl,j,hj,by simp⟩⟩)) ?_
  intro t
  obtain ⟨m,run,done⟩ := clear h d bad t
  by_cases z : v.call.index t = 0
  · have own : ∀ l, stat l → (rejected v).write t l :=
      fun l s => ⟨0,⟨h.pos,by rw [Nat.zero_mod,z]⟩,.inr ⟨rfl,s⟩⟩
    refine ⟨_,(run.chain (report d z own)).retire (path:=.exit)
      (d.regs t) (d.code t) ⟨rfl,rfl,rfl⟩,?_⟩
    intro i active bound l hl
    rcases hl with out|⟨_,j,hj,rfl⟩
    · rw [← Word.frame (outside:=by
        obtain ⟨_,_,rfl⟩ := out;rintro ⟨_,_,e⟩;cases e)]
      exact done i active bound l out
    · intro _
      rw [Word.hit _ _ _ _ _ hj,Nat.zero_add]
      rfl
  · refine ⟨m,(run.chain (skip d z)).retire (path:=.exit)
      (d.regs t) (d.code t) ⟨rfl,rfl,rfl⟩,?_⟩
    intro i active bound l hl
    rcases hl with out|⟨rfl,_⟩
    · exact done i active bound l out
    · exact (z (active.2.symm.trans (Nat.zero_mod _))).elim

theorem success (h : Valid v) (d : Device v.call P L code) (ok : v.gcd = 1) :
    Executes P v.call.call.outputBytes 0 (fun _ => (v.call.output v.value).encode) := by
  obtain ⟨f,b⟩ := h.permutation ok
  refine Cycle.map (v:=v.word) (dst:=v.dst) d rfl (valid v L) h.pos h.limit f.bound
    (fun hi hj => f.injective hi hj) b.surjective ?_
    (fun _ _ _ => boot h d ok) ?_
  · intro i hi
    change _ = v.value (v.dst i)%_
    rw [Input.value,ite_eq_left ok,f.undo _ hi]
    rfl
  · intro t i hi M R W r own
    cases ev : v.eval
    · exact coeffRun h d hi r own ev
    · exact evalRun h d hi r own ev

theorem correct (v : Input) (h : Valid v) (fits : v.call.Fits) :
    v.call.Correct ringAutomorphismArt v.value v.status := by
  refine Invocation.certify (ntt:=false) ringAutomorphism_ptx_decoded
    ⟨rfl,rfl,rfl,rfl,rfl,by decide⟩ rfl h.pos fits ?_
  intro P L d
  rw [Input.status]
  split
  · exact success h d ‹_›
  · exact failure h d ‹_›

end SigabaNeo.Lattices.GPU.Runtime.Automorphism

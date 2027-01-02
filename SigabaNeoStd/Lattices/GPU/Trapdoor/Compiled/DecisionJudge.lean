import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionPost

/-! # Only the leader with the expected status may compare a proposal -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape PtxSym.Block.Choice Digits

set_option maxRecDepth 40960
set_option maxHeartbeats 7200000


namespace Plan

variable {p : Plan} {d : Data} {heap : List Alloc} {t : Id} {M N : Mem}
  {R W : WriteSet} {i j k x : ℕ} {l : Loc}


def gate (p : Plan) (x : ℕ) :=
  point (p.mode.atSite 621 601) (digits (p.mode.atSite 70 24) x ++
    p.mode.addresses p.work p.count 0)

def next (p : Plan) (d : Data) :=
  if d.drawFlag = p.mode.expected then p.gate (p.total d) else haltPoint p.mode

theorem Link.drawRead (b : Link p heap d) :
    Load ((p.prog heap).env lead) stable (p.prog heap).init .generic 4
      (disp (flagAddress p.s p.addr.draw)) d.drawFlag := by
  have loc := b.layout.drawFlag.generic b.placed b.adm p.mode.regular rfl lead.1 lead.2
    (by decide) (show 0 < 1 by decide)
  have small : p.addr.draw+p.s.drawStatus < 2^64 := by have := b.layout.drawFlag.end_le b.placed;omega
  rw [flag_eq b.valid.shape small,disp_eq small]
  exact b.input.drawFlag.load loc (resident _ _ _)

theorem branch_ne {a b : ℕ} (ha : a < 2^32) (hb : b < 2^32) :
    IntOp.taken (bit (Cmp.ne.on 32 true a b)) = decide (a ≠ b) := by
  have e : Cmp.ne.on 32 true a b = !(Cmp.eq.on 32 true a b) := rfl
  rw [taken_bit,e,decide_not]
  exact congrArg not (Bool.eq_iff_iff.mpr ((signed32 ha hb).trans decide_eq_true_iff.symm))

theorem Link.judge (b : Link p heap d) :
    let P := p.prog heap
    Through P lead stable blank P.init (p.mode.done p.work p.count (p.total d) 0)
      P.init (p.next d) := by
  have args := b.params lead
  have hc := (p.device heap).code lead
  have hd : d.drawFlag < 2^32 := b.input.drawFlag.1
  have test := branch_ne hd (show p.mode.expected < 2^32 by cases p.mode <;> decide)
  have flag := b.drawRead
  unfold next
  by_cases same : d.drawFlag = p.mode.expected
  · rw [ite_eq_left same]
    rw [decide_eq_false (not_not.mpr same)] at test
    unfold gate
    cases e : p.mode <;> rw [e] at hc test
    · refine through (path:=.branch false
            (.block 18 [.load p.addr.draw,.vector [p.s.width,p.s.dim],
              .load p.s.n,.vector [p.s.count,p.s.digits],
              .load d.drawFlag] (.branch false .stop))) hc ?_
      exact path%[rfl,Word.load_param args.draw allow [],rfl,Word.vector_param args.dimensions allow [],1,
        Word.load_param args.n allow [],1,rfl,Word.vector_param args.shape allow [],10,flag,1,congrArg some test,
        rfl,rfl,kept% 17]
    · refine through (path:=.branch false
            (.block 18 [.load p.addr.draw,.vector [p.s.width,p.s.dim],
              .load p.s.n,.vector [p.s.count,p.s.digits],
              .load d.drawFlag] (.branch false .stop))) hc ?_
      exact path%[rfl,Word.load_param args.draw allow [],rfl,Word.vector_param args.dimensions allow [],1,
        Word.load_param args.n allow [],1,rfl,Word.vector_param args.shape allow [],10,flag,1,congrArg some test,
        rfl,rfl,kept% 22]
  · rw [ite_eq_right same]
    rw [decide_eq_true same] at test
    cases e : p.mode <;> rw [e] at hc test <;>
      refine through (path:=.branch false (.block 18 [.load p.addr.draw,
        .vector [p.s.width,p.s.dim],.load p.s.n,.vector [p.s.count,p.s.digits],
        .load d.drawFlag] (.branch true .stop))) hc ?_ <;>
      exact path%[rfl,Word.load_param args.draw allow [],rfl,Word.vector_param args.dimensions allow [],
        1,Word.load_param args.n allow [],1,rfl,Word.vector_param args.shape allow [],
        10,flag,1,congrArg some test,rfl,rfl,True.intro]

theorem other (p : Plan) (heap : List Alloc) (t : Id) (ne : t.2.val ≠ 0)
    (x : ℕ) {z : Thread} (hz : Scalar.Live z (p.mode.done p.work p.count x t.2.val)) :
    ∃ u, Lane (p.prog heap) t blank M N z u blank ∧ finished (p.prog heap) t u := by
  have hc := (p.device heap).code t
  have skip : Through (p.prog heap) t blank blank M (p.mode.done p.work p.count x t.2.val)
      M (haltPoint p.mode) := by
    simp only [Mode.done,decide_eq_true ne]
    cases e : p.mode <;> rw [e] at hc <;>
      exact through (path:=.branch true .stop) hc ⟨rfl,rfl,rfl,trivial⟩
  obtain ⟨s,r,hs⟩ := skip.receive hz N
  obtain ⟨u,a,b⟩ := stop p heap t blank M N hs
  exact ⟨u,r.before a,b⟩

end Plan


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

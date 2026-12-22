import ExpLUT.InitRingCarry

namespace ExpLUT.InitPTX.Ring
open Lachesis Lachesis.Front Verify
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

open Replay LachesisReplayLink
namespace Carry

variable {b : Bool} {p : Dense.Plan} {m u : Bytes} {steps : Nat} {a : Basis}

def Produced (b : Bool) (a : Basis) (s : Words) :=
  ∀ h < 6, ∀ i < width b, Block a s .third
    ((rows b+1+h*width b+i)*Layout.poly (encrypt b).L) (encrypt b).L

theorem produced (out : WholeGrid (prior b p steps m) u a) :
    Produced b a (after b p steps u).input := by
  intro h hh i hi t ht j hj
  let g := prior b p steps m
  let f := Formula.row (g.cfg i) h
  have hn : i < g.a.n := by
    change i < (encrypt b).n
    have le : width b ≤ (encrypt b).n := by cases b <;> decide
    omega
  have mem : f ∈ Formula.fields (g.cfg i) := by
    unfold Formula.fields
    rw [ite_eq_right (by exact (by decide : ¬ (Task.enc != Task.enc) = true))]
    apply List.mem_cons_of_mem
    apply List.mem_append_right
    rw [ite_eq_left (show (g.cfg i).i < 6*(g.cfg i).a.L from hi)]
    exact List.mem_map.mpr ⟨h,List.mem_range.mpr hh,rfl⟩
  have ht' : t < f.count := by change t < 2*(encrypt b).L;omega
  have result := out _ hn _ mem _ ht' _ hj
  change (word (snapshot p.heap u) (g.a.origin g.p+(f.offset+Layout.index t j)))%B < a.table.q t
  erw [result.2.2.2.1,Nat.mod_eq_of_lt result.2.1]
  exact result.1

theorem fed_companion {s : Words} (sup : SuppliedBefore b a s) (prod : Produced b a s)
    {i : Nat} (hi : i < slots b) :
    Fed a s (encrypt b).L (2*(encrypt b).L) (Formula.companion (encrypt b).L (rows b) i) := by
  unfold Formula.companion
  dsimp only
  rw [show 2*(3*(encrypt b).L) = width b by unfold width;omega]
  let l := (encrypt b).L
  let w := width b
  let n := rows b
  let pkg := i/(w*w)
  let j := i/w%w
  let d := i/2%(3*l)
  let base := 2*n+2+12*w
  have hp : pkg < 4 := by
    unfold pkg w
    rw [Nat.div_lt_iff_lt_mul (by cases b <;> decide)]
    rw [← Nat.mul_assoc]
    exact hi
  have hj : j < w := Nat.mod_lt _ (by unfold w;cases b <;> decide)
  have bound : base+2*slots b = pkSize b := rfl
  have bottom : Fed a s l l (Formula.bottom l n pkg j) := by
    unfold Formula.bottom
    dsimp only
    split
    · exact prod (4+pkg) (by omega) _ hj
    have rr := prod (4-(pkg-1)) (by omega) _ hj
    have idx : 2*n+2+(2*(4-(pkg-1))+1)*w+j < pkSize b := by
      have le : (2*(4-(pkg-1))+1)*w ≤ 10*w := Nat.mul_le_mul_right _ (by omega)
      unfold base at bound;omega
    exact ⟨fun t ht k hk => sup.pk _ idx t (by change t < 2*l;omega) k hk,rr⟩
  let sec := Expr.aut (Formula.group (pkg-1)) Formula.secret
  let bot := Expr.digit d (Formula.bottom l n pkg j)
  let delta := Expr.mul (.load .cfg (Layout.p l)) bot
  have hs : Fed a s l (2*l) sec := sup.secret
  have ha : Fed a s l (2*l) delta := ⟨sup.injection,bottom⟩
  have adjust : Fed a s l (2*l) (if i%2 = 0 then Expr.mul sec delta else delta) := by
    split
    · exact ⟨hs,ha⟩
    exact ha
  have X := sup.pk (base+i) (by omega)
  have Y := sup.pk (base+slots b+i) (by omega)
  exact ⟨sup.compact i hi,⟨⟨hs,X⟩,Y⟩,adjust⟩

theorem following_sources (init : Input (encrypt b) p.toLayout steps m)
    (pub : (prior b p steps m).Published m u)
    (hw : Sources (prior b p steps m) a) (sup : SuppliedBefore b a (prior b p steps m).input)
    (out : WholeGrid (prior b p steps m) u a) :
    Sources (after b p steps u) a := by
  refine ⟨carry_encoded init pub hw,hw.low,?_⟩
  intro i hi f hf
  have one : f = Formula.first ((after b p steps u).cfg i) := List.mem_singleton.mp hf
  subst f
  have hi' : i < slots b := by
    change i < (companion b).n at hi
    rwa [show slots b = (companion b).n by cases b <;> rfl]
  exact fed_companion (carry_blocks init pub sup) (produced out) hi'

/-- The second launch consumes the concrete first launch. Its source
conditions follow from the initial inputs, even for overwritten rows. -/
theorem encryption
    (code : codeReady (encrypt b) (p.kernel .enc))
    (subsequent : codeReady (companion b) (p.kernel .companion))
    (x : Formula.verify (encrypt b) (p.kernel .enc).body.toArray)
    (y : Formula.verify (companion b) (p.kernel .companion).body.toArray)
    (budget : ceiling (encrypt b) ≤ p.fuel)
    (init : Input (encrypt b) p.toLayout steps m)
    (extra : Following b p.toLayout steps m)
    (hw : Sources (prior b p steps m) a) (sup : SuppliedBefore b a (prior b p steps m).input)
    (ok : Fourier.Valid a.table (encrypt b).L) :
    let s := (encrypt b).shape steps
    ∃ u v, SegmentRun p s (Dense.stageJobs s .enc) m v ∧
      (prior b p steps m).Published m u ∧ WholeGrid (prior b p steps m) u a ∧
      (after b p steps u).Published u v ∧ WholeGrid (after b p steps u) v a ∧
      stored p.heap v = encImages b p steps (snapshot p.heap m) (stored p.heap m) ∧
      snapshot p.heap v = encImages b p steps (snapshot p.heap m) (snapshot p.heap m) := by
  obtain ⟨u,v,_,pub,comp,pub',comp',rest⟩ := dense_enc_stage code subsequent budget init extra
  have h := hw.supplied init.steps_ok
  have front := whole_of_output ok h (output x init.steps_ok (words_lt _ _) h comp)
  have h' := (following_sources init pub hw sup front).supplied init.steps_ok
  have back := whole_of_output ok h' (output y init.steps_ok (words_lt _ _) h' comp')
  have h1 := prefix_of_published code init pub
  have h2 := prefix_of_published subsequent (next_input init extra pub comp) pub'
  have run : Prefix p ((encrypt b).shape steps) (Dense.stageJobs ((encrypt b).shape steps) .enc) m v :=
    Prefix.trans (host (st := .enc) (op := .encPrepare) rfl) (h1.trans h2)
  exact ⟨u,v,run.close,pub,front,pub',back,rest⟩

end Carry
end ExpLUT.InitPTX.Ring

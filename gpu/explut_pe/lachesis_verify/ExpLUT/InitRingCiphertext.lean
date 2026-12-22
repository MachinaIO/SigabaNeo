import ExpLUT.InitRingInline

namespace ExpLUT.InitPTX.Ring
open Lachesis Lachesis.Front Verify
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000


open Replay LachesisReplayLink
namespace Carry
variable {b : Bool} {p : Dense.Plan} {m u v : Bytes} {steps : Nat} {a : Basis}

theorem expand (init : Input (encrypt b) p.toLayout steps m)
    (pub : (prior b p steps m).Published m u)
    (out : WholeGrid (prior b p steps m) u a) {i : Nat} (hi : i < slots b) :
    Link a b p steps m u (2*(encrypt b).L)
      (Formula.companion (encrypt b).L (rows b) i) (expanded (prior b p steps m) i) := by
  let g := prior b p steps m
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
  have bottom : Link a b p steps m u l (Formula.bottom l n pkg j) (expandedBottom g pkg j) := by
    unfold Formula.bottom expandedBottom
    dsimp only
    split
    · exact link_row out (h := 4+pkg) (by omega) hj
    have idx : 2*n+2+(2*(4-(pkg-1))+1)*w+j < pkSize b := by
      have le : (2*(4-(pkg-1))+1)*w ≤ 10*w := Nat.mul_le_mul_right _ (by omega)
      unfold base at bound;omega
    exact Same.aut (Same.minus (link_pk init pub idx (by omega))
      (link_row out (h := 4-(pkg-1)) (by omega) hj)) _
  have sec : Link a b p steps m u (2*l) Formula.secret Formula.secret := by
    apply link_constant init pub (by decide) _ le_rfl
    rw [zero_add];exact le_rfl
  have injection : Link a b p steps m u (2*l)
      (.load .cfg (Layout.p l)) (.load .cfg (Layout.p l)) := by
    apply link_constant init pub (by decide) _ le_rfl
    cases b <;> norm_num [prior,actual,instanceOf,Launch.cfg,context,variant,Context.span,encrypt,
      l,Layout.p,Layout.poly,Mode.L,Mode.rows]
  have error : Link a b p steps m u (2*l) (Formula.ct l (start b+i)) (Formula.ct l (start b+i)) := by
    intro t ht k hk
    simp only [Formula.ct,Direct.coeff,layer,memo_eq]
    rw [tail_preserved pub (by rw [Nat.add_mul];unfold l;omega)]
  have X := link_pk (a := a) init pub (i := base+i) (by omega) le_rfl
  have Y := link_pk (a := a) init pub (i := base+slots b+i) (by omega) le_rfl
  have auto := Same.aut sec (Formula.group (pkg-1))
  have digit := Same.digit (k := d) (n := 2*l) bottom
    (Nat.mod_lt _ (by unfold l;cases b <;> decide))
  have delta := Same.times injection digit
  unfold Formula.companion expanded
  dsimp only
  rw [show 2*(3*(encrypt b).L) = width b by unfold width;omega]
  apply Same.plus error
  apply Same.minus (Same.plus (Same.times auto X) Y)
  split
  · exact Same.times auto delta
  exact delta

def Payload (b : Bool) (p : Dense.Plan) (steps : Nat) (m v : Bytes) (a : Basis) :=
  let g := prior b p steps m
  let l := (encrypt b).L
  ∀ i < slots b, ∀ t < 2*l, ∀ j < 16,
    let x := Direct.coeff a g.input l (2*l) (expanded g i) t j
    x < a.table.q t ∧
      (after b p steps m).At v i (p.ct+((start b+i)*Layout.poly l+Layout.index t j)) x

theorem full (init : Input (encrypt b) p.toLayout steps m)
    (pub : (prior b p steps m).Published m u)
    (out : WholeGrid (prior b p steps m) u a)
    (comp : WholeGrid (after b p steps u) v a) :
    Payload b p steps m v a := by
  unfold Payload
  intro g l i hi t ht j hj
  let y := after b p steps u
  have hn : i < y.a.n := by
    change i < (companion b).n
    rwa [show (companion b).n = slots b by cases b <;> rfl]
  have mem : Formula.first (y.cfg i) ∈ Formula.fields (y.cfg i) := List.mem_singleton_self _
  have eq := expand init pub out hi t ht j hj
  rw [← eq]
  have off : (start b+i)*Layout.poly l = (Formula.first (y.cfg i)).offset := by
    rw [Nat.add_mul];cases b <;> rfl
  rw [off]
  exact comp _ hn _ mem _ ht _ hj

end Carry
namespace Fixtures
open Carry
variable {b : Bool} {p : Dense.Plan} {m : Bytes} {steps : Nat}

/-- Both parts of the final ciphertext, as negacyclic formulas solely
in the initial buffers. No intermediate memory appears in the statement. -/
theorem ciphertext
    (code : codeReady (encrypt b) (p.kernel .enc))
    (subsequent : codeReady (companion b) (p.kernel .companion))
    (x : Formula.verify (encrypt b) (p.kernel .enc).body.toArray)
    (y : Formula.verify (companion b) (p.kernel .companion).body.toArray)
    (budget : ceiling (encrypt b) ≤ p.fuel)
    (init : Input (encrypt b) p.toLayout steps m)
    (extra : Following b p.toLayout steps m)
    (hw : Cells (prior b p steps m))
    (sup : SuppliedBefore b (basis b) (prior b p steps m).input) :
    let s := (encrypt b).shape steps
    ∃ v, SegmentRun p s (Dense.stageJobs s .enc) m v ∧
      WholeGrid (prior b p steps m) v (basis b) ∧ Payload b p steps m v (basis b) ∧
      stored p.heap v = encImages b p steps (snapshot p.heap m) (stored p.heap m) ∧
      snapshot p.heap v = encImages b p steps (snapshot p.heap m) (snapshot p.heap m) := by
  obtain ⟨u,v,run,pub,first,next,second,rest⟩ := enc_pair code subsequent x y budget init extra hw sup
  exact ⟨v,run,final_prefix first next,full init pub first second,rest⟩

end Fixtures
end ExpLUT.InitPTX.Ring

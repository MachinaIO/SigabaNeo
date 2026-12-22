import ExpLUT.InitRingPreserved

namespace ExpLUT.InitPTX.Ring
open Lachesis Lachesis.Front Verify
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000


namespace Carry
open Replay LachesisReplayLink Direct
variable {a : Basis} {l n k : Nat} {w v : Words} {x y u z : Expr}

def Same (a : Basis) (w v : Words) (l n : Nat) (x y : Expr) :=
  ∀ t < n, ∀ j < 16, coeff a w l n x t j = coeff a v l n y t j

theorem Same.plus (h : Same a w v l n x u) (r : Same a w v l n y z) :
    Same a w v l n (.add x y) (.add u z) := by
  intro t ht j hj
  simp only [coeff,layer,memo_eq,h _ ht _ hj,r _ ht _ hj]

theorem Same.minus (h : Same a w v l n x u) (r : Same a w v l n y z) :
    Same a w v l n (.sub x y) (.sub u z) := by
  intro t ht j hj
  simp only [coeff,layer,memo_eq,h _ ht _ hj,r _ ht _ hj]

theorem Same.times (h : Same a w v l n x u) (r : Same a w v l n y z) :
    Same a w v l n (.mul x y) (.mul u z) := by
  intro t ht j _
  simp only [coeff,layer,memo_eq]
  exact mul_congr (h t ht) (r t ht) j

theorem Same.aut (h : Same a w v l n x u) (k : Nat) :
    Same a w v l n (.aut k x) (.aut k u) := by
  intro t ht j _
  simp only [coeff,layer,memo_eq]
  exact aut_congr (h t ht) j

theorem Same.digit (h : Same a w v l l x u) (hk : k < 3*l) :
    Same a w v l n (.digit k x) (.digit k u) := by
  intro t ht j hj
  simp only [coeff,layer,memo_eq,h (k/3) (by omega) j hj]

variable {b : Bool} {p : Dense.Plan} {m mid : Bytes} {steps : Nat}

abbrev Link (a : Basis) (b : Bool) (p : Dense.Plan) (steps : Nat) (m mid : Bytes) :=
  Same a (after b p steps mid).input (prior b p steps m).input (encrypt b).L

theorem link_constant (init : Input (encrypt b) p.toLayout steps m)
    (pub : (prior b p steps m).Published m mid)
    {bank : Bank} (ne : bank ≠ .third) {off : Nat}
    (bound : off+Layout.poly (encrypt b).L ≤ ((prior b p steps m).cfg 0).span bank)
    (hn : n ≤ 2*(encrypt b).L) :
    Link a b p steps m mid n (.load bank off) (.load bank off) := by
  intro t ht j hj
  simp only [coeff,layer,memo_eq]
  rw [unchanged init pub ne (by unfold Layout.index;unfold Layout.poly at bound;omega)]

theorem link_pk (init : Input (encrypt b) p.toLayout steps m)
    (pub : (prior b p steps m).Published m mid)
    {i : Nat} (hi : i < pkSize b) (hn : n ≤ 2*(encrypt b).L) :
    Link a b p steps m mid n (Formula.pk (encrypt b).L i) (Formula.pk (encrypt b).L i) := by
  apply link_constant init pub (by decide) _ hn
  have pkroom : pkSize b * Layout.poly (encrypt b).L =
      ((prior b p steps m).cfg 0).span .pk := by cases b <;> rfl
  rw [← pkroom,← Nat.succ_mul];exact Nat.mul_le_mul_right _ hi

theorem link_row (out : WholeGrid (prior b p steps m) mid a)
    {h i : Nat} (hh : h < 6) (hi : i < width b) :
    Link a b p steps m mid (encrypt b).L
      (Formula.ct (encrypt b).L (rows b+1+h*width b+i))
      (Formula.row ((prior b p steps m).cfg i) h).expr := by
  intro t ht j hj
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
  obtain ⟨_,lw,_,val,_⟩ := out _ hn _ mem _ ht' _ hj
  simp only [Formula.ct,coeff,layer,memo_eq]
  change (word (snapshot p.heap mid) (g.a.origin g.p+(f.offset+Layout.index t j)))%B =
    coeff a g.input g.a.L g.a.L f.expr t j
  change word (snapshot p.heap mid) (g.a.origin g.p+(f.offset+Layout.index t j)) =
    coeff a g.input g.a.L f.count f.expr t j at val
  rw [val,Nat.mod_eq_of_lt lw]
  have pad (z : Expr) :
      coeff a g.input g.a.L (2*g.a.L) (.pad z) t j =
        coeff a g.input g.a.L g.a.L (.pad z) t j := by
    simp only [coeff,layer,memo_eq]
  unfold f Formula.row
  dsimp only
  split <;> exact pad _

def expandedBottom (g : Launch) (pkg j : Nat) : Expr :=
  let w := 6*g.a.L
  let n := g.a.rows+3*g.a.L
  if pkg < 2 then (Formula.row (g.cfg j) (4+pkg)).expr
  else
    let h := 4-(pkg-1)
    let msg := Formula.pk g.a.L (2*n+2+(2*h+1)*w+j)
    .aut (Formula.group (pkg-1)) (.sub msg (Formula.row (g.cfg j) h).expr)

/-- Each compact ciphertext expression reads the original buffers only.
The low row polynomials used in the digit extraction are substituted in full. -/
def expanded (g : Launch) (i : Nat) : Expr :=
  let l := g.a.L
  let n := g.a.rows+3*l
  let w := 6*l
  let pkg := i/(w*w)
  let j := i/w%w
  let d := i/2%(3*l)
  let sec := Expr.aut (Formula.group (pkg-1)) Formula.secret
  let digit := Expr.digit d (expandedBottom g pkg j)
  let delta := Expr.mul (.load .cfg (Layout.p l)) digit
  let adjust := if i%2 = 0 then Expr.mul sec delta else delta
  let base := 2*n+2+12*w
  let acc := Formula.mac (Formula.pk l (base+4*w*w+i)) sec (Formula.pk l (base+i))
  .add (Formula.ct l (n+1+6*w+i)) (.sub acc adjust)

end Carry
end ExpLUT.InitPTX.Ring

import ExpLUT.InitRingSources

namespace ExpLUT.InitPTX.Ring
open Lachesis Lachesis.Front Verify
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

open Replay LachesisReplayLink
namespace Carry

abbrev encrypt (b : Bool) : Mode := ⟨.enc,b⟩
abbrev companion (b : Bool) : Mode := ⟨.companion,b⟩

def rows (b : Bool) := (encrypt b).rows+3*(encrypt b).L
def width (b : Bool) := 6*(encrypt b).L
def slots (b : Bool) := 4*width b*width b
def start (b : Bool) := rows b+1+6*width b
def pkSize (b : Bool) := 2*rows b+2+12*width b+2*slots b

def Block (a : Basis) (s : Words) (bank : Bank) (offset n : Nat) :=
  ∀ t < n, ∀ j < 16, s bank (offset+Layout.index t j)%B < a.table.q t

/-- Canonical input polynomials of the second grid that are not produced by
the first. The upper residues of low-only public fields may be zero. -/
structure SuppliedBefore (b : Bool) (a : Basis) (s : Words) : Prop where
  pk : ∀ i < pkSize b, Block a s .pk (i*Layout.poly (encrypt b).L) (2*(encrypt b).L)
  secret : Block a s .fourth 0 (2*(encrypt b).L)
  injection : Block a s .cfg (Layout.p (encrypt b).L) (2*(encrypt b).L)
  compact : ∀ i < slots b, Block a s .third ((start b+i)*Layout.poly (encrypt b).L) (2*(encrypt b).L)

variable {b : Bool} {p : Dense.Plan} {m u : Bytes} {steps : Nat} {a : Basis}

abbrev prior (b : Bool) (p : Dense.Plan) (steps : Nat) (m : Bytes) :=
  actual (encrypt b) p steps .enc m
abbrev after (b : Bool) (p : Dense.Plan) (steps : Nat) (u : Bytes) :=
  actual (companion b) p steps .enc u

theorem unchanged (init : Input (encrypt b) p.toLayout steps m)
    (pub : (prior b p steps m).Published m u) {bank : Bank} (ne : bank ≠ .third)
    {v : Nat} (hv : v+8 ≤ ((prior b p steps m).cfg 0).span bank) :
    (after b p steps u).input bank v = (prior b p steps m).input bank v := by
  let g := prior b p steps m
  change word (snapshot p.heap u) (bank.base g.args+v) =
         word (snapshot p.heap m) (bank.base g.args+v)
  apply pack_congr (n := 8)
  intro k hk
  refine (pub.outside _ ?_).2
  intro i _
  change v+8 ≤ (g.cfg 0).span bank at hv
  apply apart (g := g) (b := bank) init.spaces ne <;> omega

theorem tail_preserved (pub : (prior b p steps m).Published m u)
    {v : Nat} (hv : start b * Layout.poly (encrypt b).L ≤ v) :
    (after b p steps u).input .third v = (prior b p steps m).input .third v := by
  let g := prior b p steps m
  change word (snapshot p.heap u) (p.ct+v) = word (snapshot p.heap m) (p.ct+v)
  apply pack_congr (n := 8)
  intro k hk
  refine (pub.outside _ ?_).2
  intro i _ own
  have tr : g.out = (g.cfg 0).ranges.map (addBase p.ct) := translate (c := g.cfg 0) g.p g.stage g.steps rfl
  change Dense.ownsByte g.out g.a.n i _ = true at own
  rw [tr] at own
  simp only [Dense.ownsByte,Bool.and_eq_true,List.any_eq_true,List.mem_map,decide_eq_true_eq] at own
  obtain ⟨_,d,⟨r,hr,rfl⟩,hi,_,up⟩ := own
  dsimp only [addBase] at up
  change r ∈ (variant (encrypt b) 0 _).ranges at hr
  simp only [Context.ranges,variant,encrypt,List.mem_append,List.mem_cons,List.not_mem_nil,
    List.mem_map,List.mem_range] at hr
  rcases hr with (rfl|rfl|bad)|⟨h,hh,rfl⟩
  all_goals first | contradiction | (cases b <;>
    norm_num [addBase,start,rows,width,encrypt,Mode.L,Mode.rows,Layout.poly] at hi up hv <;> omega)

theorem carry_blocks (init : Input (encrypt b) p.toLayout steps m)
    (pub : (prior b p steps m).Published m u) (s : SuppliedBefore b a (prior b p steps m).input) :
    SuppliedBefore b a (after b p steps u).input := by
  have pkroom : pkSize b * Layout.poly (encrypt b).L =
      ((prior b p steps m).cfg 0).span .pk := by cases b <;> rfl
  have cfgroom : Layout.p (encrypt b).L + Layout.poly (encrypt b).L ≤
      ((prior b p steps m).cfg 0).span .cfg := by
    cases b <;> norm_num [prior,actual,instanceOf,Launch.cfg,context,variant,Context.span,encrypt,
      Layout.p,Layout.poly,Mode.L,Mode.rows]
  have room : Layout.poly (encrypt b).L = ((prior b p steps m).cfg 0).span .fourth := rfl
  have idx : ∀ t < 2*(encrypt b).L, ∀ j < 16,
      Layout.index t j+8 ≤ Layout.poly (encrypt b).L := by
    unfold Layout.poly Layout.index;intros;omega
  constructor
  · intro i hi t ht j hj
    rw [unchanged init pub (by decide)]
    · exact s.pk _ hi _ ht _ hj
    rw [← pkroom]
    have le := Nat.mul_le_mul_right (Layout.poly (encrypt b).L) hi
    rw [Nat.succ_mul] at le
    have := idx t ht j hj;omega
  · intro t ht j hj
    rw [unchanged init pub (by decide)]
    · exact s.secret _ ht _ hj
    rw [← room,zero_add];exact idx _ ht _ hj
  · intro t ht j hj
    rw [unchanged init pub (by decide)]
    · exact s.injection _ ht _ hj
    have := idx t ht j hj;omega
  intro i hi t ht j hj
  rw [tail_preserved pub (by rw [Nat.add_mul];omega)]
  exact s.compact _ hi _ ht _ hj

def tableEnd (b : Bool) := Layout.p (encrypt b).L

theorem encoded_copy {s s' : Words} {tab : Tables}
    (h : Encoded (encrypt b).L s tab) (eq : ∀ v, v+8 ≤ tableEnd b → s' .cfg v = s .cfg v) :
    Encoded (encrypt b).L s' tab := by
  have pair : ∀ v x m, v+16 ≤ tableEnd b → PairAt s v x m → PairAt s' v x m := by
    intro v x m le hs;unfold PairAt
    rw [eq _ (by omega),eq _ (by omega)];exact hs
  refine ⟨h.size,?_,?_,?_,?_,?_⟩
  · intro t ht;rw [eq, h.modulus t ht]
    cases b <;> norm_num [tableEnd,encrypt,Layout.p,Mode.L,Layout.modulus] at ht ⊢ <;> omega
  · intro t ht j hj;refine pair _ _ _ ?_ (h.psi _ ht _ hj)
    cases b <;> norm_num [tableEnd,encrypt,Layout.p,Mode.L,Layout.psi] at ht ⊢ <;> omega
  · intro t ht;refine pair _ _ _ ?_ (h.invN _ ht)
    cases b <;> norm_num [tableEnd,encrypt,Layout.p,Mode.L,Layout.invN] at ht ⊢ <;> omega
  · intro d hd hld t ht;refine pair _ _ _ ?_ (h.inv _ hd hld _ ht)
    cases b <;> norm_num [tableEnd,encrypt,Layout.p,Mode.L,Layout.inv] at hd ⊢ <;> omega
  intro t ht;dsimp only
  rw [eq,eq];exact h.recip _ ht
  all_goals cases b <;> norm_num [tableEnd,encrypt,Layout.p,Mode.L,Layout.rest,Layout.reciprocal]
    at ht ⊢ <;> omega

theorem carry_encoded (init : Input (encrypt b) p.toLayout steps m)
    (pub : (prior b p steps m).Published m u)
    (hw : Sources (prior b p steps m) a) :
    Encoded (encrypt b).L (after b p steps u).input a.table := by
  refine encoded_copy hw.toEncoded ?_
  intro v hv
  apply unchanged init pub (by decide)
  refine le_trans hv ?_
  cases b <;> norm_num [prior,actual,instanceOf,Launch.cfg,context,variant,Context.span,encrypt,
    tableEnd,Layout.p,Mode.L,Mode.rows]

end Carry
end ExpLUT.InitPTX.Ring

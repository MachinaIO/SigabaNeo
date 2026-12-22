import ExpLUT.RootMath

namespace ExpLUT
open Lachesis Lachesis.Front Root
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def sampleGUpdateBody : Code := kernel% "../ptx/sampler_step.ptx" "sampleg_update"
def ldlScaleBody : Code := kernel% "../ptx/sampler_step.ptx" "ldl_scale"

namespace SamplerStep

private def por (x y : Nat) := AluOp.apply (.or 1) [x,y]
private def pand (x y : Nat) := AluOp.apply (.and 1) [x,y]
private def c (x y b : Nat) := lt (mid x y b) (hi y b)
private def d (x y a b : Nat) := lt (mulL x y a b) (mid x y b)
private def first (x y a b : Nat) := add (add (hi x b) (lo a x)) (sel 1 0 (c x y b))
private def last (x y a b : Nat) := add (add (first x y a b) (hi y a)) (sel 1 0 (d x y a b))

private structure Product (x y a b : Nat) : Prop where
  flag₁ : por (neq (hi x a) 0) (lt (first x y a b) (lo a x)) = 0
  flag₂ : por (pand (c x y b) (eq64 (first x y a b) (lo a x)))
    (lt (last x y a b) (first x y a b)) = 0
  flag₃ : sel 1 0 (pand (d x y a b) (eq64 (last x y a b) (first x y a b))) = 0
  highWord : last x y a b = (mag x y * mag a b / B) / B
  lowWord : mulL x y a b = (mag x y * mag a b / B) % B

private theorem monotone {x y u v : Nat} (hx : x < B) (hy : y < B)
    (h : x + sel 1 0 (lt u v) ≤ y) :
    lt y x = 0 ∧ pand (lt u v) (eq64 y x) = 0 := by
  rw [Root.lt_eq hy hx, Root.eq64_eq hy hx, ite_eq_right (by omega : ¬ y < x)]
  refine ⟨rfl, ?_⟩
  by_cases he : y = x
  · rw [ite_eq_left he]
    have hz : lt u v = 0 := by
      change x + (if lt u v = 0 then 0 else 1) ≤ y at h
      split at h <;> omega
    rw [hz]
    rfl
  · rw [ite_eq_right he]
    simp [pand, AluOp.apply]

private theorem product {x y a b : Nat} (hx : x < B) (hy : y < B)
    (ha : a < B) (hb : b < B) (h : mag x y * mag a b < 2^192) : Product x y a b := by
  have hm : mid x y b < B := Nat.mod_lt _ (by decide : 0 < B)
  have hs : hi y b < B := by
    rw [high hy hb]
    exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (Nat.mul_lt_mul_of_lt_of_lt hy hb)
  have hc : sel 1 0 (c x y b) = (hi y b + lo b x)/B :=
    carry_eq hs (show lo b x < B from Nat.mod_lt _ (by decide : 0 < B))
  have hd : sel 1 0 (d x y a b) = (mid x y b + lo a y)/B :=
    carry_eq hm (show lo a y < B from Nat.mod_lt _ (by decide : 0 < B))
  have expanded : mag x y * mag a b =
      a*x*B*B + x*b*B + y*a*B + y*b := by unfold mag; ring
  have hax : a*x < B := by
    rw [expanded] at h
    unfold B at *
    omega
  have hlo : lo a x = a*x := Nat.mod_eq_of_lt hax
  have full : mag x y * mag a b =
      (lo a x + hi x b + sel 1 0 (c x y b) + hi y a + sel 1 0 (d x y a b))*B*B +
      mulL x y a b*B + y*b%B := by
    rw [expanded, hlo, hc, hd, mulL, mid, high hx hb, high hy ha, high hy hb]
    simp only [add, lo, AluOp.apply, Nat.mul_comm b x, Nat.mul_comm a y, B]
    clear * - x y a b
    omega
  have h1 : first x y a b = lo a x + hi x b + sel 1 0 (c x y b) := by
    change ((_ + _)%B + _)%B = _
    unfold B at *
    omega
  have h2 : last x y a b = first x y a b + hi y a + sel 1 0 (d x y a b) := by
    change ((_ + _)%B + _)%B = _
    unfold B at *
    omega
  have hf : first x y a b < B := Nat.mod_lt _ (by decide : 0 < B)
  have hl : last x y a b < B := Nat.mod_lt _ (by decide : 0 < B)
  have hm' : mulL x y a b < B := Nat.mod_lt _ (by decide : 0 < B)
  obtain ⟨f1,f2⟩ := monotone (show lo a x < B by omega) hf
    (u := mid x y b) (v := hi y b) (by rw [h1]; exact Nat.add_le_add_right (Nat.le_add_right _ _) _)
  obtain ⟨f3,f4⟩ := monotone hf hl (u := mulL x y a b) (v := mid x y b)
    (by rw [h2]; exact Nat.add_le_add_right (Nat.le_add_right _ _) _)
  rw [← h1, ← h2] at full
  constructor
  · rw [high hx ha, Nat.mul_comm x a, Nat.div_eq_of_lt hax, f1]
    rfl
  · rw [c, f2, f3]
    rfl
  · rw [d, f4]
    rfl
  · unfold B at *
    omega
  · unfold B at *
    omega

private def checked (x y u v a b : Nat) := sel 1 0 (AluOp.apply (.setp .eq 16 true)
  [AluOp.apply (.or 16)
    [sel 1 0 (pand (d u v a b) (eq64 (last u v a b) (first u v a b))),
     sel 1 0 (pand (d x y a b) (eq64 (last x y a b) (first x y a b)))],0])

private theorem scaling {p x y u v a b : Nat} (hr : Product x y a b) (hi : Product u v a b) :
    Refines ldlScaleBody (params [p,x,y,u,v,a,b] ++
      [output p (last x y a b), second p (mulL x y a b),
       .write (address p 16) (last u v a b % B),
       .write (address p 24) (mulL u v a b % B),
       .write (address p 32) (checked x y u v a b % B)]) := by
  apply refineCert
  intro e
  iterate 7 refine Cert.load rfl ?_
  iterate 22 refine Cert.alu _ rfl rfl rfl ?_
  refine Cert.skip (congrArg some hr.flag₁) ?_
  iterate 4 refine Cert.alu _ rfl rfl rfl ?_
  refine Cert.skip (congrArg some hr.flag₂) ?_
  iterate 23 refine Cert.alu _ rfl rfl rfl ?_
  refine Cert.skip (congrArg some hi.flag₁) ?_
  iterate 4 refine Cert.alu _ rfl rfl rfl ?_
  refine Cert.skip (congrArg some hi.flag₂) ?_
  iterate 4 refine Cert.alu _ rfl rfl rfl ?_
  iterate 4 refine Cert.store _ rfl rfl ?_
  iterate 3 refine Cert.alu _ rfl rfl rfl ?_
  refine Cert.store _ rfl rfl ?_
  exact Cert.stop rfl

end SamplerStep
open SamplerStep

/-- Scale both nonnegative Q64.64 components by the supplied pivot root.
The fifth stored word is the validity flag from C::valid. -/
theorem ldl_scale (p x y u v a b : Nat) (hx : x < B) (hy : y < B) (hu : u < B) (hv : v < B)
    (ha : a < B) (hb : b < B) (hr : mag x y * mag a b < 2^192)
    (hi : mag u v * mag a b < 2^192) :
    Refines ldlScaleBody (params [p,x,y,u,v,a,b] ++
      [output p (mag x y * mag a b / B / B), second p (mag x y * mag a b / B),
       .write (address p 16) (mag u v * mag a b / B / B),
       .write (address p 24) (mag u v * mag a b / B % B), .write (address p 32) 1]) := by
  have r := SamplerStep.product hx hy ha hb hr
  have i := SamplerStep.product hu hv ha hb hi
  have h := scaling (p := p) r i
  have h1 : checked x y u v a b % B = 1 := by
    rw [checked, r.flag₃, i.flag₃]
    rfl
  have h2 : mag u v * mag a b / B / B < B := by unfold B at *; omega
  unfold second at *
  rw [r.highWord, r.lowWord, i.highWord, i.lowWord, h1, Nat.mod_mod, Nat.mod_mod,
    Nat.mod_eq_of_lt h2] at h
  exact h

#print axioms ldl_scale

namespace SamplerStep

def sign (x : Int) : Nat := if x < 0 then 1 else 0

def result (p : Nat) (z : Int) :=
  [output p z.natAbs, second p (sign z), Access.write (address p 16) 0]

private def abs64 (x : Nat) := AluOp.apply (.max 64 true) [x, AluOp.apply (.neg 64) [x]]
private def sign64 (x : Nat) := AluOp.apply (.cvt 16 64 false) [shr x 63]

private theorem decode {x : Int} (hl : -(2^63) ≤ x) (hh : x < 2^63) :
    abs64 (ofInt 64 x) = x.natAbs ∧ sign64 (ofInt 64 x) = sign x ∧
    AluOp.apply (.setp .gt 64 true) [ofInt 64 x,B-1] = (if x < 0 then 0 else 1) := by
  constructor
  · simp [abs64, AluOp.apply, Cmp.on, Cmp.test, toInt, ofInt]
    split_ifs <;> omega
  constructor
  · change (((ofInt 64 x % B) >>> 63) % B) % 2^16 = _
    rw [Nat.shiftRight_eq_div_pow]
    unfold ofInt B sign
    split <;> omega
  · simp [AluOp.apply, Cmp.on, Cmp.test, toInt, ofInt, B]
    split_ifs <;> omega

private def half (x w : Nat) := add (hi x 0) (lo x w)
private def scaled (x w : Nat) := add (half x w) (hi 0 w)
private def bad (x w : Nat) := por (lt (scaled x w) (half x w))
  (por (lt (half x w) (hi x 0)) (neq (hi x w) 0))
private def direction (x w : Nat) := sel 1 0 (pand
  (neq (AluOp.apply (.or 64) [scaled (abs64 x) w,hi 0 0]) 0)
  (AluOp.apply (.setp .gt 64 true) [x,B-1]))

private theorem mulInt {x : Int} {w : Nat} (hl : -(2^63) ≤ x) (hh : x < 2^63)
    (hw : w < B) (hb : x.natAbs*w < B) :
    scaled (abs64 (ofInt 64 x)) w = (-(x*w)).natAbs ∧
    bad (abs64 (ofInt 64 x)) w = 0 ∧
    direction (ofInt 64 x) w = sign (-(x*w)) := by
  obtain ⟨hx,_,hg⟩ := decode hl hh
  have ha : x.natAbs < B := by unfold B; omega
  have hh0 : hi x.natAbs 0 = 0 := by rw [high ha (by decide), Nat.mul_zero]; rfl
  have h0w : hi 0 w = 0 := by rw [high (by decide) hw, Nat.zero_mul]; rfl
  have h1 : half x.natAbs w = x.natAbs*w := by
    rw [half, hh0]
    change (0 + x.natAbs*w%B)%B = _
    rw [Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hb]
  have h2 : scaled x.natAbs w = x.natAbs*w := by
    rw [scaled, h1, h0w]
    exact Nat.mod_eq_of_lt hb
  rw [hx, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
  refine ⟨h2, ?_, ?_⟩
  · rw [bad, h2, h1, hh0, high ha hw, Nat.div_eq_of_lt hb, Root.lt_eq hb hb,
      Root.lt_eq hb (by decide), ite_eq_right (lt_irrefl _), ite_eq_right (Nat.not_lt_zero _)]
    rfl
  · rw [direction, hx, h2, hg]
    have hw' : AluOp.apply (.or 64) [x.natAbs*w,hi 0 0] = x.natAbs*w := by
      change (x.natAbs*w ||| 0)%B = _
      rw [Nat.or_zero, Nat.mod_eq_of_lt hb]
    rw [hw', Root.neq_eq hb (by decide)]
    have eq : (x*w).natAbs = x.natAbs*w := by rw [Int.natAbs_mul, Int.natAbs_natCast]
    by_cases hn : x < 0
    · have := Int.mul_nonpos_of_nonpos_of_nonneg hn.le (Int.natCast_nonneg w)
      rw [ite_eq_left hn, sign, ite_eq_right (by omega : ¬ -(x*w) < 0)]
      split <;> rfl
    · have := Int.mul_nonneg (le_of_not_gt hn) (Int.natCast_nonneg w)
      rw [ite_eq_right hn, sign]
      split_ifs <;> first | rfl | omega

private def eq16 (x y : Nat) := AluOp.apply (.setp .eq 16 true) [x,y]
private def ne16 (x : Nat) := AluOp.apply (.setp .ne 16 true) [x,0]
private theorem signCases (x : Int) : sign x = 0 ∨ sign x = 1 := by
  unfold sign
  split <;> simp

private theorem eqSigns (x y : Int) :
    eq16 (sign x) (sign y) = if sign x = sign y then 1 else 0 := by
  rcases signCases x with hx|hx <;> rcases signCases y with hy|hy <;> rw [hx,hy] <;> rfl

private theorem clean {x z : Int} (hz : z.natAbs < B)
    (hs : z ≠ 0 → sign x = sign z) :
    sel 1 0 (pand (neq (AluOp.apply (.or 64) [0,z.natAbs]) 0) (ne16 (sign x))) = sign z := by
  have h1 : AluOp.apply (.or 64) [0,z.natAbs] = z.natAbs := by
    change (0 ||| z.natAbs)%B = _
    rw [Nat.zero_or, Nat.mod_eq_of_lt hz]
  rw [h1, Root.neq_eq hz (by decide)]
  by_cases h : z = 0
  · subst z
    rcases signCases x with hx|hx <;> rw [hx] <;> rfl
  · rw [ite_eq_right (by omega : z.natAbs ≠ 0), hs h]
    rcases signCases z with hx|hx <;> rw [hx] <;> rfl

variable {s : S} {e : E} {tr : List Access}

private theorem rr {o d tail x y a b}
    (ha : s.regs a = some x) (hb : s.regs b = some y) (har : 2 = o.arity)
    (hu : o.unspec [x,y] = none)
    (k : Cert e (fun _ => False) (s.set d (o.apply [x,y])).adv tail tr) :
    Cert e (fun _ => False) s ((none, .alu o d [.reg a, .reg b]) :: tail) tr :=
  Cert.alu [x,y] (by simp [TState.val, ha, hb]) har hu k

private theorem ri {o d tail x y a}
    (ha : s.regs a = some x) (har : 2 = o.arity) (hu : o.unspec [x,y] = none)
    (k : Cert e (fun _ => False) (s.set d (o.apply [x,y])).adv tail tr) :
    Cert e (fun _ => False) s ((none, .alu o d [.reg a, .imm y]) :: tail) tr :=
  Cert.alu [x,y] (by simp [TState.val, ha]) har hu k

private theorem reg {o d tail x a}
    (ha : s.regs a = some x) (har : 1 = o.arity) (hu : o.unspec [x] = none)
    (k : Cert e (fun _ => False) (s.set d (o.apply [x])).adv tail tr) :
    Cert e (fun _ => False) s ((none, .alu o d [.reg a]) :: tail) tr :=
  Cert.alu [x] (by simp [TState.val, ha]) har hu k

private theorem selFlag {d tail x a} (ha : s.regs a = some x)
    (k : Cert e (fun _ => False) (s.set d (sel 1 0 x)).adv tail tr) :
    Cert e (fun _ => False) s ((none, .alu .selp d [.imm 1, .imm 0, .reg a]) :: tail) tr :=
  Cert.alu [1,0,x] (by simp [TState.val, ha]) rfl rfl k

private abbrev At (e : E) (s : S) (pc : Nat) (p : Nat) (z : Int) :=
  Cert e (fun _ => False) s (sampleGUpdateBody.drop pc) (result p z)

private theorem stores {z x : Int} {p : Nat} (hz : z.natAbs < B)
    (hs : z ≠ 0 → sign x = sign z) (r0 : s.regs 0 = some p)
    (r22 : s.regs 22 = some 0) (r27 : s.regs 27 = some (sign x))
    (r29 : s.regs 29 = some z.natAbs) (r32 : s.regs 32 = some 0) :
    At e s 51 p z := by
  refine reg r0 rfl rfl ?_
  refine rr r22 r29 rfl rfl ?_
  refine Cert.alu _ rfl rfl rfl ?_
  refine ri r27 rfl rfl ?_
  refine Cert.alu _ rfl rfl rfl ?_
  refine Cert.store z.natAbs rfl r29 ?_
  refine Cert.alu _ rfl rfl rfl ?_
  refine Cert.store (sign z) rfl (congrArg some (clean hz hs)) ?_
  refine reg r32 rfl rfl ?_
  refine Cert.store 0 rfl rfl ?_
  exact Cert.stop rfl

private theorem combine {x y : Int} {p : Nat} (code : e.code = sampleGUpdateBody)
    (hx : x.natAbs < B) (hy : y.natAbs < B) (hz : (x+y).natAbs < B)
    (r0 : s.regs 0 = some p) (r5 : s.regs 5 = some x.natAbs)
    (r8 : s.regs 8 = some (sign x)) (r16 : s.regs 16 = some y.natAbs)
    (r21 : s.regs 21 = some 0) (r22 : s.regs 22 = some 0)
    (r27 : s.regs 27 = some (sign y)) : At e s 28 p (x+y) := by
  refine rr r8 r27 rfl rfl ?_
  have flag := eqSigns x y
  split at flag
  · rename_i he
    have magEq : y.natAbs + x.natAbs = (x+y).natAbs := by
      unfold sign at he
      split_ifs at he <;> omega
    have sg : x+y ≠ 0 → sign x = sign (x+y) := by
      unfold sign at *
      split_ifs at * <;> omega
    have sum : add y.natAbs x.natAbs = (x+y).natAbs := by
      change (y.natAbs+x.natAbs)%B = _
      rw [magEq, Nat.mod_eq_of_lt hz]
    have ok : sel 1 0 (por (lt (add y.natAbs x.natAbs) y.natAbs) 0) = 0 := by
      rw [sum, Root.lt_eq hz hy, ite_eq_right (by omega : ¬ (x+y).natAbs < y.natAbs)]
      rfl
    refine Cert.take (congrArg some flag) ?_
    rw [code]
    refine rr r16 r5 rfl rfl ?_
    refine rr rfl r16 rfl rfl ?_
    refine rr rfl r21 rfl rfl ?_
    refine Cert.alu _ rfl rfl rfl ?_
    refine reg r8 rfl rfl ?_
    refine Cert.goto ?_
    rw [code]
    exact stores hz sg r0 r22 rfl (congrArg some sum) (congrArg some ok)
  · rename_i he
    refine Cert.skip (congrArg some flag) ?_
    refine Cert.goto ?_
    rw [code]
    refine selFlag r21 ?_
    refine rr r16 r5 rfl rfl ?_
    have size := Root.gt_eq hy hx
    split at size
    · rename_i h
      have sg : x+y ≠ 0 → sign y = sign (x+y) := by
        unfold sign at *
        split_ifs at * <;> omega
      have diff : sub y.natAbs x.natAbs = (x+y).natAbs := by
        rw [minus]
        unfold sign at he
        unfold B at *
        split_ifs at he <;> omega
      refine Cert.take (congrArg some size) ?_
      rw [code]
      refine rr r16 r5 rfl rfl ?_
      exact stores hz sg r0 r22 r27 (congrArg some diff) rfl
    · rename_i h
      have sg : x+y ≠ 0 → sign x = sign (x+y) := by
        unfold sign at *
        split_ifs at * <;> omega
      have diff : sub (add x.natAbs 0) y.natAbs = (x+y).natAbs := by
        rw [minus]
        change ((x.natAbs+0)%B%B + B - y.natAbs%B)%B = _
        unfold sign at he
        unfold B at *
        split_ifs at he <;> omega
      have zero : pand (neq 0 0) (eq64 y.natAbs x.natAbs) = 0 := by
        change (0 &&& eq64 y.natAbs x.natAbs)%2 = 0
        rw [Nat.zero_and]
      refine Cert.skip (congrArg some size) ?_
      refine rr r16 r5 rfl rfl ?_
      refine ri r22 rfl rfl ?_
      refine Cert.alu _ rfl rfl rfl ?_
      refine Cert.skip (congrArg some zero) ?_
      refine Cert.alu _ rfl rfl rfl ?_
      refine rr r5 rfl rfl rfl ?_
      refine rr rfl r16 rfl rfl ?_
      refine reg r22 rfl rfl ?_
      refine reg r8 rfl rfl ?_
      refine Cert.goto ?_
      rw [code]
      exact stores hz sg r0 rfl rfl (congrArg some diff) rfl

end SamplerStep

/-- SampleG's integer lift after drawing the digit a at power w. Both signed
inputs use two's complement. The three outputs are magnitude, sign and bad. -/
theorem sampleg_update (p w : Nat) (h a : Int)
    (hl : -(2^63) ≤ h) (hh : h < 2^63) (al : -(2^63) ≤ a) (ah : a < 2^63)
    (hw : w < B) (hm : a.natAbs*w < B) (hz : (h-a*w).natAbs < B) :
    Refines sampleGUpdateBody (params [p,ofInt 64 h,ofInt 64 a,w] ++ result p (h-a*w)) := by
  obtain ⟨x,sg,_⟩ := SamplerStep.decode hl hh
  obtain ⟨y,ok,dir⟩ := mulInt al ah hw hm
  have hy : (-(a*w)).natAbs < B := by
    rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
    exact hm
  have hx : h.natAbs < B := by unfold B; omega
  rw [sub_eq_add_neg] at hz ⊢
  intro e code entry backed
  refine prefixCert ?_ code entry backed
  iterate 4 refine Cert.load rfl ?_
  iterate 24 refine Cert.alu _ rfl rfl rfl ?_
  exact combine code hx hy hz rfl (congrArg some x) (congrArg some sg)
    (congrArg some y) (congrArg some ok) rfl (congrArg some dir)

#print axioms sampleg_update
end ExpLUT

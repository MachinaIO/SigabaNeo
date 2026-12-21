import ExpLUT.Limbs

namespace ExpLUT
open Lachesis Lachesis.Front

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def signedAddBody : Code := kernel% "../ptx/signed.ptx" "signed_add"
def signedSubBody : Code := kernel% "../ptx/signed.ptx" "signed_sub"
def signedMulBody : Code := kernel% "../ptx/signed.ptx" "signed_mul"

/-- Signed Q64.64 numerator. Input signs are permitted even on zero. -/
def qNumerator (x : Nat) (n : Bool) : Int := if n then -(x : Int) else x

/-- Magnitudes (high word first), signs, then the two input error flags. -/
def qArgs (p a b c d : Nat) (n m e f : Bool) :=
  params [p,a,b,c,d,n.toNat,m.toNat,e.toNat,f.toNat]

def qStores (p h l n e : Nat) : List Access :=
  [output p h, second p l, .write (address p 16) (n % B), .write (address p 24) (e % B)]

/-- High and low words of the truncated magnitude, canonical sign, sticky error.
The error word includes overflow even when the wrapped output is zero. -/
def qOutput (p : Nat) (z : Int) (bad : Bool) : List Access :=
  qStores p (z.natAbs / B) z.natAbs
    (decide (z < 0 ∧ z.natAbs % (B*B) ≠ 0)).toNat
    (bad || decide (B*B ≤ z.natAbs)).toNat

private def pand (x y : Nat) := AluOp.apply (.and 1) [x,y]
private def por (x y : Nat) := AluOp.apply (.or 1) [x,y]
private def pxor (x y : Nat) := AluOp.apply (.xor 1) [x,y]
private def peq (x y : Nat) := AluOp.apply (.setp .eq 64 true) [x,y]
private def pnz (x : Nat) := AluOp.apply (.setp .ne 64 true) [x,0]
private def anyWord (x y : Nat) := pnz (AluOp.apply (.or 64) [x,y])
private def negativeY (c d m : Nat) := pand (anyWord d c) (peq m 0)

private theorem and_flag (x y : Bool) : pand x.toNat y.toNat = (x && y).toNat := by
  cases x <;> cases y <;> rfl
private theorem or_flag (x y : Bool) : por x.toNat y.toNat = (x || y).toNat := by
  cases x <;> cases y <;> rfl
private theorem xor_flag (x y : Bool) : pxor x.toNat y.toNat = (x ^^ y).toNat := by
  cases x <;> cases y <;> rfl
private theorem sel_flag (x : Bool) : sel 1 0 x.toNat = x.toNat := by cases x <;> rfl
private theorem nz_flag (x : Bool) : pnz x.toNat = x.toNat := by cases x <;> rfl
private theorem neq_flag (x : Bool) : peq x.toNat 0 = (!x).toNat := by cases x <;> rfl
private theorem any_flag (x y : Bool) : anyWord y.toNat x.toNat = (x || y).toNat := by
  cases x <;> cases y <;> rfl

private theorem lt_bit {x y : Nat} (hx : x < B) (hy : y < B) :
    lt x y = (decide (x < y)).toNat := by
  simp [lt, AluOp.apply, Cmp.on, Cmp.test, Bool.toNat]
  unfold B at *
  split_ifs <;> omega

private theorem eq_bit {x y : Nat} (hx : x < B) (hy : y < B) :
    peq x y = (decide (x = y)).toNat := by
  simp [peq, AluOp.apply, Cmp.on, Cmp.test, toInt, Bool.toNat]
  unfold B at *
  split_ifs <;> omega

private theorem nz_bit {x : Nat} (hx : x < B) :
    pnz x = (decide (x ≠ 0)).toNat := by
  simp [pnz, AluOp.apply, Cmp.on, Cmp.test, toInt, Bool.toNat]
  unfold B at *
  split_ifs <;> omega

private theorem any_bit {x y : Nat} (hx : x < B) (hy : y < B) :
    anyWord x y = (decide (x ≠ 0 ∨ y ≠ 0)).toNat := by
  have h := Nat.or_lt_two_pow hx hy
  change pnz ((x ||| y) % B) = _
  rw [Nat.mod_eq_of_lt h, nz_bit h]
  simp [Nat.or_eq_zero_iff]

private theorem negative_bit {c d : Nat} (hc : c < B) (hd : d < B) (m : Bool) :
    negativeY c d m.toNat = (decide (mag c d ≠ 0) && !m).toNat := by
  rw [negativeY, any_bit hd hc, neq_flag, and_flag]
  simp only [show (d ≠ 0 ∨ c ≠ 0) = (mag c d ≠ 0) by unfold mag B; exact propext (by omega)]

private def sStores (p h l n err : Nat) :=
  qStores p h l (sel 1 0 (pand (anyWord l h)
    (AluOp.apply (.setp .ne 16 true) [sel 1 0 n,0])))
    (AluOp.apply (.cvt 64 16 false) [sel 1 0 err])

private def overflow (a b c d : Nat) :=
  por (lt (addH a b c d) a)
    (pand (lt (add d b) d) (peq (addH a b c d) a))

private def gtU (x y : Nat) := AluOp.apply (.setp .gt 64 false) [x,y]
private theorem gt_lt (x y : Nat) : gtU y x = lt x y := by
  simp [gtU, lt, AluOp.apply, Cmp.on, Cmp.test]

-- The sum and difference have identical control flow after sign formation.
-- The subtraction kernel uses reversed unsigned comparisons at the two branches.
private def sumTrace (p a b c d n m err eq highCmp lowCmp : Nat) :=
  if pxor n m = 1 then
    if highCmp = 1 ∨ pand eq lowCmp = 1 then
      sStores p (subH c d a b) (sub d b) m err
    else
      sStores p (add (sub a c) (sel (B-1) 0 lowCmp)) (sub b d) n err
  else
    sStores p (addH a b c d) (add d b) n (por err (overflow a b c d))

-- The compiler tests three early branches before the last product carry.
private def yHigh (a b c d : Nat) :=
  add (add (hi a d) (lo c a)) (carry (hi b d) (lo d a))
private def zHigh (a b c d : Nat) :=
  add (add (yHigh a b c d) (hi b c)) (carry (mid a b d) (lo c b))
private def check1 (a b c d : Nat) :=
  por (lt (yHigh a b c d) (lo c a)) (pnz (hi a c))
private def check2 (a b c d : Nat) :=
  por (pand (lt (mid a b d) (hi b d)) (peq (yHigh a b c d) (lo c a)))
    (lt (zHigh a b c d) (yHigh a b c d))
private def check3 (a b c d : Nat) :=
  pand (lt (mulL a b c d) (mid a b d)) (peq (zHigh a b c d) (yHigh a b c d))
private def mulError (a b c d err : Nat) :=
  if err = 1 then 1 else if check1 a b c d = 1 then 1 else
    if check2 a b c d = 1 then 1 else sel 1 0 (check3 a b c d)

private def productTrace (p a b c d n m err : Nat) :=
  let h := zHigh a b c d
  let l := mulL a b c d
  qStores p h l (sel 1 0 (pand (pxor n m) (anyWord h l))) (mulError a b c d err)

private theorem zero_of_lt_two {x : Nat} (h : x < 2) (hn : ¬ x = 1) : x = 0 := by omega

private theorem lt_bool (a c : Nat) : lt a c < 2 := by
  simp only [lt, AluOp.apply]
  split <;> decide

private theorem nz_bool (a : Nat) : pnz a < 2 := by
  simp only [pnz, AluOp.apply]
  split <;> decide

private theorem or_bool (a c : Nat) : por a c < 2 := Nat.mod_lt _ (by decide : 0 < 2^1)
private theorem and_bool (a c : Nat) : pand a c < 2 := Nat.mod_lt _ (by decide : 0 < 2^1)
private theorem xor_bool (a c : Nat) : pxor a c < 2 := Nat.mod_lt _ (by decide : 0 < 2^1)

local macro "qsteps" : tactic => `(tactic| (
  repeat first
    | exact Cert.stop rfl
    | refine Cert.load rfl ?_
    | refine Cert.alu _ rfl rfl rfl ?_
    | refine Cert.store _ rfl rfl ?_))

local macro "sumSteps" cmp:term "," cmpBound:term "," tie:term : tactic => `(tactic| (
  intro env hb he ok
  refine prefixCert ?_ hb he ok
  qsteps
  unfold sumTrace
  split
  · rename_i hn
    refine Cert.take (congrArg some hn) ?_
    rw [hb]
    qsteps
    by_cases ha : $cmp = 1
    · rw [ite_eq_left (Or.inl ha)]
      refine Cert.take (congrArg some ha) ?_
      rw [hb]
      qsteps
    · refine Cert.skip (congrArg some (zero_of_lt_two ($cmpBound) ha)) ?_
      qsteps
      by_cases hl : $tie = 1
      · rw [ite_eq_left (Or.inr hl)]
        refine Cert.take (congrArg some hl) ?_
        rw [hb]
        qsteps
      · rw [ite_eq_right (not_or.mpr ⟨ha,hl⟩)]
        refine Cert.skip (congrArg some (zero_of_lt_two (and_bool _ _) hl)) ?_
        qsteps
        refine Cert.goto ?_
        rw [hb]
        qsteps
  · rename_i hn
    refine Cert.skip (congrArg some (zero_of_lt_two (xor_bool _ _) hn)) (Cert.goto ?_)
    rw [hb]
    qsteps
    refine Cert.goto ?_
    rw [hb]
    qsteps))

private theorem add_execution (p a b c d n m e f : Nat) :
    Refines signedAddBody (params [p,a,b,c,d,n,m,e,f] ++
      sumTrace p a b c d (pnz n) (pnz m) (anyWord f e) (peq a c) (lt a c) (lt b d)) := by
  sumSteps (lt a c), (lt_bool a c), (pand (peq a c) (lt b d))

private theorem gt_bool (a c : Nat) : gtU a c < 2 := by
  rw [gt_lt]
  exact lt_bool _ _

private theorem sub_execution (p a b c d n m e f : Nat) :
    Refines signedSubBody (params [p,a,b,c,d,n,m,e,f] ++
      sumTrace p a b c d (pnz n) (negativeY c d m) (anyWord f e) (peq c a) (gtU c a) (gtU d b)) := by
  sumSteps (gtU c a), (gt_bool c a), (pand (peq c a) (gtU d b))

private theorem mul_execution (p a b c d n m e f : Nat) :
    Refines signedMulBody (params [p,a,b,c,d,n,m,e,f] ++
      productTrace p a b c d (pnz n) (pnz m) (anyWord f e)) := by
  intro env hb he ok
  refine prefixCert ?_ hb he ok
  qsteps
  simp only [productTrace, mulError]
  split
  · rename_i h
    refine Cert.take (congrArg some h) ?_
    rw [hb]
    qsteps
  · rename_i h
    refine Cert.skip (congrArg some (zero_of_lt_two (nz_bool _) h)) ?_
    qsteps
    split
    · rename_i h1
      refine Cert.take (congrArg some h1) ?_
      rw [hb]
      qsteps
    · rename_i h1
      refine Cert.skip (congrArg some (zero_of_lt_two (or_bool _ _) h1)) ?_
      qsteps
      split
      · rename_i h2
        refine Cert.take (congrArg some h2) ?_
        rw [hb]
        qsteps
      · rename_i h2
        refine Cert.skip (congrArg some (zero_of_lt_two (or_bool _ _) h2)) ?_
        qsteps

private theorem out_eq (p h l z : Nat) (n e : Bool)
    (hh : h = z / B % B) (hl : l = z % B) :
    qStores p h l (n && decide (h ≠ 0 ∨ l ≠ 0)).toNat
      (e || decide (B*B ≤ z)).toNat = qOutput p (qNumerator z n) e := by
  have hn : (n && decide (h ≠ 0 ∨ l ≠ 0)) =
      decide (qNumerator z n < 0 ∧ (qNumerator z n).natAbs % (B*B) ≠ 0) := by
    cases n <;> simp [qNumerator]
    apply Bool.eq_iff_iff.mpr
    simp
    unfold B at *
    omega
  rw [hn]
  have ha : (qNumerator z n).natAbs = z := by cases n <;> simp [qNumerator]
  simp only [qOutput, ha, qStores, output, second, hh, hl, Nat.mod_mod]

private theorem signed_stores (p h l z : Nat) (n err e : Bool)
    (hh : h = z / B % B) (hl : l = z % B) (he : err = (e || decide (B*B ≤ z))) :
    sStores p h l n.toNat err.toNat = qOutput p (qNumerator z n) e := by
  have bh : h < B := hh ▸ Nat.mod_lt _ (by decide : 0 < B)
  have bl : l < B := hl ▸ Nat.mod_lt _ (by decide : 0 < B)
  have hn : AluOp.apply (.setp .ne 16 true) [sel 1 0 n.toNat,0] = n.toNat := by
    cases n <;> rfl
  have hc : AluOp.apply (.cvt 64 16 false) [sel 1 0 err.toNat] = err.toNat := by
    cases err <;> rfl
  rw [sStores, hn, hc, he, any_bit bl bh, and_flag, sel_flag, Bool.and_comm]
  simp only [or_comm (a := l ≠ 0)]
  exact out_eq p h l z n e hh hl

private theorem add_words {a b c d : Nat} (ha : a < B) (hb : b < B) (hc : c < B)
    (hd : d < B) :
    addH a b c d = (mag a b + mag c d) / B % B ∧
    add d b = (mag a b + mag c d) % B ∧
    overflow a b c d = (decide (B*B ≤ mag a b + mag c d)).toNat := by
  have hh : addH a b c d = (mag a b + mag c d) / B % B := by
    rw [addH, carry_eq hd hb]
    simp only [add, AluOp.apply, mag, B]
    omega
  have hl : add d b = (mag a b + mag c d) % B := by
    simp only [add, AluOp.apply, mag, B]
    omega
  refine ⟨hh,hl,?_⟩
  have hh' : addH a b c d < B := Nat.mod_lt _ (by decide : 0 < B)
  have hl' : add d b < B := Nat.mod_lt _ (by decide : 0 < B)
  rw [overflow, lt_bit hh' ha, eq_bit hh' ha, lt_bit hl' hd, and_flag, or_flag]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  unfold mag B at *
  omega

private theorem sub_words {a b c d : Nat} (ha : a < B) (hb : b < B) (hc : c < B)
    (hd : d < B) (h : mag c d ≤ mag a b) :
    subH a b c d = (mag a b - mag c d) / B % B ∧
    sub b d = (mag a b - mag c d) % B ∧ mag a b - mag c d < B*B := by
  rw [subH, select, minus, minus]
  simp only [add, AluOp.apply, mag, B] at *
  split <;> omega

private theorem sum_contract {a b c d : Nat} (ha : a < B) (hb : b < B) (hc : c < B)
    (hd : d < B) (p : Nat) (n m e : Bool) :
    sumTrace p a b c d n.toNat m.toNat e.toNat (peq a c) (lt a c) (lt b d) =
      qOutput p (qNumerator (mag a b) n + qNumerator (mag c d) m) e := by
  have cmp : (lt a c = 1 ∨ pand (peq a c) (lt b d) = 1) ↔ mag a b < mag c d := by
    rw [lt_bit ha hc, eq_bit ha hc, lt_bit hb hd, and_flag]
    simp [mag, Bool.toNat]
    unfold B at *
    omega
  simp only [sumTrace, xor_flag, cmp]
  split
  · rename_i hn
    split
    · rename_i hl
      obtain ⟨h,l,fit⟩ := sub_words hc hd ha hb hl.le
      have hz : qNumerator (mag a b) n + qNumerator (mag c d) m =
          qNumerator (mag c d - mag a b) m := by
        cases n <;> cases m <;> simp [qNumerator] at * <;> omega
      rw [hz]
      exact signed_stores _ _ _ _ _ _ _ h l (by simp [fit])
    · rename_i hl
      obtain ⟨h,l,fit⟩ := sub_words ha hb hc hd (le_of_not_gt hl)
      have hz : qNumerator (mag a b) n + qNumerator (mag c d) m =
          qNumerator (mag a b - mag c d) n := by
        cases n <;> cases m <;> simp [qNumerator] at * <;> omega
      rw [hz]
      exact signed_stores _ _ _ _ _ _ _ h l (by simp [fit])
  · rename_i hn
    obtain ⟨h,l,ov⟩ := add_words ha hb hc hd
    have hz : qNumerator (mag a b) n + qNumerator (mag c d) m =
        qNumerator (mag a b + mag c d) n := by
      cases n <;> cases m <;> simp [qNumerator] at *
      omega
    rw [hz, ov, or_flag]
    exact signed_stores _ _ _ _ _ _ _ h l rfl

theorem signed_add (p a b c d : Nat) (n m e f : Bool)
    (ha : a < B) (hb : b < B) (hc : c < B) (hd : d < B) :
    Refines signedAddBody (qArgs p a b c d n m e f ++
      qOutput p (qNumerator (mag a b) n + qNumerator (mag c d) m) (e || f)) := by
  have h := add_execution p a b c d n.toNat m.toNat e.toNat f.toNat
  rw [nz_flag, nz_flag, any_flag, sum_contract ha hb hc hd] at h
  exact h

theorem signed_sub (p a b c d : Nat) (n m e f : Bool)
    (ha : a < B) (hb : b < B) (hc : c < B) (hd : d < B) :
    Refines signedSubBody (qArgs p a b c d n m e f ++
      qOutput p (qNumerator (mag a b) n - qNumerator (mag c d) m) (e || f)) := by
  have h := sub_execution p a b c d n.toNat m.toNat e.toNat f.toNat
  have heq : peq c a = peq a c := by
    rw [eq_bit hc ha, eq_bit ha hc]
    simp only [eq_comm (a := c)]
  have hy : qNumerator (mag c d) (decide (mag c d ≠ 0) && !m) =
      -qNumerator (mag c d) m := by
    cases m <;> simp [qNumerator]
  rw [nz_flag, negative_bit hc hd, any_flag, heq, gt_lt, gt_lt,
    sum_contract ha hb hc hd, hy, ← sub_eq_add_neg] at h
  exact h

#print axioms signed_add
#print axioms signed_sub

private theorem or_chain (e x y z : Bool) :
    (if e.toNat = 1 then 1 else if x.toNat = 1 then 1 else
      if y.toNat = 1 then 1 else sel 1 0 z.toNat) =
    (e || (x || y || z)).toNat := by
  cases e <;> cases x <;> cases y <;> cases z <;> rfl

private theorem product_error {a b c d : Nat} (ha : a < B) (hb : b < B) (hc : c < B)
    (hd : d < B) (e : Bool) :
    mulError a b c d e.toNat =
      (e || decide (hi a c ≠ 0 ∨
        mag (yHigh a b c d) (mid a b d) < mag (lo c a) (hi b d) ∨
        mag (zHigh a b c d) (mulL a b c d) < mag (yHigh a b c d) (mid a b d))).toNat := by
  have hh : hi a c < B := by
    rw [high ha hc]
    exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (Nat.mul_lt_mul_of_lt_of_lt ha hc)
  have xh : lo c a < B := Nat.mod_lt _ (by decide : 0 < B)
  have xl : hi b d < B := by
    rw [high hb hd]
    exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (Nat.mul_lt_mul_of_lt_of_lt hb hd)
  have yh : yHigh a b c d < B := Nat.mod_lt _ (by decide : 0 < B)
  have yl : mid a b d < B := Nat.mod_lt _ (by decide : 0 < B)
  have zh : zHigh a b c d < B := Nat.mod_lt _ (by decide : 0 < B)
  have zl : mulL a b c d < B := Nat.mod_lt _ (by decide : 0 < B)
  rw [mulError, check1, check2, check3, lt_bit yh xh, nz_bit hh, lt_bit yl xl,
    eq_bit yh xh, lt_bit zh yh, lt_bit zl yl, eq_bit zh yh, and_flag, and_flag,
    or_flag, or_flag, or_chain]
  congr 2
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  unfold mag B at *
  omega

-- The two partial additions wrap modulo B². Either wrap or a nonzero
-- top product word is exactly overflow of the scaled unsigned product.
private theorem product_words {a b c d : Nat} (ha : a < B) (hb : b < B) (hc : c < B)
    (hd : d < B) (e : Bool) :
    zHigh a b c d = mag a b * mag c d / B / B % B ∧
    mulL a b c d = mag a b * mag c d / B % B ∧
    mulError a b c d e.toNat = (e || decide (B*B ≤ mag a b * mag c d / B)).toNat := by
  have mul : mag a b * mag c d / B = a*c*B + b*d/B + a*d + b*c := by
    rw [show mag a b * mag c d = b*d + B*(a*c*B + a*d + b*c) by unfold mag; ring,
      Nat.add_mul_div_left _ _ (by decide)]
    omega
  have xl : hi b d < B := by
    rw [high hb hd]
    exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (Nat.mul_lt_mul_of_lt_of_lt hb hd)
  have yl : mid a b d < B := Nat.mod_lt _ (by decide : 0 < B)
  have yh : yHigh a b c d < B := Nat.mod_lt _ (by decide : 0 < B)
  have zh : zHigh a b c d < B := Nat.mod_lt _ (by decide : 0 < B)
  have zl : mulL a b c d < B := Nat.mod_lt _ (by decide : 0 < B)
  have y : mag (yHigh a b c d) (mid a b d) =
      (mag (lo c a) (hi b d) + a*d) % (B*B) := by
    rw [yHigh, carry_eq xl (show lo d a < B from Nat.mod_lt _ (by decide : 0 < B)),
      mid, high ha hd, high hb hd]
    simp only [lo, add, AluOp.apply, mag, B, Nat.mul_comm d a]
    omega
  have z : mag (zHigh a b c d) (mulL a b c d) =
      (mag (yHigh a b c d) (mid a b d) + b*c) % (B*B) := by
    rw [zHigh, carry_eq yl (show lo c b < B from Nat.mod_lt _ (by decide : 0 < B)),
      mulL, high hb hc]
    simp only [lo, add, AluOp.apply, mag, B, Nat.mul_comm c b]
    omega
  have x : mag (lo c a) (hi b d) = (a*c%B)*B + b*d/B := by
    rw [mag, high hb hd]
    simp only [lo, AluOp.apply, Nat.mul_comm c a, B]
  have h1 := Nat.mul_lt_mul_of_lt_of_lt ha hd
  have h2 := Nat.mul_lt_mul_of_lt_of_lt hb hc
  rw [product_error ha hb hc hd, high ha hc, mul]
  have err : (a*c/B ≠ 0 ∨
      mag (yHigh a b c d) (mid a b d) < mag (lo c a) (hi b d) ∨
      mag (zHigh a b c d) (mulL a b c d) < mag (yHigh a b c d) (mid a b d)) ↔
      B*B ≤ a*c*B + b*d/B + a*d + b*c := by
    rw [high hb hd] at xl
    unfold B at *
    omega
  simp only [err, and_true]
  unfold mag B at *
  constructor <;> omega

private theorem product_value (a b : Nat) (n m : Bool) :
    (qNumerator a n * qNumerator b m).tdiv (B : Int) = qNumerator (a*b/B) (n ^^ m) := by
  have h : (0 : Int) ≤ (a : Int) * b :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  cases n <;> cases m <;> simp [qNumerator, Int.neg_tdiv] <;>
    rw [Int.tdiv_eq_ediv] <;> simp [h]

theorem signed_mul (p a b c d : Nat) (n m e f : Bool)
    (ha : a < B) (hb : b < B) (hc : c < B) (hd : d < B) :
    Refines signedMulBody (qArgs p a b c d n m e f ++
      qOutput p ((qNumerator (mag a b) n * qNumerator (mag c d) m).tdiv (B : Int)) (e || f)) := by
  have h := mul_execution p a b c d n.toNat m.toNat e.toNat f.toNat
  obtain ⟨hh,hl,he⟩ := product_words ha hb hc hd (e || f)
  have zh : zHigh a b c d < B := Nat.mod_lt _ (by decide : 0 < B)
  have zl : mulL a b c d < B := Nat.mod_lt _ (by decide : 0 < B)
  simp only [productTrace, nz_flag, any_flag, any_bit zh zl, xor_flag, and_flag, sel_flag,
    he, out_eq p _ _ _ (n ^^ m) (e || f) hh hl] at h
  rw [product_value]
  exact h

#print axioms signed_mul
end ExpLUT

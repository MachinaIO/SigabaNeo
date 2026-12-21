import PE.ExpLUT.Practical.CircuitCDTWord

open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.CDT
open Net
noncomputable section
set_option maxHeartbeats 2000000
variable (A : Params)

def off (i v : ℕ) := 2^shift A * (i/2) + v % 2^shift A
def coord (i o : ℕ) : ℤ := if i % 2 = 0 then base A - o else base A + 1 + o

/-- Exact block formula at k = 64. -/
def attempt (u v w : ℕ) : Option ℤ :=
  let i := findBin A u
  let d : ℤ := i / 2 * ((2^shift A : ℕ) : ℤ) + ((v % 2^shift A : ℕ) : ℤ)
  let z := if i % 2 = 0 then base A - d else base A + 1 + d
  if shift A = 0 ∨ bin A i * w / U < weight A z then some z else none

def frac := (A.center % (U:ℤ)).toNat
def bias (i : ℕ) := if i.testBit 0 then U - frac A else frac A
def scale (i o : ℕ) := (2^64*o + bias A i) * inv A / 2^64
def label (i o : ℕ) := 2^1 * o + (if i.testBit 0 then 3 else 2)
def decode (l : ℕ) : Option ℤ :=
  if l = 0 then none else some (coord A l (l/2-1))
def raw (u v w : ℕ) :=
  let j := findBin A u
  let i := j.toNat
  let o := off A i v
  let ok := decide (shift A = 0) || decide (bin A j * w / 2^64 < mass A (scale A i o))
  if ok then label i o else 0

theorem frac_le : frac A ≤ U := by
  have h := Int.emod_lt_of_pos A.center (by unfold U; decide : (0 : ℤ) < U)
  unfold frac
  omega
theorem bias_le (i : ℕ) : bias A i ≤ U := by
  unfold bias
  split
  · exact Nat.sub_le _ _
  · exact frac_le A

theorem scale_eq (i o : ℕ) : mass A (scale A i o) = weight A (coord A i o) := by
  have r : (frac A : ℤ) = A.center % U :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by unfold U; decide))
  have e : base A * U + (frac A : ℤ) = A.center := by
    rw [r,base,Int.ediv_mul_add_emod]
  have h : (coord A i o * U - A.center).natAbs = 2^64*o + bias A i := by
    rcases Nat.mod_two_eq_zero_or_one i with hi|hi
    · have q : coord A i o * U - A.center = -((U:ℤ)*o + frac A) := by
        simp only [coord, hi, ite_true]
        linear_combination e
      rw [q,Int.natAbs_neg]
      change ((U:ℤ)*o + frac A).natAbs = U*o + bias A i
      simp only [bias,Nat.testBit_zero,hi,show decide (0=1) = false by decide,Bool.false_eq_true,
        ite_false, ← Int.natCast_mul, ← Int.natCast_add,Int.natAbs_natCast]
    · have q : coord A i o * U - A.center = ((U*o + (U-frac A) : ℕ) : ℤ) := by
        rw [Int.natCast_add,Int.natCast_mul,Int.natCast_sub (frac_le A)]
        simp [coord,hi]
        linear_combination e
      rw [q,Int.natAbs_natCast]
      simp [bias,hi,Nat.testBit_zero,U]
  rw [weight,h]
  rfl

theorem decode_label (i o : ℕ) : decode A (label i o) = some (coord A i o) := by
  rcases Nat.mod_two_eq_zero_or_one i with hi|hi <;>
    simp only [decode,label,Nat.testBit_zero,hi,pow_one,coord] <;>
    simp; omega

theorem raw_eq (u v w : ℕ) : decode A (raw A u v w) = attempt A u v w := by
  let j := findBin A u
  have hj : (j.toNat : ℤ) = j := Int.toNat_of_nonneg (index_le A u).1
  have eo : (off A j.toNat v : ℤ) =
      j / 2 * ((2^shift A : ℕ) : ℤ) + ((v % 2^shift A : ℕ) : ℤ) := by
    rw [off,mul_comm,Int.natCast_add,Int.natCast_mul,Int.natCast_ediv,hj]
    rfl
  have ec : coord A j.toNat (off A j.toNat v) =
      (if j % 2 = 0 then base A - (off A j.toNat v : ℤ)
      else base A + 1 + (off A j.toNat v : ℤ)) := by
    unfold coord
    split_ifs <;> first | rfl | omega
  unfold raw attempt
  dsimp only
  rw [scale_eq,← eo,← ec]
  unfold j
  simp only [U, Bool.or_eq_true,decide_eq_true_eq]
  split
  · rename_i h
    rw [decode_label]
    symm
    apply ite_eq_left
    exact h
  · rename_i h
    symm
    apply ite_eq_right
    exact h

def width := shift A + 10
def bits := width A + 3
def tBits := width A + 65 + 129
theorem off_lt (i v : ℕ) (hi : i ≤ 193) : off A i v < 2^width A := by
  have h := Nat.mod_lt v (by positivity : 0 < 2^shift A)
  have e := Nat.mul_le_mul_left (2^shift A) (show i/2 ≤ 96 by omega)
  unfold off width
  rw [pow_add]
  omega
theorem label_lt (i o : ℕ) (h : o < 2^width A) : label i o < 2^bits A := by
  unfold label bits
  rw [pow_add]
  split <;> omega
theorem raw_lt (u v w : ℕ) : raw A u v w < 2^bits A := by
  have := index_le A u
  unfold raw
  dsimp only
  split
  · exact label_lt A _ _ (off_lt A _ _ (by omega))
  · positivity

variable {S : Type} {G : Ctx S} {i o u v w : S → ℕ}

def scaleCost := 65*3 + (width A + 65)*5 + (width A+65)*(tBits A * 8)

theorem scale_net (ki : Word G i) (ko : Word G o) (ho : Fits o (width A)) :
    ∃ H, Plan G H (scaleCost A) ∧ Word H (fun t => scale A (i t) (o t)) ∧
      Fits (fun t => scale A (i t) (o t)) (tBits A) := by
  have hp : U < 2^65 := by unfold U; decide
  obtain ⟨_,p,b⟩ := mux (ki 0) (wc (U-frac A)) (wc (frac A)) (n := 65)
    (fun _ => (Nat.sub_le _ _).trans_lt hp) (fun _ => (frac_le A).trans_lt hp)
  have h : Fits (fun t => 2^64*o t + bias A (i t)) (width A+65) := by
    intro t
    rw [pow_add]
    have h1 := Nat.mul_le_mul_left (2^64) (ho t)
    have h2 := bias_le A (i t)
    unfold U at h2
    dsimp
    omega
  obtain ⟨_,r,d⟩ := Net.add ((ko.shl 64).up p) b h
  have hv : Fits (fun _ : S => inv A) 129 :=
    fun _ => (Nat.div_le_self _ _).trans_lt (by unfold U; decide)
  obtain ⟨_,s,e⟩ := Net.mul d (wc _) h hv
  exact ⟨_,(p.seq r).seq s,e.shr 64, fun t => (Nat.div_le_self _ _).trans_lt (h.mul hv t)⟩

def weightCost := scaleCost A + massCost (tBits A)
def acceptCost := 64*(128*8) + 128*4 + 1
def attemptCost := tableCost + width A*5 + weightCost A + acceptCost +
  2*3 + bits A*5 + bits A*3

theorem attempt_net (ku : Word G u) (kv : Word G v) (kw : Word G w)
    (hu : Fits u 64) (hw : Fits w 64) :
    ∃ H, Plan G H (attemptCost A) ∧ Word H (fun t => raw A (u t) (v t) (w t)) := by
  let j := fun t => findBin A (u t)
  let i := fun t => (j t).toNat
  let o := fun t => off A (i t) (v t)
  obtain ⟨_,p,kj,kb⟩ := lookup_net A ku hu
  have ho : Fits o (width A) := fun t => off_lt A _ _ (by
    have := index_le A (u t)
    unfold i j
    omega)
  obtain ⟨_,q,ko⟩ := Net.add ((kj.shr 1).shl (shift A)) ((kv.low (shift A)).up p) ho
  obtain ⟨_,r,kt,ht⟩ := scale_net A (kj.up q) ko ho
  obtain ⟨_,s,km⟩ := mass_net A kt ht (by unfold tBits; omega)
  have hb : Fits (fun t => bin A (j t)) 64 := fun _ => bin_lt A _
  obtain ⟨_,a,ka⟩ := Net.mul (kb.up ((q.seq r).seq s)) (kw.up (((p.seq q).seq r).seq s)) hb hw
  have ha : Fits (fun t => bin A (j t) * w t / 2^64) 128 :=
    fun t => (Nat.div_le_self _ _).trans_lt (hb.mul hw t)
  obtain ⟨_,b,kc⟩ := less (ka.shr 64) (km.up a) ha
    (fun _ => (mass_lt A _).trans_le (by unfold U; decide))
  obtain ⟨_,c,kd⟩ := gate (Net.kc (decide (shift A = 0))) kc (· || ·)
  have rest := ((((q.seq r).seq s).seq a).seq b).seq c
  obtain ⟨_,d,low⟩ := mux ((kj 0).up rest) (wc 3) (wc 2) (n := 2)
    (fun _ => by decide) (fun _ => by decide)
  have hl : Fits (fun t => label (i t) (o t)) (bits A) := fun t => label_lt A _ _ (ho t)
  obtain ⟨_,e,kl⟩ := Net.add (((ko.shl 1).up ((((r.seq s).seq a).seq b).seq c)).up d) low hl
  obtain ⟨_,f,kf⟩ := mux (kd.up (d.seq e)) kl (wc 0) hl (fun _ => by positivity)
  refine ⟨_,((((p.seq rest).seq d).seq e).seq f).weaken ?_,kf⟩
  unfold attemptCost weightCost acceptCost
  omega

end
end ExpLUTSaved.CDT

namespace ExpLUTSaved.CDT
open Net
noncomputable section
set_option maxHeartbeats 1500000

def msb : ℕ → ℕ → List Bool
  | 0,_ => []
  | n+1,v => msb n (v/2) ++ [decide (v%2 = 1)]
theorem length_msb (n x : ℕ) : (msb n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [msb,ih]

theorem value_msb (n x : ℕ) (hx : x < 2^n) : Secret.value 0 (msb n x) = x := by
  induction n generalizing x with
  | zero => change 0 = x; simp only [pow_zero] at hx; omega
  | succ n ih =>
    rw [msb,Secret.value,List.foldl_append]
    change 2*Secret.value 0 (msb n (x/2)) + (decide (x%2 = 1)).toNat = x
    rw [ih _ (by rw [Nat.div_lt_iff_lt_mul (by decide)]; simpa [pow_succ] using hx)]
    rcases Nat.mod_two_eq_zero_or_one x with h|h <;> simp [h] <;> omega

theorem msb_value (bs : List Bool) : msb bs.length (Secret.value 0 bs) = bs := by
  induction bs using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    simp only [List.length_append,List.length_singleton,msb,Secret.value,List.foldl_append,
      List.foldl_cons,List.foldl_nil]
    have e (a : ℕ) : (2*a+b.toNat)/2 = a ∧ decide ((2*a+b.toNat)%2=1) = b := by
      cases b <;> simp; omega
    rw [(e _).1,(e _).2]
    exact congrArg (· ++ [b]) ih

abbrev Coins := Fin (2^64) × Fin (2^64) × Fin (2^64)
def triple (u : Coins) := msb 64 u.1.val ++ (msb 64 u.2.1.val ++ msb 64 u.2.2.val)
def words (c : List Bool) : ℕ × ℕ × ℕ :=
  (Secret.value 0 (c.take 64),Secret.value 0 ((c.drop 64).take 64),Secret.value 0 (c.drop 128))
theorem split_triple (u : Coins) : words (triple u) = (u.1.val,u.2.1.val,u.2.2.val) := by
  unfold words triple
  rw [show 128 = 64+64 by decide,← List.drop_drop,List.take_left' (length_msb _ _),
    List.drop_left' (length_msb _ _),List.take_left' (length_msb _ _),
    List.drop_left' (length_msb _ _),value_msb _ _ u.1.isLt,value_msb _ _ u.2.1.isLt,
    value_msb _ _ u.2.2.isLt]

theorem inv_triple (c : List Bool) (hc : c.length = 192) :
    let u := Function.invFun triple c
    (u.1.val,u.2.1.val,u.2.2.val) = words c := by
  have aux (l : List Bool) (hl : l.length = 64) : ∃ v : Fin (2^64), msb 64 v.val = l := by
    have h := read_lt 0 64 l (by omega)
    unfold Net.read FinitePE.slot at h
    rw [List.drop_zero,List.take_of_length_le hl.le] at h
    exact ⟨⟨_,h⟩, by simpa only [hl] using msb_value l⟩
  obtain ⟨u,hu⟩ := aux (c.take 64) (by simp [hc])
  obtain ⟨v,hv⟩ := aux ((c.drop 64).take 64) (by simp [hc])
  obtain ⟨w,hw⟩ := aux ((c.drop 64).drop 64) (by simp [hc])
  have he : ∃ t, triple t = c := ⟨(u,v,w),by
    change msb 64 u.val ++ (msb 64 v.val ++ msb 64 w.val) = c
    rw [hu,hv,hw,List.take_append_drop,List.take_append_drop]⟩
  exact (split_triple _).symm.trans (congrArg words (Function.invFun_eq he))

variable (A : Params)
def one (c : List Bool) :=
  let u := Function.invFun triple c
  attempt A u.1.val u.2.1.val u.2.2.val

def retries : ℕ → List Bool → Option ℤ
  | 0,_ => none
  | r+1,c =>
    match one A (c.take 192) with
    | none => retries r (c.drop 192)
    | some z => some z

def db := 192*128
def gaussian (c : List Bool) (start : ℕ) : Option ℤ :=
  if 0 < total A then retries A 128 (FinitePE.slot c start db) else none

def headCode (c : List Bool) (i : ℕ) :=
  raw A (Net.read i 64 c) (Net.read (i+64) 64 c) (Net.read (i+128) 64 c)

theorem head_eq (c : List Bool) (i : ℕ) (hi : i+192 ≤ c.length) :
    decode A (headCode A c i) = one A (FinitePE.slot c i 192) := by
  let b := FinitePE.slot c i 192
  have he := inv_triple b (by simp only [b,FinitePE.slot,List.length_take,List.length_drop]; omega)
  have e : (Net.read i 64 c, Net.read (i+64) 64 c, Net.read (i+128) 64 c) =
      words b := by
    simp only [words,b,Net.read,FinitePE.slot,List.drop_take,List.take_take,List.drop_drop]
    rfl
  have en := e.trans he.symm
  have h1 := congrArg Prod.fst en
  have h2 := congrArg (Prod.fst ∘ Prod.snd) en
  have h3 := congrArg (Prod.snd ∘ Prod.snd) en
  dsimp only [Function.comp_apply] at h1 h2 h3
  rw [headCode,raw_eq,h1,h2,h3]
  rfl

def batch : ℕ → ℕ → List Bool → ℕ
  | 0,_,_ => 0
  | r+1,i,c => if 0 < headCode A c i then headCode A c i else batch r (i+192) c

theorem decode_zero (k : ℕ) : decode A k = none ↔ k = 0 := by
  unfold decode
  split <;> simp_all

theorem batch_eq (r i : ℕ) (c : List Bool) (hi : i+192*r ≤ c.length) :
    decode A (batch A r i c) = retries A r (FinitePE.slot c i (192*r)) := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    rw [Nat.mul_succ] at hi
    have e : (FinitePE.slot c i (192*(r+1))).take 192 = FinitePE.slot c i 192 := by
      rw [FinitePE.slot, List.take_take, Nat.mul_succ,min_eq_left (by omega)]; rfl
    have d : (FinitePE.slot c i (192*(r+1))).drop 192 = FinitePE.slot c (i+192) (192*r) := by
      rw [FinitePE.slot,List.drop_take,List.drop_drop,Nat.mul_succ,Nat.add_sub_cancel]; rfl
    rw [batch,retries,e,d,← head_eq A c i (by omega)]
    split
    · rename_i h
      cases eq : decode A (headCode A c i) with
      | none => exact False.elim ((Nat.ne_of_gt h) ((decode_zero _ _).mp eq))
      | some z => rfl
    · rename_i h
      rw [(decode_zero _ _).mpr (by omega : headCode A c i = 0)]
      exact ih _ (by omega)

theorem batch_lt (r i : ℕ) (c : List Bool) : batch A r i c < 2^bits A := by
  induction r generalizing i with
  | zero => rw [batch]; positivity
  | succ r ih =>
    rw [batch]
    split
    · exact raw_lt A _ _ _
    · exact ih _

def batchCost (r : ℕ) := r * (attemptCost A + bits A * 4 + bits A * 3)

theorem batch_net {m : ℕ} {G : Ctx (Tape m)} (h : src m ⊆ G)
    (r i : ℕ) (hi : i+192*r ≤ m) :
    ∃ H, Plan G H (batchCost A r) ∧ Word H (fun t => batch A r i t.val) := by
  induction r generalizing G i with
  | zero => exact ⟨_,Plan.nil.weaken (Nat.zero_le _),wc 0⟩
  | succ r ih =>
    rw [Nat.mul_succ] at hi
    have kw (j : ℕ) (hj : j+64 ≤ m) : Word G (fun t => Net.read j 64 t.val) :=
      fun k => (read_word j 64 hj k).inc h
    have hw (j : ℕ) (hj : j+64 ≤ m) : Fits (fun t : Tape m => Net.read j 64 t.val) 64 :=
      fun t => read_lt _ _ _ (by rw [t.property]; exact hj)
    obtain ⟨_,p,x⟩ := attempt_net A (kw i (by omega)) (kw (i+64) (by omega))
      (kw (i+128) (by omega)) (hw i (by omega)) (hw _ (by omega))
    obtain ⟨_,q,y⟩ := ih (h.trans p.sub) (i+192) (by omega)
    have hx : Fits (fun t : Tape m => headCode A t.val i) (bits A) :=
      fun _ => raw_lt A _ _ _
    obtain ⟨_,s,v⟩ := less (wc 0) (x.up q) (fun _ => by positivity) hx
    obtain ⟨_,d,z⟩ := mux v ((x.up q).up s) (y.up s) hx (fun _ => batch_lt A _ _ _)
    refine ⟨_,(((p.seq q).seq s).seq d).weaken (by unfold batchCost; rw [Nat.succ_mul]; omega),?_⟩
    convert z using 1
    funext t
    rw [batch]
    split <;> rename_i e
    · symm; apply ite_eq_left; exact decide_eq_true e
    · symm; apply ite_eq_right; exact fun he => e (of_decide_eq_true he)

end
end ExpLUTSaved.CDT

import SigabaNeoStd.GPU.PTX.Block.Fields
import SigabaNeoStd.GPU.PTX.Grid.Path
import SigabaNeoStd.GPU.PTX.Sym

namespace PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-! Operand and ALU lemmas for full-barrier kernels. The expressions
below retain the widths and signedness of the decoded instructions. -/

variable {T : Type} {P : Machine T} {t : T} {s : Thread}
  {pc : ℕ} {ρ : SymRegs}

def src (ρ : SymRegs) : Src ℕ → Option UInt64
  | .shared n => if n < 2^64 then some (UInt64.ofNat n) else none
  | .disp r 32 (.ofNat k) => (look ρ r).map fun x => low32 (off x k)
  | .disp r 32 (.negSucc k) =>
      if k+1 < 2^64 then (look ρ r).map fun x => low32 (x - UInt64.ofNat (k+1)) else none
  | .disp r 64 (.negSucc k) =>
      if k+1 < 2^64 then (look ρ r).map fun x => x - UInt64.ofNat (k+1) else none
  | a => symSrc ρ a

theorem src_ok (h : Abs s pc ρ) (hw : (P.env t).window = 0)
    {a : Src ℕ} {x : UInt64} (ha : src ρ a = some x) :
    s.val (P.env t) a = some x.toNat := by
  unfold src at ha
  split at ha
  · rename_i n
    split at ha
    · rename_i hn
      cases ha
      simp only [TState.val, hw, Nat.zero_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn]
    · cases ha
  · rename_i r k
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp ha
    rw [tstate_val_disp, h.2.2 _ _ hy, low32_toNat, off_eq, UInt64.toNat_add, UInt64.toNat_ofNat',
      Nat.add_mod_mod, Nat.mod_mod_of_dvd _ (by decide)]
    change some (ofInt 32 ((y.toNat : ℤ) + (k : ℤ))) = _
    unfold ofInt
    rw [← Int.natCast_add, show (2:ℤ)^32 = ((2^32 : ℕ) : ℤ) by norm_num,
      ← Int.natCast_mod,Int.toNat_natCast]
  · rename_i r k
    split at ha
    · rename_i hk
      obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp ha
      rw [tstate_val_disp,h.2.2 _ _ hy]
      change some (ofInt 32 ((y.toNat : ℤ) + Int.negSucc k)) = _
      rw [low32_toNat,← ofInt_sub_u64,UInt64.toNat_ofNat',Nat.mod_eq_of_lt hk]
      have eq : (y.toNat : ℤ) + Int.negSucc k = (y.toNat : ℤ) - ↑(k+1 : ℕ) := by omega
      rw [eq]
      unfold ofInt
      norm_num
      omega
    · cases ha
  · rename_i r k
    split at ha
    · rename_i hk
      obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp ha
      rw [tstate_val_disp,h.2.2 _ _ hy]
      change some (ofInt 64 ((y.toNat : ℤ) + Int.negSucc k)) = _
      rw [← ofInt_sub_u64,UInt64.toNat_ofNat',Nat.mod_eq_of_lt hk]
      have eq : (y.toNat : ℤ) + Int.negSucc k = (y.toNat : ℤ) - ↑(k+1 : ℕ) := by omega
      rw [eq]
    · cases ha
  · exact symSrc_sound (P := Grid.lane P t) h ha

def sources (ρ : SymRegs) : List (Src ℕ) → Option (List UInt64)
  | [] => some []
  | a :: rest => (src ρ a).bind fun x => (sources ρ rest).map (x :: ·)

theorem sources_ok (h : Abs s pc ρ) (hw : (P.env t).window = 0) :
    ∀ {as : List (Src ℕ)} {xs : List UInt64}, sources ρ as = some xs →
      as.mapM (s.val (P.env t)) = some (xs.map UInt64.toNat) ∧ as.length = xs.length
  | [], _, ha => by cases ha; exact ⟨rfl, rfl⟩
  | a :: rest, xs, ha => by
    rw [sources] at ha
    obtain ⟨x,hx,hs⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨ys,hy,rfl⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨h₁,h₂⟩ := sources_ok h hw hy
    exact ⟨by rw [List.mapM_cons,src_ok h hw hx,h₁]; rfl, by simp [h₂]⟩

def low16 (x : UInt64) := UInt64.ofNat (x.toNat % 2^16)
def wide16 (x y : UInt64) := UInt64.ofNat ((x.toNat % 2^16)*(y.toNat % 2^16))
def wide (x y : UInt64) := UInt64.ofNat ((x.toNat % 2^32)*(y.toNat % 2^32))
def high32 (x y : UInt64) := UInt64.ofNat ((x.toNat % 2^32)*(y.toNat % 2^32)/2^32)

theorem ofBits_lt (w : ℕ) (f : ℕ → Bool) : ofBits w f < 2^w := by
  induction w with
  | zero => exact Nat.zero_lt_one
  | succ w ih =>
    unfold ofBits at ih ⊢
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,pow_succ]
    split <;> omega

def brev32 (a : UInt64) := UInt64.ofNat (ofBits 32 (fun i => a.toNat.testBit (31-i)))

def sx32 (x : UInt64) := UInt64.ofNat (ofInt 64 (toInt 32 x.toNat))

def signedWide (x y : UInt64) :=
  UInt64.ofNat (ofInt 64 (toInt 32 x.toNat * toInt 32 y.toNat))

def asr32 (x y : UInt64) :=
  UInt64.ofNat (ofInt 32 (toInt 32 x.toNat / 2 ^ Nat.min (y.toNat % 2^32) 32))

private theorem ofInt_bound {w : ℕ} (hw : w ≤ 64) (x : ℤ) : ofInt w x < 2^64 := by
  have h := Int.emod_lt_of_pos x (by positivity : (0:ℤ) < 2^w)
  have : (2:ℤ)^w ≤ 2^64 := pow_le_pow_right₀ (by decide) hw
  unfold ofInt
  omega

def eval : AluOp → List UInt64 → Option UInt64
  | .setp .eq 32 false, [x,y] => some (if x.toNat % 2^32 = y.toNat % 2^32 then 1 else 0)
  | .setp .lt 32 false, [x,y] => some (if x.toNat % 2^32 < y.toNat % 2^32 then 1 else 0)
  | .setp .gt 32 false, [x,y] => some (if y.toNat % 2^32 < x.toNat % 2^32 then 1 else 0)
  | .setp .eq 16 true, [x,y] => some (if x.toNat % 2^16 = y.toNat % 2^16 then 1 else 0)
  | .mulWide 16 false, [x,y] => some (wide16 x y)
  | .mulWide 32 false, [x,y] => some (wide x y)
  | .mulHi 32 false, [x,y] => some (high32 x y)
  | .xor 32, [x,y] => some (low32 (x ^^^ y))
  | .cvt 32 16 false, [x] => some (low16 x)
  | .neg 32, [x] => some (low32 (0-x))
  | .bfi 32, [a,b,c,d] => some (insert32 a b (c.toNat % 256) (d.toNat % 256))
  | .bfi 64, [a,b,c,d] =>
      if 256 ≤ bits c.toNat 0 32 ∨ 256 ≤ bits d.toNat 0 32 then none
      else some (insert64 a b (c.toNat % 256) (d.toNat % 256))
  | .prmt, [a,b,c] => if c = 8452 then some (insert32 a b 8 24) else none
  | .neg 64, [x] => some (0-x)
  | .max 64 true, [x,y] => some (if toInt 64 x.toNat < toInt 64 y.toNat then y else x)
  | .setp .gt 64 false, [x,y] => some (if y.toNat < x.toNat then 1 else 0)
  | .setp .lt 64 true, [x,y] => some (if toInt 64 x.toNat < toInt 64 y.toNat then 1 else 0)
  | .setp .lt 32 true, [x,y] => some (if toInt 32 x.toNat < toInt 32 y.toNat then 1 else 0)
  | .setp .gt w true, [x,y] => some (if toInt w y.toNat < toInt w x.toNat then 1 else 0)
  | .brev 32, [a] => some (brev32 a)
  | .setp .le 32 false, [x,y] => some (if x.toNat % 2^32 ≤ y.toNat % 2^32 then 1 else 0)
  | .cvt 64 32 true, [x] => some (sx32 x)
  | .mulWide 32 true, [x,y] => some (signedWide x y)
  | .shr 32 true, [x,y] => some (asr32 x y)
  | .not 1, [x] => some (UInt64.ofNat (1 - x.toNat % 2))
  | .div 32 false, [x,y] =>
      if y.toNat % 2^32 = 0 then none else some (low32 x / low32 y)
  | .rem 32 false, [x,y] =>
      if y.toNat % 2^32 = 0 then none else some (low32 x % low32 y)
  | o, xs => symOp o xs

set_option maxHeartbeats 1000000

theorem eval_ok {o : AluOp} {xs : List UInt64} {v : UInt64} (h : eval o xs = some v) :
    o.apply (xs.map UInt64.toNat) = v.toNat ∧ o.unspec (xs.map UInt64.toNat) = none ∧
      xs.length = o.arity := by
  unfold eval at h
  split at h
  · rename_i x y
    cases h
    refine ⟨?_,rfl,rfl⟩
    simp only [List.map_cons, List.map_nil, AluOp.apply, Cmp.on, Bool.false_eq_true,
      ↓reduceIte, Cmp.test, beq_iff_eq, Nat.cast_inj]
    split <;> rfl
  · rename_i x y
    cases h
    refine ⟨?_,rfl,rfl⟩
    simp only [List.map_cons, List.map_nil, AluOp.apply, Cmp.on, Bool.false_eq_true,
      ↓reduceIte, Cmp.test, decide_eq_true_eq, Nat.cast_lt]
    split <;> rfl
  · rename_i x y
    cases h
    refine ⟨?_,rfl,rfl⟩
    simp only [List.map_cons, List.map_nil, AluOp.apply, Cmp.on, Bool.false_eq_true,
      ↓reduceIte, Cmp.test, decide_eq_true_eq, Nat.cast_lt]
    split <;> rfl
  · rename_i x y
    cases h
    refine ⟨?_,rfl,rfl⟩
    simp only [List.map_cons,List.map_nil,AluOp.apply,Cmp.on,Cmp.test,toInt,
      ↓reduceIte,beq_iff_eq]
    have := Nat.mod_lt x.toNat (show 0 < 2^16 by decide)
    have := Nat.mod_lt y.toNat (show 0 < 2^16 by decide)
    split_ifs <;> first | rfl | omega
  · rename_i x y
    cases h
    refine ⟨?_,rfl,rfl⟩
    change ofInt 32 (product 16 false x.toNat y.toNat) = (wide16 x y).toNat
    have hx := Nat.mod_lt x.toNat (show 0 < 2^16 by decide)
    have hy := Nat.mod_lt y.toNat (show 0 < 2^16 by decide)
    have hl : (x.toNat % 2^16)*(y.toNat % 2^16) < 2^32 := by
      have h := Nat.mul_lt_mul'' hx hy; exact h
    rw [wide16,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (lt_trans hl (by decide))]
    simp only [product,Bool.false_eq_true,↓reduceIte,ofInt]
    rw [show (2:ℤ)^32 = ((2^32 : ℕ) : ℤ) by norm_num, ← Int.natCast_mod, Int.toNat_natCast,
      Nat.mod_eq_of_lt hl]
  · rename_i x y
    cases h
    refine ⟨?_,rfl,rfl⟩
    change ofInt 64 (product 32 false x.toNat y.toNat) = (wide x y).toNat
    rw [wide,UInt64.toNat_ofNat']
    simp only [product,Bool.false_eq_true,↓reduceIte,ofInt]
    rw [show (2:ℤ)^64 = ((2^64 : ℕ) : ℤ) by norm_num, ← Int.natCast_mod, Int.toNat_natCast]
  · rename_i x y
    cases h
    refine ⟨?_,rfl,rfl⟩
    change ofInt 32 (product 32 false x.toNat y.toNat / 2^32) = (high32 x y).toNat
    have hx := Nat.mod_lt x.toNat (show 0 < 2^32 by decide)
    have hy := Nat.mod_lt y.toNat (show 0 < 2^32 by decide)
    have hl := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' hx hy)
    rw [high32,UInt64.toNat_ofNat', Nat.mod_eq_of_lt (lt_trans hl (by decide))]
    simp only [product,Bool.false_eq_true,↓reduceIte,ofInt]
    rw [show (2:ℤ)^32 = ((2^32 : ℕ) : ℤ) by norm_num, ← Int.natCast_ediv,
      ← Int.natCast_mod, Int.toNat_natCast,Nat.mod_eq_of_lt hl]
  · rename_i x y
    cases h
    refine ⟨?_,rfl,rfl⟩
    change (x.toNat ^^^ y.toNat) % 2^32 = _
    rw [low32_toNat,UInt64.toNat_xor]
  · rename_i x
    cases h
    refine ⟨?_,rfl,rfl⟩
    have h := Nat.mod_lt x.toNat (show 0 < 2^16 by decide)
    change (x.toNat % 2^16) % 2^32 = (low16 x).toNat
    rw [low16,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega : x.toNat % 2^16 < 2^32),
      Nat.mod_eq_of_lt (by omega : x.toNat % 2^16 < 2^64)]
  · rename_i x
    cases h
    refine ⟨?_,rfl,rfl⟩
    change ofInt 32 (-(x.toNat : ℤ)) = (low32 (0-x)).toNat
    rw [low32_toNat,← ofInt_sub_u64]
    unfold ofInt
    norm_num
    omega
  · rename_i a b c d
    cases h
    exact ⟨bfi_ok a b c d,rfl,rfl⟩
  · rename_i a b c d
    split at h
    · contradiction
    · rename_i safe
      cases h
      exact ⟨bfi64_ok a b c d,by simp only [List.map_cons,List.map_nil,AluOp.unspec,ite_eq_right safe],rfl⟩
  · rename_i a b c
    split at h
    · subst c
      cases h
      exact ⟨prmt_ok a b,rfl,rfl⟩
    · contradiction
  · rename_i x
    cases h
    refine ⟨?_,rfl,rfl⟩
    change ofInt 64 (-(x.toNat : ℤ)) = (0-x).toNat
    rw [← ofInt_sub_u64]
    simp
  · rename_i x y
    cases h
    refine ⟨?_,rfl,rfl⟩
    simp only [List.map_cons,List.map_nil,AluOp.apply,Cmp.on,Cmp.test,
      ↓reduceIte,decide_eq_true_eq,Nat.mod_eq_of_lt x.toNat_lt,Nat.mod_eq_of_lt y.toNat_lt]
    split <;> rfl
  · rename_i x y
    cases h
    refine ⟨?_,rfl,rfl⟩
    simp only [List.map_cons,List.map_nil,AluOp.apply,Cmp.on,Cmp.test,Bool.false_eq_true,
      ↓reduceIte,decide_eq_true_eq,Nat.cast_lt,Nat.mod_eq_of_lt x.toNat_lt,Nat.mod_eq_of_lt y.toNat_lt]
    split <;> rfl
  · rename_i x y
    cases h
    refine ⟨?_,rfl,rfl⟩
    simp only [List.map_cons,List.map_nil,AluOp.apply,Cmp.on,Cmp.test,↓reduceIte,decide_eq_true_eq]
    split <;> rfl
  · rename_i x y
    cases h
    refine ⟨?_,rfl,rfl⟩
    simp only [List.map_cons,List.map_nil,AluOp.apply,Cmp.on,Cmp.test,↓reduceIte,decide_eq_true_eq]
    split <;> rfl
  · rename_i w x y
    cases h
    refine ⟨?_,rfl,rfl⟩
    simp only [List.map_cons,List.map_nil,AluOp.apply,Cmp.on,Cmp.test,↓reduceIte,decide_eq_true_eq]
    split <;> rfl
  · rename_i a
    cases h
    refine ⟨?_,rfl,rfl⟩
    rw [brev32,UInt64.toNat_ofNat',Nat.mod_eq_of_lt ((ofBits_lt 32 _).trans (by decide))]
    rfl
  · rename_i x y
    cases h
    refine ⟨?_,rfl,rfl⟩
    simp only [List.map_cons,List.map_nil,AluOp.apply,Cmp.on,Cmp.test,Bool.false_eq_true,
      ↓reduceIte,decide_eq_true_eq,Nat.cast_le]
    split <;> rfl
  · cases h
    refine ⟨?_,rfl,rfl⟩
    rw [sx32,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (ofInt_bound (by decide) _)]
    rfl
  · cases h
    refine ⟨?_,rfl,rfl⟩
    rw [signedWide,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (ofInt_bound (by decide) _)]
    rfl
  · cases h
    refine ⟨?_,rfl,rfl⟩
    rw [asr32,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (ofInt_bound (by decide) _)]
    rfl
  · cases h
    refine ⟨?_,rfl,rfl⟩
    rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
    rfl
  · split at h
    · contradiction
    · rename_i safe
      cases h
      refine ⟨?_,by simp only [List.map_cons,List.map_nil,AluOp.unspec,ite_eq_right safe],rfl⟩
      simp [AluOp.apply,low32_toNat]
  · split at h
    · contradiction
    · rename_i safe
      cases h
      refine ⟨?_,by simp only [List.map_cons,List.map_nil,AluOp.unspec,ite_eq_right safe],rfl⟩
      simp [AluOp.apply,low32_toNat]
  · exact symOp_sound h

end PtxSym.Block

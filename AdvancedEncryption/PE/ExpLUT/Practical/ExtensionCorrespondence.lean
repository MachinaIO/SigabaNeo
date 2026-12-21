import PE.ExpLUT.Practical.ExtensionTape

/-! The audited integer counts are for the same sampler as FiniteCore.
The correspondence is pointwise, including rejected triples, the sign
of every accepted coefficient, and the unused suffix of a retry slot. -/
namespace AdvancedEncryption.ExpLUT.Practical.Extension
open BlockSampler Cslib Cslib.Probability SigabaNeo.Encode
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 900000

def parameters (p : Profile) : IntegerTable.Parameters := ⟨0, p.raw, factors⟩

variable {p : Profile}

private theorem table_shape (hp : p = short ∨ p = long) :
    IntegerTable.half (parameters p) = 24 ∧
    2 ^ IntegerTable.shift (parameters p) = p.step ∧
    IntegerTable.shift (parameters p) ≠ 0 ∧
    unit ≤ p.raw ∧ p.cut 0 = 0 ∧ p.cut 48 = unit := by
  rcases hp with rfl | rfl <;> decide +kernel

theorem table_valid (hp : p = short ∨ p = long) :
    IntegerTable.Valid (parameters p) :=
  FinitePE.validTable _ rfl (table_shape hp).2.2.2.1

private theorem weight_eq (p : Profile) (z : ℤ) :
    IntegerTable.weight (parameters p) z = mass (z.natAbs * p.inv) := by
  have h : (z * (IntegerTable.unit : ℤ) - (parameters p).center).natAbs *
      (IntegerTable.unit^2 / (parameters p).sigma) / IntegerTable.unit = z.natAbs*p.inv := by
    change (z * (unit : ℤ) - 0).natAbs * p.inv / unit = _
    rw [sub_zero, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_right_comm,
      Nat.mul_div_cancel _ (by decide : 0 < unit)]
  unfold IntegerTable.weight
  dsimp only
  rw [h]
  rfl

theorem point_eq (p : Profile) (i d : ℕ) :
    (if (i : ℤ) % 2 = 0 then 0 - ((i:ℤ)/2 * (p.step : ℤ) + d)
      else 0 + 1 + ((i:ℤ)/2 * (p.step : ℤ) + d)) = signedPoint p i d := by
  have h : ((i:ℤ) % 2 = 0) ↔ i % 2 = 0 := by omega
  simp only [h, signedPoint, Profile.start, Nat.cast_add, Nat.cast_mul,
    Int.natCast_div, Nat.cast_ofNat]
  split <;> omega

private theorem bin_eq (hp : p = short ∨ p = long) (i : ℕ) (hi : i < 48) :
    IntegerTable.bin (parameters p) i = p.env i := by
  obtain ⟨hh,hs,_⟩ := table_shape hp
  have last : (i:ℤ) ≠ 2 * (24:ℕ) := by omega
  have sc : (2:ℤ)^IntegerTable.shift (parameters p) = p.step := by exact_mod_cast hs
  have hb : (parameters p).center / (IntegerTable.unit : ℤ) = 0 := rfl
  unfold IntegerTable.bin
  dsimp only
  rw [hh, ite_eq_right last, sc, hb, weight_eq]
  have he := point_eq p i 0
  simp only [Nat.cast_zero, add_zero] at he
  rw [he]
  have hz : (signedPoint p i 0).natAbs = p.start i := by
    unfold signedPoint
    split <;> simp only [add_zero, Int.natAbs_neg, Int.natAbs_natCast]
  rw [hz]
  rfl

private abbrev cfg (p : Profile) (h : IntegerTable.Valid (parameters p)) :=
  (IntegerTable.table (parameters p) h).bins

variable (hp : p = short ∨ p = long) (h : IntegerTable.Valid (parameters p))
include hp

private theorem in_range (i : ℕ) (hi : i ≤ 48) :
    (i:ℤ) ∈ Finset.Icc ((IntegerTable.half (parameters p):ℤ) - IntegerTable.half (parameters p))
      ((IntegerTable.half (parameters p):ℤ) + IntegerTable.half (parameters p)) := by
  rw [(table_shape hp).1, Finset.mem_Icc]
  omega

private theorem cumulative (i : ℕ) (hi : i ≤ 48) :
    (cfg p h).weights.cumulative i = accum p.env i := by
  induction i with
  | zero =>
    refine Finset.sum_eq_zero fun a ha => ite_eq_right ?_
    have ht := (Finset.mem_Icc.mp ha).1
    omega
  | succ i ih =>
    rw [Nat.cast_succ, (cfg p h).weights.cumulative_succ i (in_range hp i (by omega)),
      ih (by omega), accum]
    exact congrArg (accum p.env i + ·) (bin_eq hp i hi)

private theorem total_eq : (cfg p h).weights.total = p.total := by
  have hem : (cfg p h).weights.w 48 = 0 := by
    change IntegerTable.bin (parameters p) 48 = 0
    unfold IntegerTable.bin
    dsimp only
    rw [(table_shape hp).1]
    norm_num
  have hall : (cfg p h).weights.total = (cfg p h).weights.cumulative ((48:ℤ) + 1) := by
    refine Finset.sum_congr rfl fun i hi => (ite_eq_left ?_).symm
    have hh := (Finset.mem_Icc.mp hi).2
    change i ≤ (IntegerTable.half (parameters p):ℤ) + IntegerTable.half (parameters p) at hh
    rw [(table_shape hp).1] at hh
    omega
  rw [hall, (cfg p h).weights.cumulative_succ 48 (in_range hp 48 le_rfl), hem, add_zero]
  exact cumulative hp h 48 le_rfl

theorem locate_lt (u : Word) : locate p u 47 < 48 := by
  obtain ⟨_,_,_,_,hz,hm⟩ := table_shape hp
  exact Nat.lt_succ_of_le (position p hz u 47 (u.isLt.trans_eq hm.symm)).1

theorem locate_eq (u : Word) :
    (cfg p h).weights.findBin 64 u = locate p u 47 := by
  have ht : 0 < p.total := (total_eq hp h) ▸ (cfg p h).weights.pos
  have hu : 0 < unit := by decide
  have hc (j : ℕ) : u.val < p.cut j ↔ u.val * p.total / unit < accum p.env j := by
    rw [Profile.cut, Nat.lt_div_iff_mul_lt ht, Nat.add_sub_cancel,
      Nat.div_lt_iff_lt_mul hu]
  let i := locate p u 47
  have hi : i < 48 := locate_lt hp u
  have hb := ((triple_counts p hp).1 u i hi).mp rfl
  rw [(cfg p h).weights.findBin_eq 64 u, (cfg p h).weights.lookup_rank 64 u i (in_range hp i hi.le),
      total_eq hp h, cumulative hp h _ hi.le, ← Nat.cast_succ, cumulative hp h (i+1) hi]
  exact ⟨not_lt.mp (mt (hc i).mpr (not_lt.mpr hb.1)), (hc _).mp hb.2⟩

/-- Both samplers read a rank, an offset and an acceptance word, in that order. -/
theorem attempt_eq (u : Triple) :
    CDT.Block.attempt (cfg p h) 64 u = attempt p u := by
  have hs : 2 ^ (cfg p h).shift = p.step := (table_shape hp).2.1
  have hz : (cfg p h).shift ≠ 0 := (table_shape hp).2.2.1
  have hb : (cfg p h).base = 0 := rfl
  have he : (cfg p h).weights.w (locate p u.1 47) = p.env (locate p u.1 47) :=
    bin_eq hp _ (locate_lt hp _)
  unfold CDT.Block.attempt
  dsimp only
  rw [locate_eq hp h, hs, hb, point_eq, he]
  simp only [hz, false_or]
  change (if p.env _ * _ / unit < IntegerTable.weight (parameters p) _ then _ else _) = _
  rw [weight_eq]
  rfl

omit hp in
private theorem words_inv (w : List Bool) (hw : w.length = 192) :
    Function.invFun FiniteSampler.triple.enc w = words w := by
  have hc : Fintype.card (CDT.Block.Coins 64) = 2^(64+(64+64)) := by
    simp [CDT.Block.Coins]
  have hu := uniform_map_enc FiniteSampler.triple hc
  have hm : w ∈ (BitString.uniformList (64+(64+64))).support :=
    BitString.mem_support_uniformList_iff.mpr hw
  rw [← hu] at hm
  obtain ⟨x,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
  exact (Function.leftInverse_invFun FiniteSampler.triple.inj x).trans (words_enc x).symm

theorem one_eq (x : BitString 192) :
    (FiniteSampler.one (IntegerTable.table (parameters p) h)).read (List.ofFn x) =
      one p x := by
  change CDT.Block.attempt (cfg p h) 64 (Function.invFun FiniteSampler.triple.enc _) = _
  rw [words_inv _ (List.length_ofFn), attempt_eq hp h]
  rfl

omit hp in
theorem slice_list (w : List Bool) (a n : ℕ) (hw : a+n ≤ w.length) :
    List.ofFn (slice w a n) = FinitePE.slot w a n := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, FinitePE.slot, List.length_take, List.length_drop]
    omega
  · intro i hi hi'
    have he : a + i < w.length := by rw [List.length_ofFn] at hi; omega
    simp [slice, FinitePE.slot, List.getD, List.getElem?_eq_getElem he]

omit hp in
private theorem retries_eq (t : Table) (read : BitString 192 → Option ℤ)
    (he : ∀ x, (FiniteSampler.one t).read (List.ofFn x) = read x)
    (r : ℕ) (w : List Bool) (hw : w.length = r*192) :
    (FiniteSampler.retries t r).read w =
      layer read r (BitString.ofList (r*192) w) := by
  induction r generalizing w with
  | zero => rfl
  | succ r ih =>
    have h0 : 0 + 192 ≤ w.length := by rw [hw, Nat.succ_mul]; omega
    have hr : (w.drop 192).length = r*192 := by
      rw [List.length_drop, hw, Nat.succ_mul]; omega
    let x := BitString.ofList ((r+1)*192) w
    have hh : w.take 192 = List.ofFn (BitString.block x (0 : Fin (r+1)) : BitString 192) := by
      rw [show w.take 192 = List.ofFn (slice w 0 192) from (slice_list w 0 192 h0).symm]
      congr 1
      funext i
      simp [slice, BitString.block, x, BitString.ofList, finProdFinEquiv]
    have hs (i : Fin r) : BitString.block x i.succ =
        (BitString.block (BitString.ofList (r*192) (w.drop 192)) i : BitString 192) := by
      funext j
      simp only [BitString.block, BitString.ofList, x, finProdFinEquiv, Equiv.coe_fn_mk,
        Fin.val_succ, List.getD_eq_getElem?_getD, List.getElem?_drop]
      congr 2
      omega
    rw [FiniteSampler.retries, layer, first]
    simp only [FiniteSampler.Draw.thenRead, show (FiniteSampler.one t).size = 192 from rfl]
    rw [hh, he]
    rw [show BitString.ofList ((r+1)*192) w = x from rfl]
    simp_rw [hs]
    cases read (BitString.block x (0 : Fin (r+1)) : BitString 192) with
    | some z => rfl
    | none => exact ih _ hr

theorem sample_eq (x : BitString width) :
    FiniteSampler.sample (IntegerTable.table (parameters p) h) (List.ofFn x) =
      layer (one p) 128 x := by
  have he := retries_eq _ _ (one_eq hp h) 128 (List.ofFn x) List.length_ofFn
  change _ = layer (one p) 128 (BitString.ofList width (List.ofFn x)) at he
  rw [BitString.ofList_ofFn] at he
  exact he

#print axioms attempt_eq
#print axioms sample_eq
end
end AdvancedEncryption.ExpLUT.Practical.Extension

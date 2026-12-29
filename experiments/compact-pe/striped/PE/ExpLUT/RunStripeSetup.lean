import PE.ExpLUT.RunStripeContracts

/-!
# Execution of the stripe setup

The scalar loops act by powers in the coefficient ring. Once the dimensions
are recovered, their canonical representatives give the three mask offsets.
-/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Grid

namespace SetupProof

variable {D : Dims} {κ : ℕ} {p : Plan} {e : Env} {s : Bank D}

private theorem ptrFits {b : String} (hb : b ∈ localNames) :
    FitsRef D κ p e (ptr b) := by
  have hp := span_pos p
  have hx : b ≠ "PX" := by rintro rfl; revert hb; decide
  have hy : b ≠ "PY" := by rintro rfl; revert hb; decide
  have hz : b ≠ "PZ" := by rintro rfl; revert hb; decide
  have ht : b ≠ "table" := by rintro rfl; revert hb; decide
  change 0 + 1 ≤ cap D p b ∧ 0 < 1
  simp only [cap, hx, hy, hz, ht, hb, or_self, ite_false, ite_true]
  omega

private theorem read_put (s : Bank D) (b : String) (i : ℕ) (x : ZMod D.q) :
    put s b i x b i = x := by simp [put]

private theorem other_put {a b : String} (hne : a ≠ b) (s : Bank D) (i : ℕ) (x : ZMod D.q) :
    put s b i x a = s a := Function.update_of_ne hne _ _

private theorem replace_put (s : Bank D) (b : String) (i : ℕ) (x y : ZMod D.q) :
    put (put s b i x) b i y = put s b i y := by simp [put]

private theorem fill (hp : Params D p e) (hu : s "U" 0 = 1) :
    ∃ t, Runs D κ p e (.loop "c" "F" (.copy (cell "ones") (ptr "U") 1)) s t ∧
      Preserves s t ["ones"] ∧ ∀ j < span p, t "ones" j = 1 := by
  let I := fun (k : ℕ) (t : Bank D) =>
    Preserves s t ["ones"] ∧ ∀ j < k, t "ones" j = 1
  refine Runs.loop_inv (I := I) (n := span p) hp.f ⟨fun _ _ => rfl, by simp⟩ ?_
  intro j hj v hv
  have hi : (cell "ones").idx.eval κ (bindVar e "c" j) = j := by
    change 0 + (1 * bindVar e "c" j "c" + 0) = j
    simp [bindVar]
  have hf : FitsRef D κ p (bindVar e "c" j) (cell "ones") := by
    have hc : cap D p "ones" = 3 * span p := by
      simp [cap, show "ones" ∈ localNames by decide]
    change (cell "ones").idx.eval κ (bindVar e "c" j) + 1 ≤ cap D p "ones" ∧ 0 < 1
    rw [hi, hc]
    omega
  have run := Runs.copy_one (s := v) hf (ptrFits (b := "U") (by decide))
  change Runs _ _ _ _ _ _ (put v "ones" ((cell "ones").idx.eval κ (bindVar e "c" j))
    (v "U" 0)) at run
  rw [hi, hv.1 "U" (by decide), hu] at run
  refine ⟨_, run, ?_, ?_⟩
  · intro b hb
    rw [other_put (show b ≠ "ones" by simpa using hb), hv.1 b hb]
  · intro i h
    by_cases he : i = j
    · subst i; exact read_put ..
    · simpa [put, he] using hv.2 i (by omega)

/-- One loop overwrites a single word, including the identity case at count zero. -/
private theorem scale_loop (hp : Params D p e) (s : Bank D) (b : String)
    (sz : Size) (body : Node) (r : ZMod D.q)
    (step : ∀ (e' : Env) (v : Bank D), Params D p e' →
      Runs D κ p e' body v (put v b 0 (r * v b 0))) :
    Runs D κ p e (.loop "g" sz body) s (put s b 0 (r ^ sz.eval κ e * s b 0)) := by
  let v (j : ℕ) := put s b 0 (r ^ j * s b 0)
  have init : v 0 = s := by simp [v, put]
  have run : Runs D κ p e (.loop "g" sz body) (v 0) (v (sz.eval κ e)) := by
    refine Runs.loop rfl ?_
    intro j _
    have h := step _ (v j) (hp.bind "g" j (by decide))
    simpa only [v, read_put, replace_put, pow_succ', mul_assoc] using h
  rw [init] at run
  exact run

private theorem double_loop (hp : Params D p e) (s : Bank D) :
    Runs D κ p e (.loop "g" "lgF" (Slots.plus "period" "period")) s
      (put s "period" 0 ((span p : ZMod D.q) * s "period" 0)) := by
  have hpow : (2 : ZMod D.q) ^ e "lgF" = (span p : ZMod D.q) := by
    simpa using congrArg (Nat.cast : ℕ → ZMod D.q) hp.lg
  rw [← hpow]
  apply scale_loop hp s "period" "lgF" _ 2
  intro e' v hp'
  have h : FitsRef D κ p e' (ptr "period") := ptrFits (by decide)
  rw [two_mul]
  exact Runs.add hp'.k h h h

private theorem halve_word (hp : Params D p e) (s : Bank D)
    {b : String} (hb : b ∈ localNames) :
    Runs D κ p e (Slots.halve b) s
      (put s b 0 ((2 : ZMod D.q) ^ (D.K-1) * s b 0)) :=
  Runs.half hp.k (ptrFits hb) (ptrFits hb)

private theorem halve_loop (hp : Params D p e) (s : Bank D)
    {b : String} (hb : b ∈ localNames) :
    Runs D κ p e (.loop "g" "lgT" (Slots.halve b)) s
      (put s b 0 (((2 : ZMod D.q) ^ (D.K-1)) ^ (p.l+1) * s b 0)) := by
  rw [← hp.lt]
  exact scale_loop hp s b "lgT" _ _ (fun _ v hp' => halve_word hp' v hb)

private theorem copy_word (s : Bank D) {b a : String} (hb : b ∈ localNames)
    (ha : a ∈ localNames) :
    Runs D κ p e (Slots.scalar b a) s (put s b 0 (s a 0)) :=
  Runs.copy_one (ptrFits hb) (ptrFits ha)

private def dimensions : List Node := [
  sub (ptr "O") (ptr "U") (ptr "U"),
  .loop "c" "F" (.copy (cell "ones") (ptr "U") 1),
  Slots.scalar "period" "U",
  .loop "g" "lgF" (Slots.plus "period" "period"),
  .loop "g" "lgT" (Slots.halve "period"),
  Slots.scalar "mid" "period", Slots.halve "mid",
  Slots.scalar "block" "mid", Slots.halve "block",
  Slots.scalar "stride" "period", .loop "g" "lgT" (Slots.halve "stride")]

private structure Ready (p : Plan) (s t : Bank D) : Prop where
  frame : Preserves s t ["O","ones","period","mid","block","stride"]
  zero : t "O" 0 = 0
  ones : ∀ j < span p, t "ones" j = 1
  period : t "period" 0 = p.P
  mid : t "mid" 0 = p.M
  block : t "block" 0 = p.m
  stride : t "stride" 0 = p.step

private theorem init_period (hp : Params D p e) (hu : s "U" 0 = 1) :
    Runs D κ p e (.seq [Slots.scalar "period" "U",
      .loop "g" "lgF" (Slots.plus "period" "period"),
      .loop "g" "lgT" (Slots.halve "period")]) s (put s "period" 0 p.P) := by
  have cp := copy_word (κ := κ) (p := p) (e := e) s
    (b := "period") (a := "U") (by decide) (by decide)
  rw [hu] at cp
  have dbl := double_loop (κ := κ) hp (put s "period" 0 1)
  rw [read_put, mul_one, replace_put] at dbl
  have div := halve_loop (κ := κ) hp (put s "period" 0 (span p)) (b := "period") (by decide)
  rw [read_put, replace_put, (recover D p).1] at div
  exact Runs.cons cp (Runs.cons dbl (Runs.cons div Runs.nil))

/-- All dimensions are computed before the first shift uses the scratch banks. -/
private theorem init_dimensions (hp : Params D p e) (hu : s "U" 0 = 1) :
    ∃ t, Runs D κ p e (.seq dimensions) s t ∧ Ready p s t := by
  have hO : FitsRef D κ p e (ptr "O") := ptrFits (by decide)
  have hU : FitsRef D κ p e (ptr "U") := ptrFits (by decide)
  have zero := Runs.sub (s := s) hp.k hO hU hU
  rw [sub_self] at zero
  obtain ⟨v, fillRun, frame, ones⟩ := fill (κ := κ) (s := put s "O" 0 0) hp
    (by rw [other_put (by decide : "U" ≠ "O"), hu])
  have unit : v "U" 0 = 1 := by
    rw [frame "U" (by decide), other_put (by decide : "U" ≠ "O"), hu]
  have periodRun := init_period (κ := κ) hp unit
  obtain ⟨_, hstride, hmid, hblock⟩ := recover D p
  let vP := put v "period" 0 p.P
  have cpM := copy_word (κ := κ) (p := p) (e := e) vP
    (b := "mid") (a := "period") (by decide) (by decide)
  have hP : vP "period" 0 = p.P := read_put ..
  rw [hP] at cpM
  have divM := halve_word (κ := κ) hp (put vP "mid" 0 p.P) (b := "mid") (by decide)
  rw [read_put, replace_put, hmid] at divM
  let vM := put vP "mid" 0 p.M
  have cpm := copy_word (κ := κ) (p := p) (e := e) vM
    (b := "block") (a := "mid") (by decide) (by decide)
  have hM : vM "mid" 0 = p.M := read_put ..
  rw [hM] at cpm
  have divm := halve_word (κ := κ) hp (put vM "block" 0 p.M) (b := "block") (by decide)
  rw [read_put, replace_put, hblock] at divm
  let vm := put vM "block" 0 p.m
  have cpS := copy_word (κ := κ) (p := p) (e := e) vm
    (b := "stride") (a := "period") (by decide) (by decide)
  have hPm : vm "period" 0 = p.P := by
    simp (disch := decide) only [vm, vM, other_put, hP]
  rw [hPm] at cpS
  have divS := halve_loop (κ := κ) hp (put vm "stride" 0 p.P) (b := "stride") (by decide)
  rw [read_put, replace_put, hstride] at divS
  have rest := Runs.cons cpM <| Runs.cons divM <| Runs.cons cpm <| Runs.cons divm <|
    Runs.cons cpS <| Runs.cons divS Runs.nil
  refine ⟨put vm "stride" 0 p.step, Runs.cons zero (Runs.cons fillRun (periodRun.append rest)), ?_⟩
  have hz : v "O" 0 = 0 := by rw [frame "O" (by decide), read_put]
  constructor
  · intro b hb
    simp at hb
    rcases hb with ⟨bo, bon, bp, bM, bm, bs⟩
    simp only [vm, vM, vP, other_put bs, other_put bm, other_put bM, other_put bp,
      frame b (by simp [bon]), other_put bo]
  · simp (disch := decide) only [vm, vM, vP, other_put, hz]
  · simpa (disch := decide) only [vm, vM, vP, other_put] using ones
  · simp (disch := decide) only [other_put, hPm]
  · simp (disch := decide) only [vm, other_put, hM]
  · simp (disch := decide) only [vm, other_put, read_put]
  · exact read_put ..

/-- The shift only consults entries before the end of the initialized prefix. -/
private theorem run_mask (shift : SlideSpec) (hp : Params D p e) (hz : s "O" 0 = 0)
    (ones : ∀ j < span p, s "ones" j = 1) {dst a : String} {n : ℕ}
    (ha : s a 0 = n) (hn : n < span p)
    (hdst : dst ∈ localNames) (hsrc : a ∈ localNames)
    (hdisc : dst ∉ ["O","tmp","test",a]) (hsafe : a ∉ ["tmp","test"]) :
    ∃ t, Runs D κ p e (Slots.mask dst a) s t ∧ Preserves s t [dst,"tmp","test"] ∧
      ∀ j < span p, t dst j = if j < n then 0 else 1 := by
  have hv : (s a 0).val = n := by
    rw [ha, ZMod.val_natCast, Nat.mod_eq_of_lt (hn.trans hp.width)]
  obtain ⟨t, run, frame, vals⟩ := shift (κ := κ) true dst "ones" a hp hz
    (hv.symm ▸ hn) hdst (by decide) hsrc hdisc hsafe
  refine ⟨t, run, frame, fun j hj => ?_⟩
  rw [vals j hj, hv, ← mask_value]
  have hlt : j - n < span p := (Nat.sub_le _ _).trans_lt hj
  simp only [slideAt, ite_true, zext, ite_eq_left hlt, ones _ hlt]

end SetupProof

open SetupProof

theorem configure_grid (shift : SlideSpec) : ConfigSpec := by
  intro D κ p e s hp hu
  have hP : p.P < span p :=
    lt_mul_of_one_lt_right p.P_pos (by have := p.B_pos; unfold Plan.T; omega)
  have hM : p.M < span p := by unfold Plan.P at hP; omega
  have hm : p.m < span p := by unfold Plan.M at hM; omega
  obtain ⟨v, setupRun, ready⟩ := init_dimensions (κ := κ) hp hu
  obtain ⟨x, outRun, fx, outside⟩ := run_mask (κ := κ) (dst := "outside")
    shift hp ready.zero ready.ones ready.period hP (by decide) (by decide) (by decide) (by decide)
  have x0 : x "O" 0 = 0 := by rw [fx "O" (by decide), ready.zero]
  have x1 : ∀ j < span p, x "ones" j = 1 := by rw [fx "ones" (by decide)]; exact ready.ones
  have xM : x "mid" 0 = p.M := by rw [fx "mid" (by decide), ready.mid]
  obtain ⟨y, highRun, fy, high⟩ := run_mask (κ := κ) (dst := "high")
    shift hp x0 x1 xM hM (by decide) (by decide) (by decide) (by decide)
  have y0 : y "O" 0 = 0 := by rw [fy "O" (by decide), x0]
  have y1 : ∀ j < span p, y "ones" j = 1 := by rw [fy "ones" (by decide)]; exact x1
  have ym : y "block" 0 = p.m := by
    rw [fy "block" (by decide), fx "block" (by decide), ready.block]
  obtain ⟨t, tailRun, ft, tail⟩ := run_mask (κ := κ) (dst := "tail")
    shift hp y0 y1 ym hm (by decide) (by decide) (by decide) (by decide)
  have masks := Runs.cons outRun (Runs.cons highRun (Runs.cons tailRun Runs.nil))
  refine ⟨t, setupRun.append masks, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, tail⟩
  · intro b hb
    simp only [List.mem_cons, List.not_mem_nil, not_false_eq_true, not_or, and_true] at hb
    rcases hb with ⟨bo, bon, bp, bM, bm, bs, bx, by', bt, btmp, btest⟩
    rw [ft b (by simp [bt, btmp, btest]), fy b (by simp [by', btmp, btest]),
      fx b (by simp [bx, btmp, btest]), ready.frame b (by simp [bo, bon, bp, bM, bm, bs])]
  · rw [ft "O" (by decide), y0]
  · rw [ft "period" (by decide), fy "period" (by decide), fx "period" (by decide), ready.period]
  · rw [ft "mid" (by decide), fy "mid" (by decide), xM]
  · rw [ft "block" (by decide), ym]
  · rw [ft "stride" (by decide), fy "stride" (by decide), fx "stride" (by decide), ready.stride]
  · rw [ft "outside" (by decide), fy "outside" (by decide)]
    exact outside
  · rw [ft "high" (by decide)]
    exact high

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes

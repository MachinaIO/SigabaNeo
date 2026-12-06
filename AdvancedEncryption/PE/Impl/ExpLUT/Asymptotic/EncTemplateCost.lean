import PE.Impl.ExpLUT.Asymptotic.EncDigitClock
import PE.Impl.ExpLUT.Asymptotic.EncFieldDegrees

/-! Compose digit-loop bounds on the physical tapes of the public encryption machine. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.TemplateCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog
open SigabaNeo.Lattices.Algo.NegaG AdvancedEncryption.ExpLUT.Prog.EncW

/-- Keep a separate tape budget at every family index. -/
def Phase {k} (v : ℕ → Fin k → ℕ) (p : ℕ → Tape.Prog k) :=
  ∃ t : ℕ → ℕ, PolyCost t 42 ∧ ∀ n l, l ≤ v n →
    timeBoundT (p n) l ≤ t n ∧ lenBoundT (p n) l ≤ v n

def Fixed {k} (v : ℕ → Fin k → ℕ) (m : ℕ → ℕ) (p : Tape.Prog k) :=
  ∀ n i, v n i < m n → p.Preserves i

private theorem space {k} {v : ℕ → Fin k → ℕ} {m : ℕ → ℕ} (cap : ∀ n i, v n i ≤ m n)
    (p : Tape.Prog k) (hp : p.NoGrow) (keep : Fixed v m p)
    (n : ℕ) (l : Fin k → ℕ) (hl : l ≤ v n) : lenBoundT p l ≤ v n := by
  intro i
  by_cases h : v n i < m n
  · rw [lenBoundT_of_preserves i p (keep n i h)]; exact hl i
  · exact (Sym.lenBoundT_le_const p hp (fun i => (hl i).trans (cap n i)) i).trans (by omega)

theorem seq {k} {v : ℕ → Fin k → ℕ} {p q : ℕ → Tape.Prog k}
    (a : Phase v p) (b : Phase v q) : Phase v (fun n => .seq (p n) (q n)) := by
  obtain ⟨t,ht,ha⟩ := a
  obtain ⟨s,hs,hb⟩ := b
  refine ⟨fun n => t n + s n,?_,fun n l hl =>
    let h := ha n l hl
    let j := hb n _ h.2
    ⟨Nat.add_le_add h.1 j.1,j.2⟩⟩
  simpa only [Nat.max_self] using (PolyCost.add (f := t) (g := s) ht hs)

theorem fast {k j} (p : Tape.Prog j) (u : Fin j → Fin k) (hp : p.NoGrow)
    (hd : p.tbD ≤ 7) {v : ℕ → Fin k → ℕ} {m : ℕ → ℕ}
    (hm : PolyCost m 6) (cap : ∀ n i, v n i ≤ m n) (keep : Fixed v m (map u p)) :
    Phase v (fun _ => map u p) := by
  have hc := (PolyCost.const p.tbC).mul ((hm.add (.const 1)).pow p.tbD)
  refine ⟨_,hc.weaken (by simp only [Nat.zero_add,Nat.max_zero]; omega),fun n l hl => ⟨?_,space cap _ (hp.map _) keep n l hl⟩⟩
  have h := time_noGrow_le (map u p) (hp.map u) (fun i => (hl i).trans (cap n i))
  simpa only [tbC_map,tbD_map] using h

private theorem digit {k} (u : Fin 74 → Fin k) (hu : Function.Injective u)
    {v : ℕ → Fin k → ℕ} {m wid : ℕ → ℕ} (hm : PolyCost m 6) (hw : PolyCost wid 1)
    (cap : ∀ n i, v n i ≤ m n) (keep : Fixed v m (map u deP))
    (kmax : ∀ n, v n (u 5) ≤ wid n) (emax : ∀ n, v n (u 14) ≤ 4*wid n) :
    Phase v (fun _ => map u deP) := by
  refine ⟨_,(digit_clock_degree hm hw).weaken (by decide : 38 ≤ 42),fun n l hl => ⟨?_,?_⟩⟩
  · exact digit_clock u hu _ _ l (fun i => (hl i).trans (cap n i))
      ((hl _).trans (kmax n)) ((hl _).trans (emax n))
  · exact space cap _ ((show deP.NoGrow from rfl).map u) keep n l hl

private theorem fixedLeft {k} {v : ℕ → Fin k → ℕ} {m} {a b : Tape.Prog k}
    (h : Fixed v m (.seq a b)) : Fixed v m a := fun n i hi => (h n i hi).1
private theorem fixedRight {k} {v : ℕ → Fin k → ℕ} {m} {a b : Tape.Prog k}
    (h : Fixed v m (.seq a b)) : Fixed v m b := fun n i hi => (h n i hi).2

/-- The straight-line prefix and suffix retain the same degree as their largest constituent. -/
private theorem appendMapped {k j} {v : ℕ → Fin k → ℕ} {m : ℕ → ℕ}
    (u : Fin j → Fin k) (p q : Tape.Prog j)
    (a : Fixed v m (map u p) → Phase v (fun _ => map u p))
    (b : Fixed v m (map u q) → Phase v (fun _ => map u q)) :
    Fixed v m (map u (.seq p q)) → Phase v (fun _ => map u (.seq p q)) :=
  fun h => seq (a (fixedLeft h)) (b (fixedRight h))

private theorem nestedDigit {k j} (u : Fin j → Fin k) (w : Fin 74 → Fin j)
    (hu : Function.Injective u) (hw : Function.Injective w)
    {v : ℕ → Fin k → ℕ} {m wid : ℕ → ℕ} (hm : PolyCost m 6) (hk : PolyCost wid 1)
    (cap : ∀ n i, v n i ≤ m n) (kmax : ∀ n, v n (u (w 5)) ≤ wid n)
    (emax : ∀ n, v n (u (w 14)) ≤ 4*wid n) :
    Fixed v m (map u (map w deP)) → Phase v (fun _ => map u (map w deP)) := by
  rw [map_map_enc]
  exact fun h => digit _ (hu.comp hw) hm hk cap h kmax emax

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

theorem automorphism {k} (u : Fin 85 → Fin k) (hu : Function.Injective u)
    {v : ℕ → Fin k → ℕ} {m wid : ℕ → ℕ} (hm : PolyCost m 6) (hk : PolyCost wid 1)
    (cap : ∀ n i, v n i ≤ m n) (kw : ∀ n, v n (u 10) ≤ wid n)
    (ke : ∀ n, v n (u 19) ≤ 4*wid n) :
    Fixed v m (map u autBlkP) → Phase v (fun _ => map u autBlkP) := by
  unfold autBlkP
  apply appendMapped u (map aD1 dropP)
  · exact fast (map aD1 dropP) u rfl (by decide +kernel) hm cap
  apply appendMapped u (map aD2 dropP)
  · exact fast (map aD2 dropP) u rfl (by decide +kernel) hm cap
  apply appendMapped u (cp 20 2)
  · exact fast (cp 20 2) u rfl (by decide +kernel) hm cap
  apply appendMapped u (cp 21 1)
  · exact fast (cp 21 1) u rfl (by decide +kernel) hm cap
  apply appendMapped u (map aAk autItP)
  · exact fast (map aAk autItP) u rfl (by decide +kernel) hm cap
  apply appendMapped u (cp 22 15)
  · exact fast (cp 22 15) u rfl (by decide +kernel) hm cap
  apply appendMapped u (map aR mrowP)
  · exact fast (map aR mrowP) u rfl (by decide +kernel) hm cap
  apply appendMapped u (cp 23 1)
  · exact fast (cp 23 1) u rfl (by decide +kernel) hm cap
  apply appendMapped u (map aAt autItP)
  · exact fast (map aAt autItP) u rfl (by decide +kernel) hm cap
  apply appendMapped u (cp 24 17)
  · exact fast (cp 24 17) u rfl (by decide +kernel) hm cap
  apply appendMapped u (map aG gcAutP)
  · exact fast (map aG gcAutP) u rfl (by decide +kernel) hm cap
  apply appendMapped u (map aDE deP)
  · exact nestedDigit u aDE hu aDE_inj hm hk cap kw ke
  exact fast (clr 20 ⨾ clr 21 ⨾ clr 22 ⨾ clr 23 ⨾ clr 24) u rfl (by decide +kernel) hm cap

theorem attributeClock {k} (u : Fin 104 → Fin k) (hu : Function.Injective u)
    {v : ℕ → Fin k → ℕ} {m wid : ℕ → ℕ} (hm : PolyCost m 6) (hk : PolyCost wid 1)
    (cap : ∀ n i, v n i ≤ m n) (kw : ∀ n, v n (u 25) ≤ wid n)
    (ke : ∀ n, v n (u 34) ≤ 4*wid n) :
    Fixed v m (map u cinBody) → Phase v (fun _ => map u cinBody) := by
  unfold cinBody
  apply appendMapped u (cp 40 30)
  · exact fast (cp 40 30) u rfl (by decide +kernel) hm cap
  apply appendMapped u (map tCb2 cbP)
  · exact fast (map tCb2 cbP) u rfl (by decide +kernel) hm cap
  apply appendMapped u (cp 41 32)
  · exact fast (cp 41 32) u rfl (by decide +kernel) hm cap
  apply appendMapped u (map tMa mvP)
  · exact fast (map tMa mvP) u rfl (by decide +kernel) hm cap
  apply appendMapped u (map tMr mvP)
  · exact fast (map tMr mvP) u rfl (by decide +kernel) hm cap
  apply appendMapped u (map tDE deP)
  · exact nestedDigit u tDE hu tDE_inj hm hk cap kw ke
  exact fast (clr 40 ⨾ clr 41) u rfl (by decide +kernel) hm cap

private theorem counted16_degree {m b : ℕ → ℕ} (hm : PolyCost m 6) (hb : PolyCost b 42) :
    PolyCost (fun n => counted (m n) 16 (b n)) 42 := by
  have scan := ((PolyCost.const 2).mul hm).add (PolyCost.const 3)
  have w := scan.add (((PolyCost.const 16).mul ((scan.add hb).add (.const 1))).add (.const 2))
  exact w

private theorem fixedCount_point {k} (c t : Fin k) (p : Tape.Prog k) (v : Fin k → ℕ)
    (M b : ℕ) (cap : ∀ i, v i ≤ M) (h16 : v t ≤ 16) (hct : v t ≤ v c)
    (body : ∀ l, l ≤ v → timeBoundT p l ≤ b ∧ lenBoundT p l ≤ v)
    (l : Fin k → ℕ) (hl : l ≤ v) :
    timeBoundT (forN c t p) l ≤ counted M 16 b ∧ lenBoundT (forN c t p) l ≤ v := by
  let a := lenBoundT (cp c t) l
  have init : a ≤ v := by
    intro i; by_cases h : i = c
    · subst i; simpa [a,lenBoundT,Prim.lenT] using (hl t).trans hct
    · simpa [a,lenBoundT,Prim.lenT,Function.update_of_ne h] using hl i
  have count : a c ≤ 16 := by simpa [a,lenBoundT,Prim.lenT] using (hl t).trans h16
  have hi : loopStepT c p v ≤ v := (body (tailB c (v)) (tailB_le c v)).2
  have ht := timeBoundT_loop_le_of_inv c p (ℓ := a) (ℓ' := v) init hi
  have supv := Sym.supB_le_const cap
  have supl := Sym.supB_le_const (fun i => (hl i).trans (cap i))
  have round := roundTimeT_le p c (v)
  have bc := (body (v) le_rfl).1
  have step : roundTimeT (timeBoundT p) c (v) ≤ 2*M+3+b := by omega
  have cpTime : timeBoundT (cp c t) l ≤ 2*M+3 := by
    simp only [timeBoundT,Prim.pad]; omega
  change timeBoundT (cp c t) l + timeBoundT (.loop c p) a ≤ counted (M) 16 (b) ∧ lenBoundT (.loop c p) a ≤ v
  exact ⟨Nat.add_le_add cpTime (ht.trans (Nat.add_le_add_right
    (Nat.mul_le_mul count (Nat.add_le_add_right step 1)) 2)),lenBoundT_loop_le_of_inv c p (ℓ := a) (ℓ' := v) init hi⟩

theorem fixedCount {k} (c t : Fin k) (p : Tape.Prog k) {v : ℕ → Fin k → ℕ} {m}
    (hm : PolyCost m 6) (cap : ∀ n i, v n i ≤ m n) (h16 : ∀ n, v n t ≤ 16)
    (hct : ∀ n, v n t ≤ v n c) (hp : Phase v (fun _ => p)) :
    Phase v (fun _ => forN c t p) := by
  obtain ⟨b,hb,body⟩ := hp
  exact ⟨_,counted16_degree hm hb,fun n => fixedCount_point c t p (v n)
    (m n) (b n) (cap n) (h16 n) (hct n) (body n)⟩

end AdvancedEncryption.ExpLUT.Asymptotic.TemplateCost

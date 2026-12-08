import PE.RingBTVW.LayerDotCertificate

namespace AdvancedEncryption.RingBTVW.LayerProgram.FinalDotCost

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Tape.Sym SpecT Family
set_option maxRecDepth 20000
set_option maxHeartbeats 1400000
attribute [local irreducible] PolyCost

private def installed {k} (i : Fin k) (xs : List (Fin k × ℕ)) (old : ℕ) : ℕ :=
  xs.foldl (fun a x => if i = x.1 then x.2 else a) old

private theorem installed_mono {k} (i : Fin k) (xs : List (Fin k × ℕ)) :
    Monotone (installed i xs) := by
  induction xs with
  | nil => exact monotone_id
  | cons x xs ih =>
    intro a b h
    apply ih
    by_cases he : i = x.1 <;> simp [he,h]

private theorem template_slot {k} (counter i : Fin k) (hi : i ≠ counter)
    (xs : List (Fin k × ℕ)) (ok : ∀ x ∈ xs, counter ≠ x.1) (l : Fin k → ℕ) :
    (RingBTVW.Prog.tmplP counter xs).lenBoundT l i ≤ installed i xs (l i) := by
  induction xs generalizing l with
  | nil =>
    change Function.update l counter (l counter) i ≤ l i
    simp [Function.update_of_ne hi]
  | cons x xs ih =>
    let q := XProg.natP x.1 counter x.2
    have h := (XProg.ph_natP (ok x (by simp)) x.2 l l le_rfl).2 i
    have atSlot : q.lenBoundT l i ≤ (if i = x.1 then x.2 else l i) := by
      simpa only [XProg.natB,ite_eq_right hi] using h
    exact (ih (fun y hy => ok y (List.mem_cons_of_mem _ hy)) (q.lenBoundT l)).trans
      (installed_mono i xs atSlot)

/-- The rounding test reads exactly one coefficient after the dot products. -/
theorem rounding_counter {j N K k} (c : Conf N K k) (u : Fin 256 ↪ Fin j) (l : Fin j → ℕ) :
    (map u (RingBTVW.Prog.tmplP 120 (RingBTVW.Prog.decTmpl c)).flat).lenBoundT l (u 10) ≤ 1 := by
  rw [lenBoundT_map_apply,XProg.lenBoundT_flat]
  exact template_slot 120 10 (by decide) (RingBTVW.Prog.decTmpl c)
    (by simp [RingBTVW.Prog.decTmpl]) _

private def innerWidth (k d : ℕ) := max d (max (RingBTVW.Algo.nT k) (2*k))

private def environment (M N K k d : ℕ) := [M,N,K,1,innerWidth k d,1,0]

/-- The unary templates installed immediately before the dot products establish their
individual loop bounds for every incoming store. -/
theorem template_fits {j N K k} (c : Conf N K k) (u : Fin 256 ↪ Fin j) (l : Fin j → ℕ) :
    let entry := (map u (RingBTVW.Prog.tmplP 120 (RingBTVW.Prog.decTmpl c)).flat).lenBoundT l
    let v : Fin 101 → Fin j := fun i => u (Fin.castLE (by decide : 101 ≤ 256) i)
    entry ∘ v ≤ bnd (environment (supB entry) N K k c.d) layout := by
  intro entry v i
  have atSlot (a : Fin 101) :=
    template_slot (120 : Fin 256) (Fin.castLE (by decide : 101 ≤ 256) a)
      (by intro eq; have := congrArg Fin.val eq; change a.val = 120 at this; omega)
      (RingBTVW.Prog.decTmpl c) (by simp [RingBTVW.Prog.decTmpl]) (l ∘ u)
  have normalized : ∀ a : Fin 101, entry (v a) ≤ installed
      (Fin.castLE (by decide : 101 ≤ 256) a) (RingBTVW.Prog.decTmpl c) (l (v a)) := by
    intro a
    change (map u _).lenBoundT l (u _) ≤ _
    rw [lenBoundT_map_apply,XProg.lenBoundT_flat]
    exact atSlot a
  change entry (v i) ≤ pEval _ (aGet layout i.val)
  have within : i.val < layout.length := by simp [layout]
  rw [aGet,List.getD_eq_getElem _ _ within]
  simp only [layout,List.getElem_map,List.getElem_range]
  by_cases known : i.val ∈ [6,7,8,29,14,15,13,16,17]
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at known
    have eq : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 29 ∨ i = 14 ∨ i = 15 ∨ i = 13 ∨ i = 16 ∨ i = 17 := by
      simp only [Fin.ext_iff]
      change (i.val = 6) ∨ (i.val = 7) ∨ (i.val = 8) ∨ (i.val = 29) ∨ (i.val = 14) ∨ (i.val = 15) ∨ (i.val = 13) ∨ (i.val = 16) ∨ (i.val = 17)
      exact known
    rcases eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply (normalized 6).trans
      change K ≤ pEval (environment (supB entry) N K k c.d) (pK)
      simp [pK,mo,pEval,mEval,environment]
    · apply (normalized 7).trans
      change N ≤ pEval (environment (supB entry) N K k c.d) (pN)
      simp [pN,mo,pEval,mEval,environment]
    · apply (normalized 8).trans
      change N*K ≤ pEval (environment (supB entry) N K k c.d) (pNK)
      simp [pNK,mo,pEval,mEval,environment]
    · apply (normalized 29).trans
      change N*K ≤ pEval (environment (supB entry) N K k c.d) (pNK)
      simp [pNK,mo,pEval,mEval,environment]
    · apply (normalized 14).trans
      change 1 ≤ pEval (environment (supB entry) N K k c.d) (pC 1)
      simp [pC,pEval,mEval,environment]
    · apply (normalized 15).trans
      change 1 ≤ pEval (environment (supB entry) N K k c.d) (pC 1)
      simp [pC,pEval,mEval,environment]
    · apply (normalized 13).trans
      change 2*k ≤ pEval (environment (supB entry) N K k c.d) (pn)
      simp [pn,mo,pEval,mEval,environment,innerWidth]
    · apply (normalized 16).trans
      change c.d ≤ pEval (environment (supB entry) N K k c.d) (pn)
      simp [pn,mo,pEval,mEval,environment,innerWidth]
    · apply (normalized 17).trans
      change RingBTVW.Algo.nT k ≤ pEval (environment (supB entry) N K k c.d) (pn)
      simp [pn,mo,pEval,mEval,environment,innerWidth]
  · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at known
    simpa [known.1,known.2.1,known.2.2.1,known.2.2.2.1,known.2.2.2.2.1,
      known.2.2.2.2.2.1,known.2.2.2.2.2.2.1,known.2.2.2.2.2.2.2.1,
      known.2.2.2.2.2.2.2.2,pTop,pEval,mEval,environment] using le_supB entry (v i)

private theorem template_peak {k} (counter : Fin k) (xs : List (Fin k × ℕ)) (M : ℕ)
    (ok : ∀ x ∈ xs, counter ≠ x.1 ∧ x.2 ≤ M) (l : Fin k → ℕ) (space : ∀ i, l i ≤ M) :
    ∀ i, (RingBTVW.Prog.tmplP counter xs).lenBoundT l i ≤ M := by
  induction xs generalizing l with
  | nil =>
    intro i
    change Function.update l counter (l counter) i ≤ M
    simpa using space i
  | cons x xs ih =>
    obtain ⟨ne,le⟩ := ok x (by simp)
    have h := (XProg.natP_bounds ne x.2 l M space le).1
    apply ih (fun y hy => ok y (List.mem_cons_of_mem _ hy))
    intro i
    apply (h i).trans
    simp only [XProg.natB]
    split_ifs <;> first | exact le | exact space i | exact max_le (space _) le

private def templateSize (N K k d : ℕ) := N*K + N + K + innerWidth k d + 1

private theorem installed_peak {j N K k} (c : Conf N K k) (u : Fin 256 ↪ Fin j) (l : Fin j → ℕ) :
    supB ((map u (RingBTVW.Prog.tmplP 120 (RingBTVW.Prog.decTmpl c)).flat).lenBoundT l) ≤
      max (supB l) (templateSize N K k c.d) := by
  let M := max (supB l) (templateSize N K k c.d)
  have room (x) (hx : x ∈ RingBTVW.Prog.decTmpl c) : (120 : Fin 256) ≠ x.1 ∧ x.2 ≤ M := by
    simp only [RingBTVW.Prog.decTmpl,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals constructor
    all_goals first | decide | (dsimp [M,templateSize,innerWidth]; omega)
  apply Finset.sup_le
  intro t _
  rw [lenBoundT_map,XProg.lenBoundT_flat]
  rcases embedF_cases u l _ t with ⟨_,eq⟩ | ⟨i,rfl,eq⟩
  · rw [eq]; exact (le_supB _ _).trans (le_max_left ..)
  · rw [eq]
    exact template_peak _ _ M room _ (fun i => (le_supB l (u i)).trans (le_max_left ..)) i

/-- All three inner products, both additions and the subtraction after the installed
templates, charged on the full bank. Only the incoming peak length is needed. -/
theorem initialized_bounds {j} (S : ℕ) (u : Fin 256 ↪ Fin j) (l : ℕ → Fin j → ℕ)
    (space : PolyCost (fun n => supB (l n)) 17) :
    let m := parameterIndex S
    let c n := config (m n) (predicateBound S n)
    let entry n := (map u (RingBTVW.Prog.tmplP 120 (RingBTVW.Prog.decTmpl (c n))).flat).lenBoundT (l n)
    let v := (Fin.castLEEmb (by decide : 101 ≤ 256)).trans u
    PolyCost (fun n => (map v ProgKeyR.decFP).timeBoundT (entry n)) 35 ∧ PolyCost (fun n => supB (entry n)) 17 := by
  intro m c entry v
  have ring := ring_upper S
  have width := width_upper S
  have dg := digits_upper S
  have two := (PolyCost.const 2).mul dg
  have count : PolyCost (fun n => innerWidth (digits (m n)) (columns (m n))) 6 :=
    (columns_upper S).max (((PolyCost.const 1).add (two.add two)).max two)
  have size : PolyCost (fun n => templateSize (degree (m n)) (modulusBits (m n)) (digits (m n))
      (columns (m n))) 6 := ((((ring.mul width).add ring).add width).add count).add (PolyCost.const 1)
  have peak : PolyCost (fun n => supB (entry n)) 17 :=
    (space.max size).mono (fun n => installed_peak (c n) u (l n))
  let env n := environment (supB (entry n)) (degree (m n)) (modulusBits (m n)) (digits (m n)) (columns (m n))
  refine ⟨?_,peak⟩
  apply clock_upper v entry env
  · exact .cons peak <| .cons ring <| .cons width <| .cons (PolyCost.const 1) <| .cons count <|
      .cons (PolyCost.const 1) <| .cons (PolyCost.const 0) .nil
  · exact fun n => template_fits (c n) u (l n)
  · exact fun n t => le_supB _ _

theorem initialized_clock {j} (S : ℕ) (u : Fin 256 ↪ Fin j) (l : ℕ → Fin j → ℕ)
    (space : PolyCost (fun n => supB (l n)) 17) :
    let m := parameterIndex S
    let c n := config (m n) (predicateBound S n)
    let entry n := (map u (RingBTVW.Prog.tmplP 120 (RingBTVW.Prog.decTmpl (c n))).flat).lenBoundT (l n)
    let v := (Fin.castLEEmb (by decide : 101 ≤ 256)).trans u
    PolyCost (fun n => (map v ProgKeyR.decFP).timeBoundT (entry n)) 35 :=
  (initialized_bounds S u l space).1

end AdvancedEncryption.RingBTVW.LayerProgram.FinalDotCost

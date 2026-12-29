import PE.ExpLUT.Impl.TableChunk

/-!
# The loops of a layer (`TableParse` machine)

Closed forms of the canonical, padded and emitting loops of a layer.
-/

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.ExpLUTWords SigabaNeo.ComponentMachines.ExpLUTTable
open scoped Prog
open TableSpec

namespace TableTM

/-! ### Loops with indexed states -/

theorem run_loop_idx {k : ℕ} (i : Fin k) (body : Prog k) (G' : ℕ → Tape.Store k) (n : ℕ)
    (hstep : ∀ j < n, ∀ w, run body (Function.update (G' j) i w) =
      Function.update (G' (j + 1)) i w) :
    ∀ (w : List Bool) (j : ℕ), j + w.length = n →
      run (loop i body) (Function.update (G' j) i w) = Function.update (G' n) i [] := by
  intro w
  induction w with
  | nil => intro j hj; simp only [List.length_nil, Nat.add_zero] at hj; subst hj
           rw [run_loop, Function.update_self]; rfl
  | cons x w ih =>
    intro j hj
    rw [run_loop, Function.update_self, List.length_cons, Function.iterate_succ_apply]
    have h1 : run body (tailAt i (Function.update (G' j) i (x :: w))) =
        Function.update (G' (j + 1)) i w := by
      rw [tailAt, Function.update_self, Function.update_idem]
      exact hstep j (by simp at hj; omega) w
    have h2 := ih (j + 1) (by simp at hj; omega)
    rw [run_loop, Function.update_self] at h2
    rw [h1, h2]

theorem run_forN_idx {k : ℕ} (ct t : Fin k) (body : Prog k) (G' : ℕ → Tape.Store k) (n : ℕ)
    (hn : (G' 0 t).length = n) (hc : G' n ct = [])
    (hstep : ∀ j < n, ∀ w, run body (Function.update (G' j) ct w) =
      Function.update (G' (j + 1)) ct w) :
    run (forN ct t body) (G' 0) = G' n := by
  rw [forN, run_seq, run_copy, run_loop_idx ct body G' n hstep _ 0 (by simp [hn]), ← hc,
    Function.update_eq_self]

/-! ### Lists of blocks -/

theorem length_flatMap_range (f : ℕ → List Bool) (K : ℕ) (hf : ∀ u, (f u).length = K) :
    ∀ n, ((List.range n).flatMap f).length = n * K
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, length_flatMap_range f K hf n]
    simp [hf, Nat.succ_mul]

theorem flatMap_range_succ (f : ℕ → List Bool) (n : ℕ) :
    (List.range (n + 1)).flatMap f = (List.range n).flatMap f ++ f n := by
  rw [List.range_succ, List.flatMap_append]; simp

theorem flat_drop_take (f : ℕ → List Bool) (K : ℕ) (hf : ∀ u, (f u).length = K) :
    ∀ n j, j < n → (((List.range n).flatMap f).drop (j * K)).take K = f j
  | 0, j, h => absurd h (by omega)
  | n + 1, j, h => by
    rw [flatMap_range_succ]
    have hl := length_flatMap_range f K hf n
    rcases Nat.lt_or_ge j n with hj | hj
    · rw [List.drop_append_of_le_length (by rw [hl]; exact Nat.mul_le_mul_right _ (by omega)),
        List.take_append_of_le_length (by
          rw [List.length_drop, hl]
          have : (j + 1) * K ≤ n * K := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at this; omega),
        flat_drop_take f K hf n j hj]
    · have : j = n := by omega
      subst this
      rw [List.drop_append_of_le_length (by rw [hl]), ← hl, List.drop_length, List.nil_append,
        List.take_of_length_le (by rw [hf])]

theorem flat_drop_all (f : ℕ → List Bool) (K : ℕ) (hf : ∀ u, (f u).length = K) (n : ℕ) :
    ((List.range n).flatMap f).drop (n * K) = [] := by
  rw [← length_flatMap_range f K hf n, List.drop_length]

/-- Shift registers: pushing `e` into `(L ++ Y).drop k`. -/
theorem drop_push (L Y e : List Bool) (k n : ℕ) (hk : k ≤ (L ++ Y).length) :
    ((L ++ Y).drop k ++ e).drop n = (L ++ (Y ++ e)).drop (k + n) := by
  rw [← List.drop_append_of_le_length hk, List.drop_drop, List.append_assoc, Nat.add_comm]

theorem any_range_succ (f : ℕ → Bool) (n : ℕ) :
    (List.range (n + 1)).any f = ((List.range n).any f || f n) := by
  rw [List.range_succ, List.any_append]; simp

theorem succ_mod_cases (u C : ℕ) (hC : 0 < C) :
    (u + 1) % C = if u % C + 1 = C then 0 else u % C + 1 := by
  have h1 := Nat.mod_add_div u C
  have h2 := Nat.mod_lt u hC
  split_ifs with h
  · rw [show u + 1 = C * (u / C + 1) by rw [Nat.mul_add, Nat.mul_one]; omega, Nat.mul_mod_right]
  · rw [show u + 1 = (u % C + 1) + C * (u / C) by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]

section
variable (S b T M Wl : ℕ) (W : List Bool) (l : ℕ)

/-- The entry word of block `u` of the transition layer `i`. -/
def entW (i u : ℕ) : List Bool :=
  Component.bitsBE (aw S + 1) (ent S (aw S) (W.take l) (aw S * (2 ^ aw S * i + u)))

theorem length_entW (i u : ℕ) : (entW S W l i u).length = aw S + 1 := Component.length_bitsBE _ _

/-- The words of the canonical loop of layer `i` after `j` blocks. -/
def canIn (m : MS) (i j : ℕ) : MS :=
  { m with
    bad := m.bad || (List.range j).any (fun u =>
      !decide (blkv (aw S) (W.take l) (aw S * (2 ^ aw S * i + u)) < S))
    R := (m.R ++ (List.range j).flatMap (entW S W l i)).drop (j * (aw S + 1))
    v := [], pw := [], r := [], cv := [] }

/-- The state of the canonical loop of layer `i` after `j` blocks. -/
def canAt (m : MS) (i j : ℕ) : MS := atP W l Wl (canIn S W l m i j) (aw S * (2 ^ aw S * i + j))

theorem idle_with {m : MS} (hm : Idle m) (m' : MS) (h1 : m'.x = m.x) (h2 : m'.g1 = m.g1)
    (h3 : m'.g2 = m.g2) (h4 : m'.sc = m.sc) (h5 : m'.c3 = m.c3) (h6 : m'.c4 = m.c4) : Idle m' :=
  ⟨⟨h1 ▸ hm.1.1, h2 ▸ hm.1.2.1, h3 ▸ hm.1.2.2⟩, h4 ▸ hm.2.1, h5 ▸ hm.2.2.1, h6 ▸ hm.2.2.2⟩

theorem run_canonLoop (hS : 0 < S) (hl : l < 2 ^ Wl) (m : MS) (hm : Idle m) (hc2 : m.c2 = [])
    (i : ℕ) :
    run (forN 43 12 canonBody) (G (c0 S b T M Wl W l) (canAt S Wl W l m i 0)) =
      G (c0 S b T M Wl W l) (canAt S Wl W l m i (256 * S)) := by
  refine run_forN_idx 43 12 canonBody (fun j => G (c0 S b T M Wl W l) (canAt S Wl W l m i j))
    (256 * S) (by simp [G_apply, Gl, c0]) (by simp [G_apply, Gl, canAt, canIn, atP, hc2])
    (fun j hj w => ?_)
  simp only [upd43]
  refine Eq.trans (run_canonBody S b T M Wl W l hS hl { canIn S W l m i j with c2 := w }
    (idle_with hm _ rfl rfl rfl rfl rfl rfl) (aw S * (2 ^ aw S * i + j))) ?_
  have hY := length_flatMap_range (entW S W l i) (aw S + 1) (length_entW S W l i) j
  have hp : aw S * (2 ^ aw S * i + j) + aw S = aw S * (2 ^ aw S * i + (j + 1)) := by ring
  congr 1
  simp only [canonS, canAt, canIn, atP, hp]
  congr 1
  · rw [any_range_succ, Bool.or_assoc]
  · rw [drop_push _ _ _ _ _ (by simp [hY]), flatMap_range_succ, Nat.succ_mul]
    rfl

/-- The words of the padded loop of layer `i` after `j` blocks. -/
def padIn (m : MS) (i j : ℕ) : MS :=
  { m with
    bad := m.bad || (List.range j).any (fun u => !decide (entW S W l i u =
      Component.bitsBE (aw S + 1) (blkv (aw S) (W.take l) (aw S * (2 ^ aw S * i + 256 * S + u)))))
    cur := m.cur.drop (j * (aw S + 1))
    v := [], pw := [], r := [] }

/-- The state of the padded loop of layer `i` after `j` blocks. -/
def padAt (m : MS) (i j : ℕ) : MS :=
  atP W l Wl (padIn S W l m i j) (aw S * (2 ^ aw S * i + 256 * S + j))

theorem pad_lt (hS : 0 < S) : 2 ^ aw S - 256 * S ≤ 256 * S := by
  have := pow_tableAddress_lt S hS; unfold aw; omega

theorem run_padLoop (hS : 0 < S) (hl : l < 2 ^ Wl) (m : MS) (hm : Idle m) (hc2 : m.c2 = [])
    (i : ℕ) (hcur : m.cur = (List.range (256 * S)).flatMap (entW S W l i)) :
    run (forN 43 13 padBody) (G (c0 S b T M Wl W l) (padAt S Wl W l m i 0)) =
      G (c0 S b T M Wl W l) (padAt S Wl W l m i (2 ^ aw S - 256 * S)) := by
  have hP := pad_lt S hS
  refine run_forN_idx 43 13 padBody (fun j => G (c0 S b T M Wl W l) (padAt S Wl W l m i j))
    _ (by simp [G_apply, Gl, c0]) (by simp [G_apply, Gl, padAt, padIn, atP, hc2])
    (fun j hj w => ?_)
  have hY := length_flatMap_range (entW S W l i) (aw S + 1) (length_entW S W l i) (256 * S)
  have hjC : j < 256 * S := by omega
  simp only [upd43]
  refine Eq.trans (run_padBody S b T M Wl W l hl { padIn S W l m i j with c2 := w }
    (idle_with hm _ rfl rfl rfl rfl rfl rfl) (aw S * (2 ^ aw S * i + 256 * S + j)) (by
      simp only [padIn, List.length_drop, hcur, hY]
      have : (j + 1) * (aw S + 1) ≤ 256 * S * (aw S + 1) := Nat.mul_le_mul_right _ hjC
      rw [Nat.succ_mul] at this; omega)) ?_
  have hp : aw S * (2 ^ aw S * i + 256 * S + j) + aw S =
      aw S * (2 ^ aw S * i + 256 * S + (j + 1)) := by ring
  congr 1
  simp only [padS, padAt, padIn, atP, hp]
  congr 1
  · simp only [any_range_succ, Bool.or_assoc, hcur,
      flat_drop_take _ _ (length_entW S W l i) _ _ hjC]
  · rw [List.drop_drop, Nat.succ_mul]

/-- The words of the emitting loop after `u` entries, for the register `(range C).flatMap ew`
of the entries `ew v = bitsBE (A + 1) (val v)`. -/
def emIn (val : ℕ → ℕ) (m : MS) (u : ℕ) : MS :=
  { m with
    cur := if u % (256 * S) = 0 then [] else
      ((List.range (256 * S)).flatMap (fun v => Component.bitsBE (aw S + 1) (val v))).drop
        (u % (256 * S) * (aw S + 1))
    tab := (m.tab ++ (List.range u).flatMap (fun v => Component.bitsBE b (val (v % (256 * S)) % 2 ^ b))).drop
      (u * b)
    E := [] }

theorem run_emitLoop (hS : 0 < S) (val : ℕ → ℕ) (hval : ∀ v, val v < 2 ^ (aw S + 1)) (m : MS)
    (hm : Idle m) (hc2 : m.c2 = [])
    (hR : m.R = (List.range (256 * S)).flatMap (fun v => Component.bitsBE (aw S + 1) (val v))) :
    run (forN 43 14 emitBody) (G (c0 S b T M Wl W l) (emIn S b val m 0)) =
      G (c0 S b T M Wl W l) (emIn S b val m (2 ^ b)) := by
  have hC : 0 < 256 * S := by omega
  have hf : ∀ v, (Component.bitsBE (aw S + 1) (val v)).length = aw S + 1 := fun v => Component.length_bitsBE _ _
  set Y := (List.range (256 * S)).flatMap (fun v => Component.bitsBE (aw S + 1) (val v)) with hYdef
  have hY : Y.length = 256 * S * (aw S + 1) := length_flatMap_range _ _ hf _
  refine run_forN_idx 43 14 emitBody (fun u => G (c0 S b T M Wl W l) (emIn S b val m u))
    _ (by simp [G_apply, Gl, c0]) (by simp [G_apply, Gl, emIn, hc2])
    (fun u hu w => ?_)
  have hmod := Nat.mod_lt u hC
  -- the cursor after the refill
  have hrefill : (if (emIn S b val m u).cur = [] then (emIn S b val m u).R else
      (emIn S b val m u).cur) = Y.drop (u % (256 * S) * (aw S + 1)) := by
    simp only [emIn, hR]
    by_cases h0 : u % (256 * S) = 0
    · simp [h0, ← hYdef]
    · have hne : Y.drop (u % (256 * S) * (aw S + 1)) ≠ [] := by
        rw [ne_eq, List.drop_eq_nil_iff, hY, not_le]
        exact Nat.mul_lt_mul_of_pos_right hmod (by omega)
      simp only [h0, ite_false, ← hYdef, hne]
  simp only [upd43]
  refine Eq.trans (run_emitBody S b T M Wl W l { emIn S b val m u with c2 := w }
    (idle_with hm _ rfl rfl rfl rfl rfl rfl) (by
      rw [show (if ({ emIn S b val m u with c2 := w } : MS).cur = [] then
        ({ emIn S b val m u with c2 := w } : MS).R else ({ emIn S b val m u with c2 := w } : MS).cur)
        = (if (emIn S b val m u).cur = [] then (emIn S b val m u).R else (emIn S b val m u).cur)
        from rfl, hrefill, List.length_drop, hY]
      have : (u % (256 * S) + 1) * (aw S + 1) ≤ 256 * S * (aw S + 1) :=
        Nat.mul_le_mul_right _ hmod
      rw [Nat.succ_mul] at this; omega)) ?_
  congr 1
  have e1 : (if ({ emIn S b val m u with c2 := w } : MS).cur = [] then
      ({ emIn S b val m u with c2 := w } : MS).R else ({ emIn S b val m u with c2 := w } : MS).cur)
      = Y.drop (u % (256 * S) * (aw S + 1)) := hrefill
  simp only [emitS, e1]
  have hZ := length_flatMap_range (fun v => Component.bitsBE b (val (v % (256 * S)) % 2 ^ b)) b
    (fun v => Component.length_bitsBE _ _) u
  simp only [emIn]
  congr 1
  · rw [hYdef, flat_drop_take _ _ hf _ _ hmod, drop_replicate_bitsBE,
      Nat.mod_eq_of_lt (hval _), drop_push _ _ _ _ _ (by simp [hZ]),
      flatMap_range_succ, show (u + 1) * b = u * b + b by ring]
  · rw [List.drop_drop, show u % (256 * S) * (aw S + 1) + (aw S + 1) =
      (u % (256 * S) + 1) * (aw S + 1) by ring, succ_mod_cases u _ hC]
    rw [hYdef]
    split_ifs
    all_goals first
      | contradiction
      | omega
      | exact List.drop_eq_nil_of_le (by
          rw [length_flatMap_range _ _ hf]; exact Nat.mul_le_mul_right _ (by omega))
      | rfl

/-- The entry word of output bit `u` from position `p0`. -/
def outW (p0 u : ℕ) : List Bool := Component.bitsBE (aw S + 1) (TableSpec.rd (W.take l) (p0 + u)).toNat

theorem length_outW (p0 u : ℕ) : (outW S W l p0 u).length = aw S + 1 := Component.length_bitsBE _ _

/-- The words of the canonical output loop after `j` bits. -/
def ocIn (m : MS) (p0 j : ℕ) : MS :=
  { m with
    R := (m.R ++ (List.range j).flatMap (outW S W l p0)).drop (j * (aw S + 1))
    r := [] }

def ocAt (m : MS) (p0 j : ℕ) : MS := atP W l Wl (ocIn S W l m p0 j) (p0 + j)

theorem run_outCanonLoop (hl : l < 2 ^ Wl) (m : MS) (hm : Idle m) (hc2 : m.c2 = []) (p0 : ℕ) :
    run (forN 43 12 outCanon) (G (c0 S b T M Wl W l) (ocAt S Wl W l m p0 0)) =
      G (c0 S b T M Wl W l) (ocAt S Wl W l m p0 (256 * S)) := by
  refine run_forN_idx 43 12 outCanon (fun j => G (c0 S b T M Wl W l) (ocAt S Wl W l m p0 j))
    (256 * S) (by simp [G_apply, Gl, c0]) (by simp [G_apply, Gl, ocAt, ocIn, atP, hc2])
    (fun j hj w => ?_)
  simp only [upd43]
  refine Eq.trans (run_outCanon S b T M Wl W l hl { ocIn S W l m p0 j with c2 := w }
    (idle_with hm _ rfl rfl rfl rfl rfl rfl) (p0 + j)) ?_
  have hY := length_flatMap_range (outW S W l p0) (aw S + 1) (length_outW S W l p0) j
  congr 1
  simp only [outCanonS, ocAt, ocIn, atP, Nat.add_assoc]
  congr 1
  rw [drop_push _ _ _ _ _ (by simp [hY]), flatMap_range_succ, Nat.succ_mul]
  rfl

/-- The words of the padded output loop after `j` bits. -/
def opIn (m : MS) (p0 j : ℕ) : MS :=
  { m with
    bad := m.bad || (List.range j).any (fun u => !decide (outW S W l p0 u =
      Component.bitsBE (aw S + 1) (TableSpec.rd (W.take l) (p0 + 256 * S + u)).toNat))
    cur := m.cur.drop (j * (aw S + 1))
    v := [], r := [] }

def opAt (m : MS) (p0 j : ℕ) : MS := atP W l Wl (opIn S W l m p0 j) (p0 + 256 * S + j)

theorem run_outPadLoop (hS : 0 < S) (hl : l < 2 ^ Wl) (m : MS) (hm : Idle m) (hc2 : m.c2 = [])
    (p0 : ℕ) (hcur : m.cur = (List.range (256 * S)).flatMap (outW S W l p0)) :
    run (forN 43 13 outPad) (G (c0 S b T M Wl W l) (opAt S Wl W l m p0 0)) =
      G (c0 S b T M Wl W l) (opAt S Wl W l m p0 (2 ^ aw S - 256 * S)) := by
  have hP := pad_lt S hS
  refine run_forN_idx 43 13 outPad (fun j => G (c0 S b T M Wl W l) (opAt S Wl W l m p0 j))
    _ (by simp [G_apply, Gl, c0]) (by simp [G_apply, Gl, opAt, opIn, atP, hc2])
    (fun j hj w => ?_)
  have hY := length_flatMap_range (outW S W l p0) (aw S + 1) (length_outW S W l p0) (256 * S)
  have hjC : j < 256 * S := by omega
  simp only [upd43]
  refine Eq.trans (run_outPad S b T M Wl W l hl { opIn S W l m p0 j with c2 := w }
    (idle_with hm _ rfl rfl rfl rfl rfl rfl) (p0 + 256 * S + j) (by
      simp only [opIn, List.length_drop, hcur, hY]
      have : (j + 1) * (aw S + 1) ≤ 256 * S * (aw S + 1) := Nat.mul_le_mul_right _ hjC
      rw [Nat.succ_mul] at this; omega)) ?_
  congr 1
  simp only [outPadS, opAt, opIn, atP, Nat.add_assoc]
  congr 1
  · simp only [any_range_succ, Bool.or_assoc, hcur,
      flat_drop_take _ _ (length_outW S W l p0) _ _ hjC, Nat.add_assoc]
  · rw [List.drop_drop, Nat.succ_mul]

end

end TableTM

end AdvancedCryptography.ExpLUT.Arch

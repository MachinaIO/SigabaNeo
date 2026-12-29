import PE.ExpLUT.Impl.TableLayer

/-!
# A layer and the layers (`TableParse` machine)
-/

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.ExpLUTWords SigabaNeo.ComponentMachines.ExpLUTTable
open scoped Prog
open TableSpec

namespace TableTM

section
variable (S b T M Wl : ℕ) (W : List Bool) (l : ℕ)

/-- The words between the blocks: blank scratch. -/
def Rest (m : MS) : Prop :=
  Idle m ∧ m.c2 = [] ∧ m.v = [] ∧ m.pw = [] ∧ m.r = [] ∧ m.cv = [] ∧ m.E = []

/-- A failed canonical block of layer `i`. -/
def canFail (i : ℕ) : Bool :=
  (List.range (256 * S)).any (fun u =>
    !decide (blkv (aw S) (W.take l) (aw S * (2 ^ aw S * i + u)) < S))

/-- A failed padded block of layer `i`. -/
def padFail (i : ℕ) : Bool :=
  (List.range (2 ^ aw S - 256 * S)).any (fun u => !decide (entW S W l i u =
    Component.bitsBE (aw S + 1) (blkv (aw S) (W.take l) (aw S * (2 ^ aw S * i + 256 * S + u)))))

/-- The register after a layer. -/
def regY (val : ℕ → ℕ) : List Bool :=
  (List.range (256 * S)).flatMap (fun v => Component.bitsBE (aw S + 1) (val v))

/-- The cursor after the emitted entries of a layer. -/
def curE (val : ℕ → ℕ) : List Bool :=
  if 2 ^ b % (256 * S) = 0 then [] else (regY S val).drop (2 ^ b % (256 * S) * (aw S + 1))

/-- The emitted entries of a layer. -/
def emitted (val : ℕ → ℕ) : List Bool :=
  (List.range (2 ^ b)).flatMap (fun v => Component.bitsBE b (val (v % (256 * S)) % 2 ^ b))

/-- The entry values of the transition layer `i`. -/
def entV (i : ℕ) : ℕ → ℕ := fun u => ent S (aw S) (W.take l) (aw S * (2 ^ aw S * i + u))

/-- The words after the transition layer `i`. -/
def layerOut (m : MS) (i : ℕ) : MS :=
  { m with
    bad := m.bad || canFail S W l i || padFail S W l i
    R := regY S (entV S W l i)
    cur := curE S b (entV S W l i)
    tab := (m.tab ++ emitted S b (entV S W l i)).drop (2 ^ b * b) }

theorem run_layerBody (hS : 0 < S) (hl : l < 2 ^ Wl) (m : MS) (hm : Rest m)
    (hR : m.R.length = 256 * S * (aw S + 1)) (i : ℕ) :
    run layerBody (G (c0 S b T M Wl W l) (atP W l Wl m (aw S * (2 ^ aw S * i)))) =
      G (c0 S b T M Wl W l) (atP W l Wl (layerOut S b W l m i) (aw S * (2 ^ aw S * (i + 1)))) := by
  obtain ⟨hI, hc2, hv, hpw, hr, hcv, hE⟩ := hm
  have hCP : 256 * S ≤ 2 ^ aw S := le_pow_tableAddress S
  have hY := length_flatMap_range (entW S W l i) (aw S + 1) (length_entW S W l i) (256 * S)
  have hdrop : List.drop (256 * S * (aw S + 1)) (m.R ++ (List.range (256 * S)).flatMap (entW S W l i))
      = (List.range (256 * S)).flatMap (entW S W l i) := by rw [← hR]; exact List.drop_left
  have hdrop' : List.drop (256 * S * (aw S + 1)) (m.R ++ (List.range (256 * S)).flatMap
      (fun v => Component.bitsBE (aw S + 1) (ent S (aw S) (W.take l) (aw S * (2 ^ aw S * i + v))))) =
      (List.range (256 * S)).flatMap
      (fun v => Component.bitsBE (aw S + 1) (ent S (aw S) (W.take l) (aw S * (2 ^ aw S * i + v)))) := hdrop
  have e0 : atP W l Wl m (aw S * (2 ^ aw S * i)) = canAt S Wl W l m i 0 := by
    obtain ⟨⟩ := m
    simp only at hv hpw hr hcv
    subst hv hpw hr hcv
    simp [canAt, canIn, atP]
  set m' : MS := { canIn S W l m i (256 * S) with cur := (List.range (256 * S)).flatMap (entW S W l i) }
    with hm'
  have e1 : ({ canAt S Wl W l m i (256 * S) with cur := (canAt S Wl W l m i (256 * S)).R } : MS) =
      padAt S Wl W l m' i 0 := by
    simp [canAt, canIn, padAt, padIn, atP, hm', hdrop]
  set m'' : MS := { padAt S Wl W l m' i (2 ^ aw S - 256 * S) with cur := [] } with hm''
  have e2 : m'' = emIn S b (entV S W l i) m'' 0 := by
    simp [hm'', emIn, padAt, padIn, canIn, atP, hm', hE]
  have hI' : Idle m' := idle_with hI _ rfl rfl rfl rfl rfl rfl
  have hI'' : Idle m'' := idle_with hI _ rfl rfl rfl rfl rfl rfl
  simp only [layerBody, seqs, run_seq]
  rw [e0, run_canonLoop S b T M Wl W l hS hl m hI hc2 i, run_cp35, e1,
    run_padLoop S b T M Wl W l hS hl m' hI' hc2 i rfl, run_clr35]
  rw [show ({ padAt S Wl W l m' i (2 ^ aw S - 256 * S) with cur := [] } : MS) = m'' from rfl, e2,
    run_emitLoop S b T M Wl W l hS (entV S W l i) (fun v => by
      have : ent S (aw S) (W.take l) (aw S * (2 ^ aw S * i + v)) < S := Nat.mod_lt _ hS
      have : S < 2 ^ (aw S + 1) := by rw [pow_succ]; omega
      simp only [entV]; omega) m'' hI'' hc2 (by exact hdrop)]
  congr 1
  have hp : aw S * (2 ^ aw S * i + 256 * S + (2 ^ aw S - 256 * S)) =
        aw S * (2 ^ aw S * (i + 1)) := by
    congr 1; rw [Nat.mul_add, Nat.mul_one]; omega
  simp [emIn, hm'', padAt, padIn, canIn, atP, hm', layerOut, hp, hv, hpw, hr, hcv, hE, curE,
    emitted, regY, canFail, padFail, entV, entW, Bool.or_assoc, hdrop']
  exact hdrop

/-- The words after `i` transition layers. -/
def lay (m : MS) : ℕ → MS
  | 0 => m
  | i + 1 => layerOut S b W l (lay m i) i

theorem lay_rest (m : MS) (hm : Rest m) : ∀ i, Rest (lay S b W l m i)
  | 0 => hm
  | i + 1 => by
    have h := lay_rest m hm i
    exact ⟨idle_with h.1 _ rfl rfl rfl rfl rfl rfl, h.2⟩

theorem lay_c1 (m : MS) : ∀ i, (lay S b W l m i).c1 = m.c1
  | 0 => rfl
  | i + 1 => lay_c1 m i

theorem length_regY (val : ℕ → ℕ) : (regY S val).length = 256 * S * (aw S + 1) :=
  length_flatMap_range _ _ (fun _ => Component.length_bitsBE _ _) _

theorem lay_R (m : MS) (hR : m.R.length = 256 * S * (aw S + 1)) :
    ∀ i, (lay S b W l m i).R.length = 256 * S * (aw S + 1)
  | 0 => hR
  | i + 1 => length_regY S _

theorem lay_bad (m : MS) : ∀ i, (lay S b W l m i).bad =
    (m.bad || (List.range i).any (fun i' => canFail S W l i' || padFail S W l i'))
  | 0 => by simp [lay]
  | i + 1 => by
    simp only [lay, layerOut, lay_bad m i, any_range_succ, Bool.or_assoc]

theorem length_emitted (val : ℕ → ℕ) : (emitted S b val).length = 2 ^ b * b :=
  length_flatMap_range _ _ (fun _ => Component.length_bitsBE _ _) _

theorem lay_tab (m : MS) : ∀ i, (lay S b W l m i).tab =
    (m.tab ++ (List.range i).flatMap (fun i' => emitted S b (entV S W l i'))).drop (i * (2 ^ b * b))
  | 0 => by simp [lay]
  | i + 1 => by
    have hZ := length_flatMap_range (fun i' => emitted S b (entV S W l i')) _
      (fun _ => length_emitted S b _) i
    simp only [lay, layerOut, lay_tab m i]
    rw [drop_push _ _ _ _ _ (by simp [hZ]), flatMap_range_succ, Nat.succ_mul]

theorem run_layers (hS : 0 < S) (hl : l < 2 ^ Wl) (m : MS) (hm : Rest m) (hc1 : m.c1 = [])
    (hR : m.R.length = 256 * S * (aw S + 1)) :
    run layers (G (c0 S b T M Wl W l) (atP W l Wl m 0)) =
      G (c0 S b T M Wl W l) (atP W l Wl (lay S b W l m (T - 1)) (aw S * (2 ^ aw S * (T - 1)))) := by
  have e0 : atP W l Wl m 0 = atP W l Wl (lay S b W l m 0) (aw S * (2 ^ aw S * 0)) := by simp [lay]
  rw [layers, e0]
  refine run_forN_idx 42 15 layerBody
    (fun i => G (c0 S b T M Wl W l) (atP W l Wl (lay S b W l m i) (aw S * (2 ^ aw S * i))))
    _ (by simp [G_apply, Gl, c0]) (by simp [G_apply, Gl, atP, lay_c1, hc1]) (fun j hj w => ?_)
  simp only [upd42]
  have hr := lay_rest S b W l m hm j
  exact run_layerBody S b T M Wl W l hS hl { lay S b W l m j with c1 := w }
    ⟨idle_with hr.1 _ rfl rfl rfl rfl rfl rfl, hr.2⟩ (lay_R S b W l m hR j) j

/-- The entry values of the output layer from `p0`. -/
def outV (p0 : ℕ) : ℕ → ℕ := fun u => (TableSpec.rd (W.take l) (p0 + u)).toNat

/-- A failed padded output bit. -/
def opFail (p0 : ℕ) : Bool :=
  (List.range (2 ^ aw S - 256 * S)).any (fun u => !decide (outW S W l p0 u =
    Component.bitsBE (aw S + 1) (TableSpec.rd (W.take l) (p0 + 256 * S + u)).toNat))

/-- The words after the output layer. -/
def outOut (m : MS) (p0 : ℕ) : MS :=
  { m with
    bad := m.bad || opFail S W l p0
    R := regY S (outV W l p0)
    cur := curE S b (outV W l p0)
    tab := (m.tab ++ emitted S b (outV W l p0)).drop (2 ^ b * b) }

theorem run_outLayer (hS : 0 < S) (hl : l < 2 ^ Wl) (m : MS) (hm : Rest m)
    (hR : m.R.length = 256 * S * (aw S + 1)) (p0 : ℕ) :
    run outLayer (G (c0 S b T M Wl W l) (atP W l Wl m p0)) =
      G (c0 S b T M Wl W l) (atP W l Wl (outOut S b W l m p0) (p0 + 2 ^ aw S)) := by
  obtain ⟨hI, hc2, hv, hpw, hr, hcv, hE⟩ := hm
  have hCP : 256 * S ≤ 2 ^ aw S := le_pow_tableAddress S
  have hdrop : List.drop (256 * S * (aw S + 1)) (m.R ++ (List.range (256 * S)).flatMap (outW S W l p0))
      = (List.range (256 * S)).flatMap (outW S W l p0) := by rw [← hR]; exact List.drop_left
  have hdrop' : List.drop (256 * S * (aw S + 1)) (m.R ++ (List.range (256 * S)).flatMap
      (fun v => Component.bitsBE (aw S + 1) (TableSpec.rd (W.take l) (p0 + v)).toNat)) =
      (List.range (256 * S)).flatMap
      (fun v => Component.bitsBE (aw S + 1) (TableSpec.rd (W.take l) (p0 + v)).toNat) := hdrop
  have e0 : atP W l Wl m p0 = ocAt S Wl W l m p0 0 := by
    obtain ⟨⟩ := m
    simp only at hr
    subst hr
    simp [ocAt, ocIn, atP]
  set m' : MS := { ocIn S W l m p0 (256 * S) with cur := (List.range (256 * S)).flatMap (outW S W l p0) }
    with hm'
  have e1 : ({ ocAt S Wl W l m p0 (256 * S) with cur := (ocAt S Wl W l m p0 (256 * S)).R } : MS) =
      opAt S Wl W l m' p0 0 := by
    simp [ocAt, ocIn, opAt, opIn, atP, hm', hdrop, hv]
  set m'' : MS := { opAt S Wl W l m' p0 (2 ^ aw S - 256 * S) with cur := [] } with hm''
  have e2 : m'' = emIn S b (outV W l p0) m'' 0 := by
    simp [hm'', emIn, opAt, opIn, ocIn, atP, hm', hE, hv, hpw, hr, hcv]
  have hI' : Idle m' := idle_with hI _ rfl rfl rfl rfl rfl rfl
  have hI'' : Idle m'' := idle_with hI _ rfl rfl rfl rfl rfl rfl
  simp only [outLayer, seqs, run_seq]
  rw [e0, run_outCanonLoop S b T M Wl W l hl m hI hc2 p0, run_cp35, e1,
    run_outPadLoop S b T M Wl W l hS hl m' hI' hc2 p0 rfl, run_clr35]
  rw [show ({ opAt S Wl W l m' p0 (2 ^ aw S - 256 * S) with cur := [] } : MS) = m'' from rfl, e2,
    run_emitLoop S b T M Wl W l hS (outV W l p0) (fun v => by
      have := Bool.toNat_le (TableSpec.rd (W.take l) (p0 + v))
      have : 2 ≤ 2 ^ (aw S + 1) := Nat.le_self_pow (by omega) 2
      simp only [outV]; omega) m'' hI'' hc2 (by exact hdrop)]
  congr 1
  have hp : p0 + 256 * S + (2 ^ aw S - 256 * S) = p0 + 2 ^ aw S := by omega
  simp [emIn, hm'', opAt, opIn, ocIn, atP, hm', outOut, hp, hv, hpw, hr, hcv, hE, curE,
    emitted, regY, opFail, outV, outW, hdrop']
  exact hdrop

end

end TableTM

end AdvancedCryptography.ExpLUT.Arch

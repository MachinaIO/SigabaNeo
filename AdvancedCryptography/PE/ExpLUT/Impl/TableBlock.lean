import PE.ExpLUT.Impl.TableLoops

/-!
# Reading a block and dividing it (`TableParse` machine)

`run_blockRead`: the `A` bits from the current position, least significant first, as a word of
`A + 1` bits; `run_divide`: the remainder modulo `S` by long division; `run_checkV`.
-/

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.Words SigabaNeo.ComponentMachines.TableLoops
open scoped Prog
open TableSpec

namespace TableTM

theorem blkv_succ (j : ℕ) (w : List Bool) (p : ℕ) :
    blkv (j + 1) w p = blkv j w p + (TableSpec.rd w (p + j)).toNat * 2 ^ j := by
  simp only [blkv, Finset.sum_range_succ]

theorem blkv_lt : ∀ (j : ℕ) (w : List Bool) (p : ℕ), blkv j w p < 2 ^ j
  | 0, _, _ => by simp [blkv]
  | j + 1, w, p => by
    rw [blkv_succ, pow_succ]
    have := blkv_lt j w p
    have : (TableSpec.rd w (p + j)).toNat ≤ 1 := Bool.toNat_le _
    nlinarith

theorem bitsBE_zero'' (w : ℕ) : Component.bitsBE w 0 = List.replicate w false := by
  rw [Component.bitsBE, show (Nat.testBit 0) = fun _ => false from funext Nat.zero_testBit]
  simp

theorem bitsBE_one (A : ℕ) : Component.bitsBE (A + 1) 1 = List.replicate A false ++ [true] := by
  refine (eq_bitsBE (by simp) ?_).symm
  have h := bitsVal_rep_append A []
  rw [List.append_nil] at h
  rw [bitsVal_append_one, h]; rfl

/-- Doubling a word whose value is below half its range. -/
theorem shl_bitsBE {n x : ℕ} (hx : 2 * x < 2 ^ (n + 1)) :
    (Component.bitsBE (n + 1) x ++ [false]).tail = Component.bitsBE (n + 1) (2 * x) := by
  have hx' : x < 2 ^ n := by rw [pow_succ] at hx; omega
  rw [bitsBE_succ, Nat.testBit_eq_false_of_lt hx', List.cons_append, List.tail_cons]
  refine eq_bitsBE (by simp [Component.length_bitsBE]) ?_
  rw [bitsVal_append_one, bitsVal_bitsBE, Nat.mod_eq_of_lt hx']; rfl

/-- Shifting a bit into a word whose value is below half its range. -/
theorem push_bitsBE {n x : ℕ} (g : Bool) (hx : 2 * x + 1 < 2 ^ (n + 1)) :
    (Component.bitsBE (n + 1) x ++ [g]).tail = Component.bitsBE (n + 1) (2 * x + g.toNat) := by
  have hx' : x < 2 ^ n := by rw [pow_succ] at hx; omega
  rw [bitsBE_succ, Nat.testBit_eq_false_of_lt hx', List.cons_append, List.tail_cons]
  refine eq_bitsBE (by simp [Component.length_bitsBE]) ?_
  rw [bitsVal_append_one, bitsVal_bitsBE, Nat.mod_eq_of_lt hx']

theorem add_bitsBE {n x y : ℕ} (h : x + y < 2 ^ n) :
    (carryOp addBit (Component.bitsBE n x) (Component.bitsBE n y)).2 = Component.bitsBE n (x + y) := by
  have hx : x < 2 ^ n := by omega
  have hy : y < 2 ^ n := by omega
  refine eq_bitsBE (by simp [Component.length_bitsBE]) ?_
  rw [bitsVal_carryOp_add (by simp [Component.length_bitsBE]) (by
    rw [bitsVal_bitsBE, bitsVal_bitsBE, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy,
      Component.length_bitsBE]; exact h), bitsVal_bitsBE, bitsVal_bitsBE, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hy]

theorem length_condSubF (r q : List Bool) : (condSubF r q).length = r.length := by
  unfold condSubF; split_ifs <;> simp

/-- The conditional subtraction on encodings. -/
theorem condSubF_bitsBE {n y q : ℕ} (hq : q < 2 ^ n) (hy : y < 2 * q) :
    condSubF (Component.bitsBE (n + 1) y) (Component.bitsBE (n + 1) q) = Component.bitsBE (n + 1) (y % q) := by
  have hy' : y < 2 ^ (n + 1) := by rw [pow_succ]; omega
  have hq' : q < 2 ^ (n + 1) := by rw [pow_succ]; omega
  have hlen : (Component.bitsBE (n + 1) y).length = (Component.bitsBE (n + 1) q).length := by
    simp [Component.length_bitsBE]
  have vy : bitsVal (Component.bitsBE (n + 1) y) = y := by rw [bitsVal_bitsBE, Nat.mod_eq_of_lt hy']
  have vq : bitsVal (Component.bitsBE (n + 1) q) = q := by rw [bitsVal_bitsBE, Nat.mod_eq_of_lt hq']
  have hdl : (carryOp subBit (Component.bitsBE (n + 1) y) (Component.bitsBE (n + 1) q)).2.length = n + 1 := by
    simp [Component.length_bitsBE]
  unfold condSubF
  by_cases hle : q ≤ y
  · have hv := bitsVal_carryOp_sub_of_le hlen (by rw [vy, vq]; exact hle)
    rw [vy, vq] at hv
    have hs : hd (carryOp subBit (Component.bitsBE (n + 1) y) (Component.bitsBE (n + 1) q)).2 = false := by
      rw [Bool.eq_false_iff, ne_eq, hd_eq_true_iff hdl]; omega
    rw [hs, if_neg (by simp)]
    refine eq_bitsBE hdl ?_
    rw [hv, Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]
  · have hv := bitsVal_carryOp_sub_of_lt hlen (by rw [vy, vq]; omega)
    rw [vy, vq, Component.length_bitsBE] at hv
    have hs : hd (carryOp subBit (Component.bitsBE (n + 1) y) (Component.bitsBE (n + 1) q)).2 = true := by
      rw [hd_eq_true_iff hdl]; omega
    rw [hs, if_pos rfl, Nat.mod_eq_of_lt (by omega)]

theorem bitsBE_inj {n x y : ℕ} (hx : x < 2 ^ n) (hy : y < 2 ^ n) :
    Component.bitsBE n x = Component.bitsBE n y ↔ x = y := by
  constructor
  · intro h
    have := congrArg bitsVal h
    rwa [bitsVal_bitsBE, bitsVal_bitsBE, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  · rintro rfl; rfl

theorem run_clr36 (c : Cs) (m : MS) : run (clr 36) (G c m) = G c { m with v := [] } := by gsimp
theorem run_clr37 (c : Cs) (m : MS) : run (clr 37) (G c m) = G c { m with pw := [] } := by gsimp
theorem run_clr38 (c : Cs) (m : MS) : run (clr 38) (G c m) = G c { m with r := [] } := by gsimp
theorem run_clr35 (c : Cs) (m : MS) : run (clr 35) (G c m) = G c { m with cur := [] } := by gsimp

section
variable (S b T M Wl : ℕ) (W : List Bool) (l : ℕ)

/-- One bit of a block on the stream. -/
theorem bitS_atP (hl : l < 2 ^ Wl) (m : MS) (q : ℕ) :
    bitS (c0 S b T M Wl W l) (atP W l Wl m q) =
      atP W l Wl { m with
        v := if TableSpec.rd (W.take l) q then (carryOp addBit m.v m.pw).2 else m.v
        pw := (m.pw ++ [false]).tail } (q + 1) := by
  unfold bitS
  rw [rdS_atP _ W l Wl hl rfl rfl m q]
  rfl

/-- The block reading after `j` bits. -/
def brAt (m : MS) (p j : ℕ) : MS :=
  atP W l Wl { m with
    v := Component.bitsBE (aw S + 1) (blkv j (W.take l) p)
    pw := Component.bitsBE (aw S + 1) (2 ^ j) } (p + j)

theorem bitS_brAt (hl : l < 2 ^ Wl) (m : MS) (p j : ℕ) (hj : j < aw S) :
    bitS (c0 S b T M Wl W l) (brAt S Wl W l m p j) = brAt S Wl W l m p (j + 1) := by
  rw [brAt, bitS_atP S b T M Wl W l hl, brAt, blkv_succ, ← Nat.add_assoc]
  have h1 := blkv_lt j (W.take l) p
  have h2 : 2 ^ j < 2 ^ aw S := Nat.pow_lt_pow_right (by norm_num) hj
  have h3 : 2 ^ aw S < 2 ^ (aw S + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  congr 2
  · dsimp only
    split_ifs with h
    · rw [add_bitsBE (by omega), h]; simp
    · rw [Bool.not_eq_true] at h; rw [h]; simp
  · dsimp only
    rw [shl_bitsBE (by rw [pow_succ]; omega), pow_succ, Nat.mul_comm]

/-- The fields read by `rd` are blank. -/
def Clean (m : MS) : Prop := m.x = [] ∧ m.g1 = [] ∧ m.g2 = []

theorem run_blockRead (hl : l < 2 ^ Wl) (m : MS) (hm : Clean m) (hc3 : m.c3 = []) (p : ℕ) :
    run blockRead (G (c0 S b T M Wl W l) (atP W l Wl m p)) =
      G (c0 S b T M Wl W l) (brAt S Wl W l m p (aw S)) := by
  have e1 : run (cp 37 10) (run (cp 36 9) (G (c0 S b T M Wl W l) (atP W l Wl m p))) =
      G (c0 S b T M Wl W l) (brAt S Wl W l m p 0) := by
    simp only [brAt, blkv, Finset.range_zero, Finset.sum_empty, pow_zero, bitsBE_zero'',
      bitsBE_one, Nat.add_zero]
    gsimp
    rfl
  simp only [blockRead, seqs, run_seq]
  rw [e1, run_forN44 8 bitBody _ (bitS (c0 S b T M Wl W l)) Clean
    (fun a w ha => (run_bitBody _ { a with c3 := w } ha.1 ha.2.1 ha.2.2).trans rfl) (fun a ha => ha) _
    (by simpa [brAt, atP] using hc3) (by simpa [brAt, atP, Clean] using hm)]
  have h8 : (G (c0 S b T M Wl W l) (brAt S Wl W l m p 0) 8).length = aw S := by
    simp [G_apply, Gl, c0]
  rw [h8, iterate_closed _ _ _ (fun j hj => bitS_brAt S b T M Wl W l hl m p j hj)]
  simp only [brAt, atP, hc3]

/-- The long division after `j` rounds. -/
def dvAt (m : MS) (j : ℕ) : MS :=
  { m with r := Component.bitsBE (aw S + 1) (bitsVal (m.v.take j) % S), cv := m.v.drop j }

theorem divS_dvAt (hS : 0 < S) (m : MS) (j : ℕ) (hj : j < m.v.length) :
    divS (c0 S b T M Wl W l) (dvAt S m j) = dvAt S m (j + 1) := by
  have hSA : S < 2 ^ aw S := by have := le_pow_tableAddress S; unfold aw; omega
  have hx := Nat.mod_lt (bitsVal (m.v.take j)) hS
  unfold divS dvAt
  simp only [c0]
  congr 1
  · rw [push_bitsBE _ (by rw [pow_succ]; omega), condSubF_bitsBE hSA (by
      have := Bool.toNat_le (hd (m.v.drop j)); omega), bitsVal_take_succ hj]
    congr 1
    simp [Nat.add_mod, Nat.mul_mod]
  · rw [List.tail_drop]

theorem run_divide (hS : 0 < S) (m : MS) (hv : m.v.length = aw S + 1) (hsc : m.sc = [])
    (hc3 : m.c3 = []) :
    run divide (G (c0 S b T M Wl W l) m) =
      G (c0 S b T M Wl W l) { m with r := Component.bitsBE (aw S + 1) (bitsVal m.v % S), cv := [] } := by
  have e1 : run (cp 39 36) (run (cp 38 9) (G (c0 S b T M Wl W l) m)) =
      G (c0 S b T M Wl W l) (dvAt S m 0) := by
    simp only [dvAt, List.take_zero, bitsVal_nil, Nat.zero_mod, bitsBE_zero'', List.drop_zero]
    gsimp
    rfl
  rw [show divide = cp 38 9 ⨾ (cp 39 36 ⨾ forN 44 7 (seqs (push 38 39) [tl 39, condSub 38 11 41]))
    from rfl, run_seq, run_seq]
  rw [e1, run_forN44 7 _ _ (divS (c0 S b T M Wl W l))
    (fun a => a.sc = [] ∧ a.r.length = aw S + 1)
    (fun a w ha => (run_divBody _ { a with c3 := w } ha.1 (by simp [ha.2, c0, Component.length_bitsBE])).trans rfl)
    (fun a ha => ⟨ha.1, by simp [divS, length_condSubF, ha.2]⟩) _
    (by simpa [dvAt] using hc3) (by simp [dvAt, hsc, Component.length_bitsBE])]
  have h7 : (G (c0 S b T M Wl W l) (dvAt S m 0) 7).length = aw S + 1 := by
    simp [G_apply, Gl, c0]
  rw [h7, ← hv, iterate_closed _ _ _ (fun j hj => divS_dvAt S b T M Wl W l hS m j hj)]
  simp only [dvAt, hc3]
  rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega), hv]

/-- A canonical block at `p`: the check `V < S` and the entry `V mod S` into `R`. -/
def canonS (m : MS) (p : ℕ) : MS :=
  atP W l Wl { m with
    bad := m.bad || !decide (blkv (aw S) (W.take l) p < S)
    R := (m.R ++ Component.bitsBE (aw S + 1) (blkv (aw S) (W.take l) p % S)).drop (aw S + 1)
    v := [], pw := [], r := [], cv := [] } (p + aw S)

/-- The blank scratch fields of the main phase. -/
def Idle (m : MS) : Prop := Clean m ∧ m.sc = [] ∧ m.c3 = [] ∧ m.c4 = []

theorem run_canonBody (hS : 0 < S) (hl : l < 2 ^ Wl) (m : MS) (hm : Idle m) (p : ℕ) :
    run canonBody (G (c0 S b T M Wl W l) (atP W l Wl m p)) =
      G (c0 S b T M Wl W l) (canonS S Wl W l m p) := by
  obtain ⟨hc, hsc, hc3, hc4⟩ := hm
  obtain ⟨V, hVdef⟩ : ∃ V, blkv (aw S) (W.take l) p = V := ⟨_, rfl⟩
  have hV : V < 2 ^ aw S := hVdef ▸ blkv_lt _ _ _
  have hV' : V < 2 ^ (aw S + 1) := lt_of_lt_of_le hV (Nat.pow_le_pow_right (by norm_num) (by omega))
  simp only [canonBody, seqs, run_seq]
  rw [run_blockRead S b T M Wl W l hl m hc hc3 p,
    run_divide S b T M Wl W l hS _ (by simp [brAt, atP, Component.length_bitsBE]) (by simpa [brAt, atP])
      (by simpa [brAt, atP]),
    run_checkV _ _ (by simpa [brAt, atP] using hc.2.1), run_storeR _ _ (by simpa [brAt, atP]),
    run_clr36, run_clr37]
  have e1 : bitsVal (Component.bitsBE (aw S + 1) V) = V := by rw [bitsVal_bitsBE, Nat.mod_eq_of_lt hV']
  have e2 : decide (Component.bitsBE (aw S + 1) (V % S) = Component.bitsBE (aw S + 1) V) = decide (V < S) := by
    rw [decide_eq_decide, bitsBE_inj (lt_of_le_of_lt (Nat.mod_le _ _) hV') hV',
      Nat.mod_eq_iff_lt (by omega)]
  simp only [brAt, atP, canonS, hVdef, e1, e2, Component.length_bitsBE]

end

end TableTM

end AdvancedCryptography.ExpLUT.Arch

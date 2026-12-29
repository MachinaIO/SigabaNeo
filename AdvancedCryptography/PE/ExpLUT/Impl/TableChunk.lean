import PE.ExpLUT.Impl.TableBlock

/-!
# Chunks of the cursor, padded blocks and emitted entries (`TableParse` machine)
-/

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.ExpLUTWords SigabaNeo.ComponentMachines.ExpLUTTable
open scoped Prog
open TableSpec

namespace TableTM

theorem chunk_step (r0 cur0 : List Bool) (j : ℕ) (hj : j < cur0.length) :
    ((r0 ++ cur0.take j).drop j ++ [hd (cur0.drop j)]).tail =
      (r0 ++ cur0.take (j + 1)).drop (j + 1) := by
  rw [List.drop_eq_getElem_cons hj, hd_cons, List.take_add_one, List.getElem?_eq_getElem hj,
    Option.toList_some, ← List.append_assoc, ← List.tail_drop,
    List.drop_append_of_le_length (l₁ := r0 ++ cur0.take j) (l₂ := [cur0[j]])
      (by simp only [List.length_append, List.length_take]; omega)]

theorem iterate_closed' {α : Type} (f : α → α) (g : ℕ → α) (n : ℕ) (a : α) (h0 : g 0 = a)
    (hs : ∀ j < n, f (g j) = g (j + 1)) : f^[n] a = g n := by
  rw [← h0]; exact iterate_closed f g n hs

section
variable (S b T M Wl : ℕ) (W : List Bool) (l : ℕ)

theorem run_chunk38 (m : MS) (hx : m.x = []) (hc3 : m.c3 = []) (hlen : aw S + 1 ≤ m.cur.length) :
    run (chunk 38) (G (c0 S b T M Wl W l) m) =
      G (c0 S b T M Wl W l) { m with
        cur := m.cur.drop (aw S + 1)
        r := (m.r ++ m.cur.take (aw S + 1)).drop (aw S + 1) } := by
  rw [chunk, run_forN44 7 _ _ (fun a => { a with cur := a.cur.tail, r := (a.r ++ [hd a.cur]).tail })
    (fun a => a.x = []) (fun a w ha => (run_chunk38Body _ { a with c3 := w } ha).trans rfl)
    (fun a ha => ha) m hc3 hx]
  have h7 : (G (c0 S b T M Wl W l) m 7).length = aw S + 1 := by simp [G_apply, Gl, c0]
  rw [h7, iterate_closed' _ (fun j => { m with
    cur := m.cur.drop j
    r := (m.r ++ m.cur.take j).drop j }) _ m (by simp) (fun j hj => by
      simp only [List.tail_drop, chunk_step m.r m.cur j (by omega)])]
  simp only [hc3]

theorem run_chunk40 (m : MS) (hx : m.x = []) (hc3 : m.c3 = []) (hlen : aw S + 1 ≤ m.cur.length) :
    run (chunk 40) (G (c0 S b T M Wl W l) m) =
      G (c0 S b T M Wl W l) { m with
        cur := m.cur.drop (aw S + 1)
        E := (m.E ++ m.cur.take (aw S + 1)).drop (aw S + 1) } := by
  rw [chunk, run_forN44 7 _ _ (fun a => { a with cur := a.cur.tail, E := (a.E ++ [hd a.cur]).tail })
    (fun a => a.x = []) (fun a w ha => (run_chunk40Body _ { a with c3 := w } ha).trans rfl)
    (fun a ha => ha) m hc3 hx]
  have h7 : (G (c0 S b T M Wl W l) m 7).length = aw S + 1 := by simp [G_apply, Gl, c0]
  rw [h7, iterate_closed' _ (fun j => { m with
    cur := m.cur.drop j
    E := (m.E ++ m.cur.take j).drop j }) _ m (by simp) (fun j hj => by
      simp only [List.tail_drop, chunk_step m.E m.cur j (by omega)])]
  simp only [hc3]

theorem run_cp38 (m : MS) : run (cp 38 9) (G (c0 S b T M Wl W l) m) =
    G (c0 S b T M Wl W l) { m with r := List.replicate (aw S + 1) false } := by gsimp; rfl
theorem run_cp36 (m : MS) : run (cp 36 9) (G (c0 S b T M Wl W l) m) =
    G (c0 S b T M Wl W l) { m with v := List.replicate (aw S + 1) false } := by gsimp; rfl
theorem run_cp40 (m : MS) : run (cp 40 16) (G (c0 S b T M Wl W l) m) =
    G (c0 S b T M Wl W l) { m with E := List.replicate b false } := by gsimp; rfl
theorem run_cp35 (m : MS) : run (cp 35 34) (G (c0 S b T M Wl W l) m) =
    G (c0 S b T M Wl W l) { m with cur := m.R } := by gsimp
theorem run_push38 (m : MS) : run (push 38 29) (G (c0 S b T M Wl W l) m) =
    G (c0 S b T M Wl W l) { m with r := (m.r ++ [m.x1]).tail } := by gsimp; rfl
theorem run_push36 (m : MS) : run (push 36 29) (G (c0 S b T M Wl W l) m) =
    G (c0 S b T M Wl W l) { m with v := (m.v ++ [m.x1]).tail } := by gsimp; rfl

theorem run_rd_atP (hl : l < 2 ^ Wl) (m : MS) (hm : Clean m) (p : ℕ) :
    run rd (G (c0 S b T M Wl W l) (atP W l Wl m p)) = G (c0 S b T M Wl W l) (atP W l Wl m (p + 1)) := by
  rw [run_rd _ (atP W l Wl m p) hm.1 hm.2.1 hm.2.2, rdS_atP _ W l Wl hl rfl rfl m p]

/-- A padded block at `p` against the next entry of the cursor. -/
def padS (m : MS) (p : ℕ) : MS :=
  atP W l Wl { m with
    bad := m.bad || !decide (m.cur.take (aw S + 1) =
      Component.bitsBE (aw S + 1) (blkv (aw S) (W.take l) p))
    cur := m.cur.drop (aw S + 1)
    v := [], pw := [], r := [] } (p + aw S)

theorem run_padBody (hl : l < 2 ^ Wl) (m : MS) (hm : Idle m) (p : ℕ)
    (hcur : aw S + 1 ≤ m.cur.length) :
    run padBody (G (c0 S b T M Wl W l) (atP W l Wl m p)) =
      G (c0 S b T M Wl W l) (padS S Wl W l m p) := by
  obtain ⟨hc, hsc, hc3, hc4⟩ := hm
  simp only [padBody, seqs, run_seq]
  rw [run_blockRead S b T M Wl W l hl m hc hc3 p, run_cp38,
    run_chunk38 S b T M Wl W l _ (by simpa [brAt, atP] using hc.1) (by simpa [brAt, atP])
      (by simpa [brAt, atP]),
    run_checkV _ _ (by simpa [brAt, atP] using hc.2.1), run_clr38, run_clr36, run_clr37]
  simp only [brAt, atP, padS, List.drop_left' (List.length_replicate (n := aw S + 1) (a := false))]

/-- One emitted entry. -/
def emitS (m : MS) : MS :=
  { m with
    cur := (if m.cur = [] then m.R else m.cur).drop (aw S + 1)
    tab := (m.tab ++ (List.replicate b false ++
      (if m.cur = [] then m.R else m.cur).take (aw S + 1)).drop (aw S + 1)).drop b
    E := [] }

theorem run_emitBody (m : MS) (hm : Idle m)
    (hcur : aw S + 1 ≤ (if m.cur = [] then m.R else m.cur).length) :
    run emitBody (G (c0 S b T M Wl W l) m) = G (c0 S b T M Wl W l) (emitS S b m) := by
  obtain ⟨hc, hsc, hc3, hc4⟩ := hm
  simp only [emitBody, seqs, run_seq]
  rw [run_refill, run_cp40, run_chunk40 S b T M Wl W l
    { m with cur := if m.cur = [] then m.R else m.cur, E := List.replicate b false } hc.1 hc3 hcur,
    run_storeTab _ _ ?_]
  swap; · exact hc4
  simp only [emitS]
  congr 3
  rw [List.length_drop, List.length_append, List.length_replicate, List.length_take]
  omega

/-- A canonical output bit: the entry `0^A x` into `R`. -/
def outCanonS (m : MS) (p : ℕ) : MS :=
  atP W l Wl { m with
    R := (m.R ++ Component.bitsBE (aw S + 1) (TableSpec.rd (W.take l) p).toNat).drop (aw S + 1)
    r := [] } (p + 1)

theorem run_outCanon (hl : l < 2 ^ Wl) (m : MS) (hm : Idle m) (p : ℕ) :
    run outCanon (G (c0 S b T M Wl W l) (atP W l Wl m p)) =
      G (c0 S b T M Wl W l) (outCanonS S Wl W l m p) := by
  obtain ⟨hc, hsc, hc3, hc4⟩ := hm
  simp only [outCanon, seqs, run_seq]
  rw [run_rd_atP S b T M Wl W l hl m hc p, run_cp38, run_push38, run_storeR _ _ (by simpa [atP])]
  have e : (List.replicate (aw S + 1) false ++ [TableSpec.rd (W.take l) p]).tail =
      Component.bitsBE (aw S + 1) (TableSpec.rd (W.take l) p).toNat := by
    rw [← bitsBE_zero'', push_bitsBE _ (by have := Nat.one_lt_two_pow_iff.mpr (Nat.succ_ne_zero (aw S)); omega)]
    simp
  simp only [atP, outCanonS, lastBit, e, Component.length_bitsBE, List.length_tail, List.length_append,
    List.length_replicate, List.length_singleton, Nat.add_sub_cancel]

/-- A padded output bit against the next entry of the cursor. -/
def outPadS (m : MS) (p : ℕ) : MS :=
  atP W l Wl { m with
    bad := m.bad || !decide (m.cur.take (aw S + 1) =
      Component.bitsBE (aw S + 1) (TableSpec.rd (W.take l) p).toNat)
    cur := m.cur.drop (aw S + 1)
    v := [], r := [] } (p + 1)

theorem run_outPad (hl : l < 2 ^ Wl) (m : MS) (hm : Idle m) (p : ℕ)
    (hcur : aw S + 1 ≤ m.cur.length) :
    run outPad (G (c0 S b T M Wl W l) (atP W l Wl m p)) =
      G (c0 S b T M Wl W l) (outPadS S Wl W l m p) := by
  obtain ⟨hc, hsc, hc3, hc4⟩ := hm
  simp only [outPad, seqs, run_seq]
  rw [run_rd_atP S b T M Wl W l hl m hc p, run_cp36, run_push36, run_cp38,
    run_chunk38 S b T M Wl W l _ (by simpa [atP] using hc.1) (by simpa [atP]) (by simpa [atP]),
    run_checkV _ _ (by simpa [atP] using hc.2.1), run_clr38, run_clr36]
  have e : (List.replicate (aw S + 1) false ++ [TableSpec.rd (W.take l) p]).tail =
      Component.bitsBE (aw S + 1) (TableSpec.rd (W.take l) p).toNat := by
    rw [← bitsBE_zero'', push_bitsBE _ (by have := Nat.one_lt_two_pow_iff.mpr (Nat.succ_ne_zero (aw S)); omega)]
    simp
  simp only [atP, outPadS, lastBit, e,
    List.drop_left' (List.length_replicate (n := aw S + 1) (a := false))]

end

end TableTM

end AdvancedCryptography.ExpLUT.Arch

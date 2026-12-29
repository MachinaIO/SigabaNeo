import PE.ExpLUT.CoeffFFT
import PE.ExpLUT.RunStripeExecute

/-! # A gated butterfly edge in one linear scan

The outer environment supplies F = 2^R and moveBit = d < R. The H and Dg
planes contain the direction and enable bits respectively. Snapshot X in
two windows before changing any X cell. The two streams advance by one,
even when the bit being flipped is the most significant one.

Only the selected stream must contain the right value. Out-of-window reads
are still within allocated space and contain arbitrary canonical words.
-/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.BitStage
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Stripes Stripes.Grid

/-- Counter plus a round trip for every unit-stride reference. -/
private def moves (K : Size) : ℕ → Size
  | 0 => 1
  | i+1 => moves K i + 2*K

variable {D : Dims} {κ R d i : ℕ} {p : Plan} {e : Env} {s : Bank D}

def combine {A : Type*} [Add A] [Sub A] (op : Mode) (x y : A) : A :=
  match op with
  | .route => y
  | .plus => x + y
  | .minus => x - y

def stage {A : Type*} [Add A] [Sub A] (op : Mode) (d : ℕ) (gate : ℕ → Bool)
    (x : Vec A) : Vec A :=
  fun i => if gate i then combine op (x i) (x (i ^^^ 2^d)) else x i

theorem stage_route {A : Type*} [Add A] [Sub A] (d : ℕ) (gate : ℕ → Bool)
    (x : Vec A) (i : ℕ) :
    stage .route d gate x i = if gate i then x (i ^^^ 2^d) else x i := rfl

def bit {A : Type*} [Zero A] [One A] (b : Bool) : A := if b then 1 else 0

theorem bit_short (b : Bool) : zabs (bit b : ZMod D.q) ≤ 16 := by
  cases b
  · simp [bit, zabs_zero]
  · exact zabs_one_le.trans (by decide)

theorem flip_lt (hd : d < R) (hi : i < 2^R) : i ^^^ 2^d < 2^R :=
  Nat.xor_lt_two_pow hi (Nat.pow_lt_pow_right (by decide) hd)

theorem flip_up (h : i.testBit d = false) : i ^^^ 2^d = i + 2^d := by
  induction d generalizing i with
  | zero =>
    simp only [Nat.testBit_zero, decide_eq_false_iff_not] at h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_xor, Nat.testBit_two_pow]
    cases j with
    | zero =>
      have hm : i % 2 = 0 := by omega
      have hn : (i + 1) % 2 = 1 := by omega
      simp [Nat.testBit_zero, hm, hn]
    | succ j =>
      have eq : (i + 1) / 2 = i / 2 := by omega
      simp [Nat.testBit_succ, eq]
  | succ d ih =>
    rw [Nat.testBit_succ] at h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_xor, Nat.testBit_two_pow, pow_succ]
    cases j with
    | zero =>
      have eq : (i + 2^d * 2) % 2 = i % 2 := by omega
      simp [Nat.testBit_zero, eq]
    | succ j =>
      have eq : (i + 2^d * 2) / 2 = i / 2 + 2^d := by omega
      simp [Nat.testBit_succ, eq, ← ih h, Nat.testBit_xor, Nat.testBit_two_pow]

theorem flip_down (h : i.testBit d = true) : 2^d + (i ^^^ 2^d) = i := by
  have hf : (i ^^^ 2^d).testBit d = false := by
    simp [Nat.testBit_xor, h]
  rw [Nat.add_comm, ← flip_up hf, Nat.xor_xor_cancel_right]

/-- No relationship between the FFT plan and scratch plan is needed.
Each local buffer has capacity 3 * span p. -/
structure Ready (D : Dims) (p : Plan) (e : Env) (R d : ℕ) : Prop where
  width : e "K" = D.K
  length : e "F" = 2^R
  shift : e "moveBit" = d
  lt : d < R
  room : 2^R + 2^d ≤ 3 * span p

structure ReadyAt (D : Dims) (κ : ℕ) (p : Plan) (e : Env) (R d : ℕ) (δ : Size) : Prop where
  width : e "K" = D.K
  length : e "F" = 2^R
  shift : δ.eval κ e = d
  scanShift : ∀ i, δ.eval κ (bindVar e "c" i) = d
  lt : d < R
  room : 2^R + 2^d ≤ 3 * span p

variable {δ : Size}
def changes := ["X","direct","wrap","digitBit"]

private def temp (s : Bank D) (x : ZMod D.q) := put s "digitBit" 0 x

private theorem twice (x y : ZMod D.q) : temp (temp s x) y = temp s y := by
  simp [temp, put, Function.update_idem]

private theorem readAcc (x : ZMod D.q) :
    Stripes.get (temp s x) κ e acc = x := by
  simp [temp, Stripes.get, acc, ptr, Index.eval, put]

private theorem writeAcc (x : ZMod D.q) :
    Stripes.set s κ e acc x = temp s x := by
  simp [temp, Stripes.set, acc, ptr, Index.eval]

private theorem read (b : String) :
    Stripes.get s κ (bindVar e "c" i) (cell b) = s b i := by
  simp [Stripes.get, cell, Index.eval, Size.eval, bindVar]

private theorem write (b : String) (x : ZMod D.q) :
    Stripes.set s κ (bindVar e "c" i) (cell b) x = put s b i x := by
  simp [Stripes.set, cell, Index.eval, Size.eval, bindVar]

private theorem ahead (h : ReadyAt D κ p e R d δ) :
    Stripes.get s κ (bindVar e "c" i) (refAt δ) = s "direct" (2^d + i) := by
  simp [Stripes.get, refAt, cell, Index.eval, Size.eval, bindVar, h.scanShift]

private theorem bounds (h : ReadyAt D κ p e R d δ) (hi : i < 2^R) :
    let f := FitsRef D κ p (bindVar e "c" i)
    f acc ∧ f (refAt δ) ∧ f backwardRef ∧ f (cell "X") ∧
    f (cell "H") ∧ f (cell "Dg") := by
  have hr := h.room
  have hl : 2^R ≤ 3 * span p := le_trans (Nat.le_add_right _ _) hr
  have bound {r : Ref} (hb : cap D p r.buf = 3 * span p)
      (ha : r.idx.eval κ (bindVar e "c" i) < 3 * span p) :
      FitsRef D κ p (bindVar e "c" i) r := ⟨hb.symm ▸ Nat.succ_le_of_lt ha, by decide⟩
  refine ⟨bound rfl (show 0 < 3 * span p by omega), bound rfl ?_, bound rfl ?_,
    bound rfl ?_, bound rfl ?_, bound rfl ?_⟩ <;>
    simp [refAt, backwardRef, cell, Index.eval, Size.eval, bindVar,
      h.scanShift] <;> omega

private theorem temp_other {b : String} (hb : b ≠ "digitBit") (x : ZMod D.q) :
    temp s x b = s b := Function.update_of_ne hb _ _

private theorem selectNeighbor {x : Mem D} (h : ReadyAt D κ p e R d δ) (hi : i < 2^R)
    (dir : s "H" i = bit (i.testBit d))
    (up : ∀ j < 2^R, s "direct" j = x j)
    (down : ∀ j < 2^R, s "wrap" (2^d + j) = x j) :
    s "direct" (2^d + i) + s "H" i * (s "wrap" i - s "direct" (2^d + i)) =
      x (i ^^^ 2^d) := by
  have hj := flip_lt h.lt hi
  rw [dir]
  cases ht : i.testBit d with
  | false =>
    rw [flip_up ht, Nat.add_comm i] at hj ⊢
    simp [bit, up _ hj]
  | true =>
    have hy := down _ hj
    rw [flip_down ht] at hy
    simp [bit, hy]

private theorem step (op : Mode) (h : ReadyAt D κ p e R d δ) (hi : i < 2^R)
    (dir : s "H" i = bit (i.testBit d)) {b : Bool} (gate : s "Dg" i = bit b)
    {x : Mem D} (up : ∀ j < 2^R, s "direct" j = x j)
    (down : ∀ j < 2^R, s "wrap" (2^d + j) = x j) :
    ∃ z, Runs D κ p (bindVar e "c" i) (bodyAt δ op) s (put (temp s z) "X" i
      (if b then combine op (s "X" i) (x (i ^^^ 2^d)) else s "X" i)) := by
  obtain ⟨ha, hf, hb, hx, hh, hg⟩ := bounds (κ := κ) h hi
  have hk : bindVar e "c" i "K" = D.K := by simp [bindVar, h.width]
  let delta := s "wrap" i - s "direct" (2^d + i)
  let prod := s "H" i * delta
  let y := x (i ^^^ 2^d)
  have r1 := Runs.sub (s := s) hk ha hb hf
  rw [writeAcc, ahead h, backwardRef, read] at r1
  have r2 := Runs.times (s := temp s delta) hk ha hh ha (by
    rw [read, temp_other (by decide), dir]; exact bit_short _)
  rw [writeAcc, readAcc, read, temp_other (by decide), twice] at r2
  have r3 := Runs.add (s := temp s prod) hk ha hf ha
  rw [writeAcc, readAcc, ahead h, temp_other (by decide), twice] at r3
  have hy : s "direct" (2^d + i) + prod = y := selectNeighbor h hi dir up down
  rw [hy] at r3
  have scale (v : ZMod D.q) := Runs.times (s := temp s v) hk ha hg ha (by
    rw [read, temp_other (by decide), gate]; exact bit_short _)
  have inc (v : ZMod D.q) := Runs.add (s := temp s v) hk hx hx ha
  have dec (v : ZMod D.q) := Runs.sub (s := temp s v) hk hx hx ha
  simp only [writeAcc, write, readAcc, read, temp_other (by decide : "X" ≠ "digitBit"),
    temp_other (by decide : "Dg" ≠ "digitBit"), twice, gate] at scale inc dec
  cases op with
  | route =>
    have r4 := Runs.sub (s := temp s y) hk ha ha hx
    rw [writeAcc, readAcc, read, temp_other (by decide), twice] at r4
    refine ⟨bit b * (y - s "X" i), Runs.cons r1 (Runs.cons r2 (Runs.cons r3
      (Runs.cons r4 (Runs.cons (scale _) (Runs.cons ?_ Runs.nil)))))⟩
    simpa [bit, combine, y, apply_ite, ite_mul, add_ite] using inc (bit b * (y - s "X" i))
  | plus =>
    refine ⟨bit b * y, Runs.cons r1 (Runs.cons r2 (Runs.cons r3
      (Runs.cons (scale _) (Runs.cons ?_ Runs.nil))))⟩
    simpa [bit, combine, y, ite_mul, add_ite] using inc (bit b * y)
  | minus =>
    refine ⟨bit b * y, Runs.cons r1 (Runs.cons r2 (Runs.cons r3
      (Runs.cons (scale _) (Runs.cons ?_ Runs.nil))))⟩
    simpa [bit, combine, y, ite_mul, sub_ite] using dec (bit b * y)

/-- The frame allows reuse in a longer scan schedule. Both control planes
and every inactive X cell survive unchanged. -/
structure Result (s t : Bank D) (n : ℕ) (y : Mem D) : Prop where
  frame : Preserves s t changes
  out : Has (t "X") 0 n y
  tail : ∀ j, n ≤ j → t "X" j = s "X" j

variable {gate : ℕ → Bool} {x : Mem D}

theorem runsAt (op : Mode) (h : ReadyAt D κ p e R d δ)
    (input : Has (s "X") 0 (2^R) x)
    (dir : Has (s "H") 0 (2^R) (fun j => bit (j.testBit d)))
    (mask : Has (s "Dg") 0 (2^R) (fun j => bit (gate j))) :
    ∃ t, Runs D κ p e (nodeAt δ op) s t ∧ Result s t (2^R) (stage op d gate x) := by
  simp only [Has, Nat.zero_add] at input dir mask
  have hr := h.room
  have hl : 2^R ≤ 3 * span p := le_trans (Nat.le_add_right _ _) hr
  have hx : FitsRef D κ p e (ptr "X") (2^R) := ⟨by
    change 0 + 2^R ≤ 3 * span p
    omega, Nat.two_pow_pos _⟩
  have hf : FitsRef D κ p e (ptr "direct") (2^R) := ⟨by
    change 0 + 2^R ≤ 3 * span p
    omega, Nat.two_pow_pos _⟩
  have hb : FitsRef D κ p e (ptr "wrap" (.pow2 δ)) (2^R) := ⟨by
    change ((Size.pow2 δ).eval κ e + 0) + 2^R ≤ 3 * span p
    simp only [Size.eval, h.shift]
    omega, Nat.two_pow_pos _⟩
  let a := writeRange s "direct" 0 (2^R) (s "X")
  let b := writeRange a "wrap" (2^d) (2^R) (a "X")
  have ra : Runs D κ p e (.copy (ptr "direct") (ptr "X") "F") s a := by
    simpa [a, ptr, Index.eval] using Runs.copy (s := s) (sz := "F") h.length hf hx
  have rb : Runs D κ p e (.copy (ptr "wrap" (.pow2 δ)) (ptr "X") "F") a b := by
    simpa [b, ptr, Index.eval, Size.eval, h.shift] using
      Runs.copy (s := a) (sz := "F") h.length hb hx
  have up : ∀ j < 2^R, b "direct" j = x j := by
    intro j hj
    simp [b, a, writeRange, hj, input j hj]
  have down : ∀ j < 2^R, b "wrap" (2^d + j) = x j := by
    intro j hj
    simp [b, a, writeRange, hj, input j hj]
  let y := stage op d gate x
  let inv := fun i (v : Bank D) => Preserves b v ["X","digitBit"] ∧
    ∀ j, v "X" j = if j < i then y j else s "X" j
  have init : inv 0 b := ⟨fun _ _ => rfl, by simp [a, b, writeRange]⟩
  have scan : ∃ t, Runs D κ p e (.loop "c" "F" (bodyAt δ op)) b t ∧ inv (2^R) t := by
    refine Runs.loop_inv (I := inv) h.length init ?_
    rintro i hi v ⟨frame, cur⟩
    have hdir : v "H" i = bit (i.testBit d) := by
      rw [frame "H" (by decide)]
      simpa [a, b, writeRange] using dir i hi
    have hgate : v "Dg" i = bit (gate i) := by
      rw [frame "Dg" (by decide)]
      simpa [a, b, writeRange] using mask i hi
    obtain ⟨z, r⟩ := step (κ := κ) (x := x) op h hi hdir hgate
      (by rw [frame "direct" (by decide)]; exact up)
      (by rw [frame "wrap" (by decide)]; exact down)
    have old : v "X" i = x i := by rw [cur, ite_eq_right (by omega), input i hi]
    rw [old] at r
    refine ⟨_, r, ?_, ?_⟩
    · intro u hu
      have hh := frame u hu
      simp at hu
      simp [put, temp, hu, hh]
    · intro j
      by_cases he : j = i
      · subst j
        simp [put, y, stage]
      · have eq : j < i + 1 ↔ j < i := by omega
        simp [put, temp, he, cur j, eq]
  obtain ⟨t, r, fr, out⟩ := scan
  refine ⟨t, Runs.cons ra (Runs.cons rb (Runs.cons r Runs.nil)), ?_, ?_, ?_⟩
  · intro u hu
    simp [changes] at hu
    rw [fr u (by simp [hu])]
    simp [b, a, writeRange, hu]
  · intro j hj
    rw [Nat.zero_add, out, ite_eq_left hj]
  · intro j hj
    rw [out, ite_eq_right (by omega)]

theorem runs (op : Mode) (h : Ready D p e R d)
    (input : Has (s "X") 0 (2^R) x)
    (dir : Has (s "H") 0 (2^R) (fun j => bit (j.testBit d)))
    (mask : Has (s "Dg") 0 (2^R) (fun j => bit (gate j))) :
    ∃ t, Runs D κ p e (node op) s t ∧ Result s t (2^R) (stage op d gate x) :=
  runsAt (δ := "moveBit") op ⟨h.width,h.length,h.shift,fun _ => h.shift,h.lt,h.room⟩
    input dir mask

/-! ## Standalone circuit and work

The component can be embedded in a larger algorithm with moveBit bound
by an outer loop. Here it is a named size so the component itself can
also be checked as a complete circuit.
-/

def names := ["X", "H", "Dg", "direct", "wrap", "digitBit"]

def program (op : Mode) (k f d capacity : Size) : Implementation where
  name := "Masked address bit"
  sizes := [("K", k), ("F", f), ("moveBit", d)]
  buffers := names.map fun b => ⟨b, capacity, "K"⟩
  algorithms := [⟨"Stage", ["X","H","Dg"], ["X"], node op⟩]

def fixed (op : Mode) (K R d : ℕ) (p : Plan) :=
  program op (.const K) (.pow2 (.const R)) (.const d) (.const (3 * span p))

/-- Target ring length with the extra factor rounded up to a power of two. -/
def largeLength (S : ℕ) : Size :=
  .pow2 (.add (CoeffFFT.Budget.logLength S) (.clog2 (.add ell 1)))

def large (op : Mode) (S d : ℕ) :=
  program op (width S) (largeLength S) (.const d) (.mul 3 "F")

set_option maxRecDepth 20000

-- As in Grid.valid and Grid.work_expanded, build reflexivity proofs
-- directly so that the kernel reduces the closed circuit structure.
theorem fixed_valid (op : Mode) (K R d : ℕ) (p : Plan) : (fixed op K R d p).Valid := by
  cases op <;> run_tac
    let pf ← Lean.Meta.mkEqRefl (Lean.toExpr ([] : List String))
    (← Lean.Elab.Tactic.getMainGoal).assign pf

theorem large_valid (op : Mode) (S d : ℕ) : (large op S d).Valid := by
  cases op <;> run_tac
    let pf ← Lean.Meta.mkEqRefl (Lean.toExpr ([] : List String))
    (← Lean.Elab.Tactic.getMainGoal).assign pf

/-- Each binary operation costs K for its Component and 3K for ports.
There are eight moving references for routing and seven for addition
or subtraction. The two leading terms charge both snapshots. -/
def expanded (op : Mode) (F K : Size) : Size :=
  let a := K + (K+K+K)
  let tail := a+(a+(a+(a+a)))
  let round := match op with
    | .route => (a+tail) + moves K 8
    | _ => tail + moves K 7
  F*K + (F*K + F*round)

theorem large_expanded (op : Mode) (S d : ℕ) :
    (node op).work (large op S d) = expanded op (largeLength S) (width S) := by
  cases op <;> run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

theorem fixed_expanded (op : Mode) (K R d : ℕ) (p : Plan) (hk : 2 ≤ K) :
    (node op).work (fixed op K R d p) = expanded op (.pow2 (.const R)) (.const K) := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 2 := ⟨K-2, by omega⟩
  cases op <;> run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← Lean.Meta.mkEqRefl (← goal.getType).appArg!)

def factor : Mode → ℕ
  | .route => 42
  | _ => 36

theorem expanded_eval (op : Mode) (F K : Size) (κ : ℕ) :
    (expanded op F K).evalK κ = F.evalK κ * (factor op * K.evalK κ + 1) := by
  cases op <;> simp only [expanded, factor, moves, Size.evalK, Size.eval] <;> ring

theorem work_exact (op : Mode) (R d κ : ℕ) (D : Dims) (p : Plan) :
    ((node op).work (fixed op D.K R d p)).evalK κ = 2^R * (factor op * D.K + 1) := by
  rw [fixed_expanded _ _ _ _ _ D.hK, expanded_eval]
  rfl

theorem large_exact (op : Mode) (S d κ : ℕ) :
    ((node op).work (large op S d)).evalK κ =
      2^(ringExp S κ) * (factor op * (dims S κ).K + 1) := by
  rw [large_expanded, expanded_eval]
  rfl

theorem large_theta (op : Mode) (S d : ℕ) :
    IsTheta ((node op).work (large op S d)).evalK ⟨3,2⟩ := by
  rw [large_expanded]
  cases op <;> apply Size.order_sound <;> rfl

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.BitStage

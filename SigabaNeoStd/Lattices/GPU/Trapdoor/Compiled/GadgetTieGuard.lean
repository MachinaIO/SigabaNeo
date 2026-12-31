import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetTieReadSites

/-!
# The guard before the tie words of `gadget_kernel`

After the test of the winning candidate is broadcast, every lane of the group
decides how the round continues. The decoded body holds the guard twice.

| register          | first copy | second copy |
|-------------------|-----------:|------------:|
| broadcast test    |        363 |        2571 |
| cursor `k`        |        352 |        2560 |
| index of winner   |        350 |        2558 |
| index of the lane |        187 |         187 |

* Instructions 413 to 420. A test other than 2 leaves through the branch at
  instruction 415 to instruction 2484 with the cursor `k` in register 193.
  A test of 2 without room for three more attempts leaves through the branch
  at instruction 418 to the lift failure exit 5019. With room the cursor in
  register 193 is `k+3`. The winner falls through to instruction 421 and
  every other lane takes the branch at instruction 420 to instruction 2484.
* Instructions 2871 to 2882. A test other than 2 leaves through the branch at
  instruction 2873 to instruction 4948 with the cursor `k` in register 193.
  A test of 2 writes `k+3` to register 2574 and clears registers 2288 and
  2315. Without room the lane leaves through the branch at instruction 2879
  to the digit failure exit 4961 with the cursor `k` in register 193. With
  room registers 193 and 2574 hold `k+3`. The winner falls through to
  instruction 2883 and every other lane takes the branch at instruction 2882
  to instruction 4948.

## How to use

Each theorem starts from any state at the first instruction of its copy and
only asks for the registers that the path reads. The final state lists the
new registers in front of the old ones, each written register once.
`direct_keep` to `winner'_keep` show that every other register keeps the
value listed before, so the operands of `Tie.read` and `Tie.read'` and the
arguments of the exact comparison survive. The first copy does not write
register 27, which holds the failure flag of the lift failure exit. The
second copy reads no register besides the four of the table.

The steps apply to any machine that runs the decoded body, with any memory
and any read set. No step reads or writes memory.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Tie.Guard
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open White.Entry (held unheld look_skip)
open Read (attempts)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {s : Thread} {ρ A X : SymRegs} {pc code k w l : ℕ} {x : UInt64}

/-! ## Word arithmetic -/

private theorem neFlag {a b : ℕ} (ha : a < 2^32) (hb : b < 2^32) :
    (if (u a).toNat % 2^32 = (u b).toNat % 2^32 then (0 : UInt64) else 1) =
      if a = b then 0 else 1 := by
  rw [toNat_ofNat_lt (by omega),toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb]

private theorem gtFlag (hk : k ≤ attempts) :
    (if (u 896).toNat % 2^32 < (u (k+3)).toNat % 2^32 then (1 : UInt64) else 0) =
      if attempts < k+3 then 1 else 0 := by
  unfold attempts at hk ⊢
  rw [toNat_ofNat_lt (by omega),toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

private theorem nextWord (hk : k ≤ attempts) : low32 (u k + UInt64.ofNat 3) = u (k+3) := by
  unfold attempts at hk
  rw [← UInt64.ofNat_add,low32_ofNat (by omega)]

/-! ## Steps -/

/-- A straight segment that reads the registers `A` and writes `X`. -/
private theorem seg (hc : (P.env t).code = gadget_kernel.body) (hw : (P.env t).window = 0)
    (h : Abs s pc ρ) (live : Live ρ A) (n : ℕ)
    (e : Roots.exec ((gadget_kernel.body.drop pc).take n) A = some (X ++ A))
    (len : ((gadget_kernel.body.drop pc).take n).length = n) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (pc+n) (X ++ ρ) := by
  obtain ⟨z,run,hz⟩ := Roots.run (R := R) (M := M) (N := N) hc hw (held h live)
    (is := (gadget_kernel.body.drop pc).take n) (fun j hj => by
      rw [List.getElem_take,List.getElem_drop]
      exact List.getElem?_eq_getElem _) (Roots.exec_append e)
  rw [len] at hz
  have hz' : Abs z (pc+n) (X ++ (A ++ ρ)) := by
    rw [← List.append_assoc]
    exact hz
  exact ⟨z,run,unheld hz' live⟩

/-- A register that `X` writes again is dropped from the older list. -/
private theorem shadow {a : ℕ} {y v : UInt64} (hx : look X a = some v)
    (h : Abs s pc (X ++ (a,y)::ρ)) : Abs s pc (X ++ ρ) :=
  h.sub fun r v' hv => by
    rw [Roots.look_append] at hv
    rw [Roots.look_append]
    cases hl : look X r with
    | some z =>
      rw [hl] at hv
      exact hv
    | none =>
      rw [hl] at hv
      have ne : a ≠ r := by
        rintro rfl
        rw [hx] at hl
        cases hl
      have old : look ρ r = some v' := hv
      exact (look_skip ne).trans old

/-! ## Instructions 413 to 420 -/

/-- Registers written on the way to instruction 2484 by a lane whose test is
not 2: the cursor `k` and the taken predicate. -/
def direct (k : ℕ) : SymRegs := [(193,u k),(365,1)]

/-- Registers written up to the capacity branch at instruction 418. -/
def probed (k : ℕ) : SymRegs :=
  [(366,if attempts < k+3 then 1 else 0),(193,u (k+3)),(365,0)]

/-- Registers written on the way to the lift failure exit 5019. -/
def full (k : ℕ) : SymRegs := [(366,1),(193,u (k+3)),(365,0)]

/-- Registers written on the way to instruction 2484 by a lane that is not
the winner: the cursor `k+3` and the three predicates. -/
def loser (k : ℕ) : SymRegs := [(367,1),(366,0),(193,u (k+3)),(365,0)]

/-- Registers written on the way to instruction 421 by the winner: the
cursor `k+3` and the three predicates. -/
def winner (k : ℕ) : SymRegs := [(367,0),(366,0),(193,u (k+3)),(365,0)]

theorem direct_keep {r : ℕ} (h193 : r ≠ 193) (h365 : r ≠ 365) :
    look (direct k ++ ρ) r = look ρ r := by
  simp only [direct,List.cons_append,List.nil_append]
  rw [look_skip (Ne.symm h193),look_skip (Ne.symm h365)]

theorem full_keep {r : ℕ} (h193 : r ≠ 193) (hr : r < 365 ∨ 366 < r) :
    look (full k ++ ρ) r = look ρ r := by
  simp only [full,List.cons_append,List.nil_append]
  rw [look_skip (by omega),look_skip (Ne.symm h193),look_skip (by omega)]

theorem loser_keep {r : ℕ} (h193 : r ≠ 193) (hr : r < 365 ∨ 367 < r) :
    look (loser k ++ ρ) r = look ρ r := by
  simp only [loser,List.cons_append,List.nil_append]
  rw [look_skip (by omega),look_skip (by omega),look_skip (Ne.symm h193),look_skip (by omega)]

theorem winner_keep {r : ℕ} (h193 : r ≠ 193) (hr : r < 365 ∨ 367 < r) :
    look (winner k ++ ρ) r = look ρ r := by
  simp only [winner,List.cons_append,List.nil_append]
  rw [look_skip (by omega),look_skip (by omega),look_skip (Ne.symm h193),look_skip (by omega)]

/-- The cursor that each path leaves in register 193. -/
theorem cursor :
    look (direct k ++ ρ) 193 = some (u k) ∧ look (full k ++ ρ) 193 = some (u (k+3)) ∧
    look (loser k ++ ρ) 193 = some (u (k+3)) ∧ look (winner k ++ ρ) 193 = some (u (k+3)) :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- The lift failure exit of the first copy still holds the failure flag. -/
theorem full_flag (flag : look ρ 27 = some x) : look (full k ++ ρ) 27 = some x :=
  (full_keep (by decide) (by decide)).trans flag

/-- Instructions 413 to 415 of a lane whose broadcast test is not 2: the lane
takes the branch to instruction 2484 with the cursor `k` in register 193. -/
theorem skip (hc : (P.env t).code = gadget_kernel.body) (hw : (P.env t).window = 0)
    (lt : code < 2^32) (ne : code ≠ 2) (h : Abs s 413 ρ)
    (test : look ρ 363 = some (u code)) (cur : look ρ 352 = some (u k)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 2484 (direct k ++ ρ) := by
  have e : Roots.exec ((gadget_kernel.body.drop 413).take 2) [(363,u code),(352,u k)] =
      some ([(193,u k),(365,if (u code).toNat % 2^32 = (u 2).toNat % 2^32 then 0 else 1)] ++
        [(363,u code),(352,u k)]) := rfl
  rw [neFlag lt (by decide),ite_eq_right ne] at e
  obtain ⟨a,run,ha⟩ := seg (R := R) (M := M) (N := N) hc hw h
    (A := [(363,u code),(352,u k)]) ⟨test,cur,trivial⟩ 2 e rfl
  obtain ⟨z,jump,hz⟩ := taken (R := R) (M := M) (N := N) (v := 1) ha hc (dest := 2484)
    (p := 365) rfl rfl (by decide)
  exact ⟨z,run.before jump,hz⟩

/-- Instructions 413 to 417 of a lane whose broadcast test is 2. -/
private theorem probe (hc : (P.env t).code = gadget_kernel.body) (hw : (P.env t).window = 0)
    (hk : k ≤ attempts) (h : Abs s 413 ρ)
    (test : look ρ 363 = some (u 2)) (cur : look ρ 352 = some (u k)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 418 (probed k ++ ρ) := by
  have e : Roots.exec ((gadget_kernel.body.drop 413).take 2) [(363,u 2),(352,u k)] =
      some ([(193,u k),(365,0)] ++ [(363,u 2),(352,u k)]) := rfl
  obtain ⟨a,run,ha⟩ := seg (R := R) (M := M) (N := N) hc hw h
    (A := [(363,u 2),(352,u k)]) ⟨test,cur,trivial⟩ 2 e rfl
  obtain ⟨b,stay,hb⟩ := fall (R := R) (M := M) (N := N) ha hc (dest := 2484) (p := 365) rfl rfl
  have cur' : look ([(193,u k),(365,0)] ++ ρ) 352 = some (u k) := by
    simp only [List.cons_append,List.nil_append]
    rw [look_skip (by decide),look_skip (by decide)]
    exact cur
  have e' : Roots.exec ((gadget_kernel.body.drop 416).take 2) [(352,u k)] =
      some ([(366,if (u 896).toNat % 2^32 < (low32 (u k + UInt64.ofNat 3)).toNat % 2^32
          then 1 else 0),(193,low32 (u k + UInt64.ofNat 3))] ++ [(352,u k)]) := rfl
  rw [nextWord hk,gtFlag hk] at e'
  obtain ⟨z,more,hz⟩ := seg (R := R) (M := M) (N := N) hc hw hb (A := [(352,u k)])
    ⟨cur',trivial⟩ 2 e' rfl
  exact ⟨z,run.before (stay.before more),
    shadow (X := [(366,if attempts < k+3 then 1 else 0),(193,u (k+3))]) rfl hz⟩

/-- Instructions 413 to 418 of a lane whose broadcast test is 2 and whose
cursor leaves no room for three more attempts: the lane takes the branch to
the lift failure exit 5019. -/
theorem overflow (hc : (P.env t).code = gadget_kernel.body) (hw : (P.env t).window = 0)
    (hk : k ≤ attempts) (far : attempts < k+3) (h : Abs s 413 ρ)
    (test : look ρ 363 = some (u 2)) (cur : look ρ 352 = some (u k)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 5019 (full k ++ ρ) := by
  obtain ⟨a,run,ha⟩ := probe (R := R) (M := M) (N := N) hc hw hk h test cur
  rw [probed,ite_eq_left far] at ha
  obtain ⟨z,jump,hz⟩ := taken (R := R) (M := M) (N := N) (v := 1) ha hc (dest := 5019)
    (p := 366) rfl rfl (by decide)
  exact ⟨z,run.before jump,hz⟩

/-- Instructions 413 to 419 of a lane whose broadcast test is 2 and whose
cursor leaves room, up to the predicate of the winner. -/
private theorem compare (hc : (P.env t).code = gadget_kernel.body)
    (hw : (P.env t).window = 0) (room : k+3 ≤ attempts) (hw' : w < 2^32) (hl : l < 2^32)
    (h : Abs s 413 ρ) (test : look ρ 363 = some (u 2)) (cur : look ρ 352 = some (u k))
    (win : look ρ 350 = some (u w)) (lane : look ρ 187 = some (u l)) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z 420 ((367,if w = l then 0 else 1)::(366,0)::(193,u (k+3))::(365,0)::ρ) := by
  obtain ⟨a,run,ha⟩ := probe (R := R) (M := M) (N := N) hc hw (by omega) h test cur
  rw [probed,ite_eq_right (by omega)] at ha
  obtain ⟨b,stay,hb⟩ := fall (R := R) (M := M) (N := N) ha hc (dest := 5019) (p := 366) rfl rfl
  have keep : ∀ {r : ℕ} {v : UInt64}, r < 193 ∨ (193 < r ∧ r < 365) → look ρ r = some v →
      look ([(366,0),(193,u (k+3)),(365,0)] ++ ρ) r = some v := by
    intro r v hr old
    simp only [List.cons_append,List.nil_append]
    rw [look_skip (by omega),look_skip (by omega),look_skip (by omega)]
    exact old
  have e : Roots.exec ((gadget_kernel.body.drop 419).take 1) [(350,u w),(187,u l)] =
      some ([(367,if (u w).toNat % 2^32 = (u l).toNat % 2^32 then 0 else 1)] ++
        [(350,u w),(187,u l)]) := rfl
  rw [neFlag hw' hl] at e
  obtain ⟨z,more,hz⟩ := seg (R := R) (M := M) (N := N) hc hw hb (A := [(350,u w),(187,u l)])
    ⟨keep (by decide) win,keep (by decide) lane,trivial⟩ 1 e rfl
  exact ⟨z,run.before (stay.before more),hz⟩

/-- Instructions 413 to 420 of a lane other than the winner whose broadcast
test is 2 and whose cursor leaves room: the lane takes the branch to
instruction 2484 with the cursor `k+3` in register 193. -/
theorem lose (hc : (P.env t).code = gadget_kernel.body) (hw : (P.env t).window = 0)
    (room : k+3 ≤ attempts) (hw' : w < 2^32) (hl : l < 2^32) (ne : w ≠ l)
    (h : Abs s 413 ρ) (test : look ρ 363 = some (u 2)) (cur : look ρ 352 = some (u k))
    (win : look ρ 350 = some (u w)) (lane : look ρ 187 = some (u l)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 2484 (loser k ++ ρ) := by
  obtain ⟨a,run,ha⟩ := compare (R := R) (M := M) (N := N) hc hw room hw' hl h test cur win lane
  rw [ite_eq_right ne] at ha
  obtain ⟨z,jump,hz⟩ := taken (R := R) (M := M) (N := N) (v := 1) ha hc (dest := 2484)
    (p := 367) rfl rfl (by decide)
  exact ⟨z,run.before jump,hz⟩

/-- Instructions 413 to 420 of the winner when the broadcast test is 2 and
the cursor leaves room: the lane falls through to instruction 421 with the
cursor `k+3` in register 193. Register 352 still holds `k`. -/
theorem win (hc : (P.env t).code = gadget_kernel.body) (hw : (P.env t).window = 0)
    (room : k+3 ≤ attempts) (hl : l < 2^32)
    (h : Abs s 413 ρ) (test : look ρ 363 = some (u 2)) (cur : look ρ 352 = some (u k))
    (win : look ρ 350 = some (u l)) (lane : look ρ 187 = some (u l)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 421 (winner k ++ ρ) := by
  obtain ⟨a,run,ha⟩ := compare (R := R) (M := M) (N := N) hc hw room hl hl h test cur win lane
  rw [ite_eq_left rfl] at ha
  obtain ⟨z,stay,hz⟩ := fall (R := R) (M := M) (N := N) ha hc (dest := 2484) (p := 367) rfl rfl
  exact ⟨z,run.before stay,hz⟩

/-! ## Instructions 2871 to 2882 -/

/-- Registers written on the way to instruction 4948 by a lane whose test is
not 2: the cursor `k` and the taken predicate. -/
def direct' (k : ℕ) : SymRegs := [(193,u k),(2573,1)]

/-- Registers written up to the capacity branch at instruction 2879. -/
def probed' (k : ℕ) : SymRegs :=
  [(193,u k),(2315,0),(2288,0),(2575,if attempts < k+3 then 1 else 0),(2574,u (k+3)),(2573,0)]

/-- Registers written on the way to the digit failure exit 4961: the cursor
`k` and the cleared registers 2288 and 2315. -/
def full' (k : ℕ) : SymRegs :=
  [(193,u k),(2315,0),(2288,0),(2575,1),(2574,u (k+3)),(2573,0)]

/-- Registers written on the way to instruction 4948 by a lane that is not
the winner. Registers 193 and 2574 hold the cursor `k+3`. -/
def loser' (k : ℕ) : SymRegs :=
  [(193,u (k+3)),(2576,1),(2315,0),(2288,0),(2575,0),(2574,u (k+3)),(2573,0)]

/-- Registers written on the way to instruction 2883 by the winner.
Registers 193 and 2574 hold the cursor `k+3`. -/
def winner' (k : ℕ) : SymRegs :=
  [(193,u (k+3)),(2576,0),(2315,0),(2288,0),(2575,0),(2574,u (k+3)),(2573,0)]

theorem direct'_keep {r : ℕ} (h193 : r ≠ 193) (h2573 : r ≠ 2573) :
    look (direct' k ++ ρ) r = look ρ r := by
  simp only [direct',List.cons_append,List.nil_append]
  rw [look_skip (Ne.symm h193),look_skip (Ne.symm h2573)]

theorem full'_keep {r : ℕ} (h193 : r ≠ 193) (h2288 : r ≠ 2288) (h2315 : r ≠ 2315)
    (hr : r < 2573 ∨ 2575 < r) : look (full' k ++ ρ) r = look ρ r := by
  simp only [full',List.cons_append,List.nil_append]
  rw [look_skip (Ne.symm h193),look_skip (Ne.symm h2315),look_skip (Ne.symm h2288),
    look_skip (by omega),look_skip (by omega),look_skip (by omega)]

theorem loser'_keep {r : ℕ} (h193 : r ≠ 193) (h2288 : r ≠ 2288) (h2315 : r ≠ 2315)
    (hr : r < 2573 ∨ 2576 < r) : look (loser' k ++ ρ) r = look ρ r := by
  simp only [loser',List.cons_append,List.nil_append]
  rw [look_skip (Ne.symm h193),look_skip (by omega),look_skip (Ne.symm h2315),
    look_skip (Ne.symm h2288),look_skip (by omega),look_skip (by omega),look_skip (by omega)]

theorem winner'_keep {r : ℕ} (h193 : r ≠ 193) (h2288 : r ≠ 2288) (h2315 : r ≠ 2315)
    (hr : r < 2573 ∨ 2576 < r) : look (winner' k ++ ρ) r = look ρ r := by
  simp only [winner',List.cons_append,List.nil_append]
  rw [look_skip (Ne.symm h193),look_skip (by omega),look_skip (Ne.symm h2315),
    look_skip (Ne.symm h2288),look_skip (by omega),look_skip (by omega),look_skip (by omega)]

/-- The cursor that each path leaves in register 193. -/
theorem cursor' :
    look (direct' k ++ ρ) 193 = some (u k) ∧ look (full' k ++ ρ) 193 = some (u k) ∧
    look (loser' k ++ ρ) 193 = some (u (k+3)) ∧
    look (winner' k ++ ρ) 193 = some (u (k+3)) :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- The digit failure exit of the second copy holds zero in registers 2288
and 2315. -/
theorem full'_flag :
    look (full' k ++ ρ) 2288 = some 0 ∧ look (full' k ++ ρ) 2315 = some 0 :=
  ⟨rfl,rfl⟩

/-- The copy of the advanced cursor in register 2574, which every lane with
a test of 2 holds, and the cleared registers 2288 and 2315 of the lanes that
continue. -/
theorem winner'_side :
    look (winner' k ++ ρ) 2574 = some (u (k+3)) ∧ look (loser' k ++ ρ) 2574 = some (u (k+3)) ∧
    look (full' k ++ ρ) 2574 = some (u (k+3)) ∧
    look (winner' k ++ ρ) 2288 = some 0 ∧ look (winner' k ++ ρ) 2315 = some 0 ∧
    look (loser' k ++ ρ) 2288 = some 0 ∧ look (loser' k ++ ρ) 2315 = some 0 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Instructions 2871 to 2873 of a lane whose broadcast test is not 2: the
lane takes the branch to instruction 4948 with the cursor `k` in register 193. -/
theorem skip' (hc : (P.env t).code = gadget_kernel.body) (hw : (P.env t).window = 0)
    (lt : code < 2^32) (ne : code ≠ 2) (h : Abs s 2871 ρ)
    (test : look ρ 2571 = some (u code)) (cur : look ρ 2560 = some (u k)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 4948 (direct' k ++ ρ) := by
  have e : Roots.exec ((gadget_kernel.body.drop 2871).take 2) [(2571,u code),(2560,u k)] =
      some ([(193,u k),(2573,if (u code).toNat % 2^32 = (u 2).toNat % 2^32 then 0 else 1)] ++
        [(2571,u code),(2560,u k)]) := rfl
  rw [neFlag lt (by decide),ite_eq_right ne] at e
  obtain ⟨a,run,ha⟩ := seg (R := R) (M := M) (N := N) hc hw h
    (A := [(2571,u code),(2560,u k)]) ⟨test,cur,trivial⟩ 2 e rfl
  obtain ⟨z,jump,hz⟩ := taken (R := R) (M := M) (N := N) (v := 1) ha hc (dest := 4948)
    (p := 2573) rfl rfl (by decide)
  exact ⟨z,run.before jump,hz⟩

/-- Instructions 2871 to 2878 of a lane whose broadcast test is 2. -/
private theorem probe' (hc : (P.env t).code = gadget_kernel.body) (hw : (P.env t).window = 0)
    (hk : k ≤ attempts) (h : Abs s 2871 ρ)
    (test : look ρ 2571 = some (u 2)) (cur : look ρ 2560 = some (u k)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 2879 (probed' k ++ ρ) := by
  have e : Roots.exec ((gadget_kernel.body.drop 2871).take 2) [(2571,u 2),(2560,u k)] =
      some ([(193,u k),(2573,0)] ++ [(2571,u 2),(2560,u k)]) := rfl
  obtain ⟨a,run,ha⟩ := seg (R := R) (M := M) (N := N) hc hw h
    (A := [(2571,u 2),(2560,u k)]) ⟨test,cur,trivial⟩ 2 e rfl
  obtain ⟨b,stay,hb⟩ := fall (R := R) (M := M) (N := N) ha hc (dest := 4948) (p := 2573)
    rfl rfl
  have cur' : look ([(193,u k),(2573,0)] ++ ρ) 2560 = some (u k) := by
    simp only [List.cons_append,List.nil_append]
    rw [look_skip (by decide),look_skip (by decide)]
    exact cur
  have e' : Roots.exec ((gadget_kernel.body.drop 2874).take 5) [(2560,u k)] =
      some ([(193,u k),(2315,0),(2288,0),
          (2575,if (u 896).toNat % 2^32 < (low32 (u k + UInt64.ofNat 3)).toNat % 2^32
            then 1 else 0),
          (2574,low32 (u k + UInt64.ofNat 3))] ++ [(2560,u k)]) := rfl
  rw [nextWord hk,gtFlag hk] at e'
  obtain ⟨z,more,hz⟩ := seg (R := R) (M := M) (N := N) hc hw hb (A := [(2560,u k)])
    ⟨cur',trivial⟩ 5 e' rfl
  exact ⟨z,run.before (stay.before more),
    shadow (X := [(193,u k),(2315,0),(2288,0),(2575,if attempts < k+3 then 1 else 0),
      (2574,u (k+3))]) rfl hz⟩

/-- Instructions 2871 to 2879 of a lane whose broadcast test is 2 and whose
cursor leaves no room for three more attempts: the lane takes the branch to
the digit failure exit 4961 with the cursor `k` in register 193 and zero in
registers 2288 and 2315. -/
theorem overflow' (hc : (P.env t).code = gadget_kernel.body) (hw : (P.env t).window = 0)
    (hk : k ≤ attempts) (far : attempts < k+3) (h : Abs s 2871 ρ)
    (test : look ρ 2571 = some (u 2)) (cur : look ρ 2560 = some (u k)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 4961 (full' k ++ ρ) := by
  obtain ⟨a,run,ha⟩ := probe' (R := R) (M := M) (N := N) hc hw hk h test cur
  rw [probed',ite_eq_left far] at ha
  obtain ⟨z,jump,hz⟩ := taken (R := R) (M := M) (N := N) (v := 1) ha hc (dest := 4961)
    (p := 2575) rfl rfl (by decide)
  exact ⟨z,run.before jump,hz⟩

/-- Instructions 2871 to 2881 of a lane whose broadcast test is 2 and whose
cursor leaves room, up to the predicate of the winner. -/
private theorem compare' (hc : (P.env t).code = gadget_kernel.body)
    (hw : (P.env t).window = 0) (room : k+3 ≤ attempts) (hw' : w < 2^32) (hl : l < 2^32)
    (h : Abs s 2871 ρ) (test : look ρ 2571 = some (u 2)) (cur : look ρ 2560 = some (u k))
    (win : look ρ 2558 = some (u w)) (lane : look ρ 187 = some (u l)) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z 2882 ((193,u (k+3))::(2576,if w = l then 0 else 1)::(2315,0)::(2288,0)::
        (2575,0)::(2574,u (k+3))::(2573,0)::ρ) := by
  obtain ⟨a,run,ha⟩ := probe' (R := R) (M := M) (N := N) hc hw (by omega) h test cur
  rw [probed',ite_eq_right (by omega)] at ha
  obtain ⟨b,stay,hb⟩ := fall (R := R) (M := M) (N := N) ha hc (dest := 4961) (p := 2575)
    rfl rfl
  have keep : ∀ {r : ℕ} {v : UInt64}, r ≠ 193 → r < 2288 ∨ (2315 < r ∧ r < 2573) →
      look ρ r = some v →
      look ([(193,u k),(2315,0),(2288,0),(2575,0),(2574,u (k+3)),(2573,0)] ++ ρ) r =
        some v := by
    intro r v h193 hr old
    simp only [List.cons_append,List.nil_append]
    rw [look_skip (Ne.symm h193),look_skip (by omega),look_skip (by omega),
      look_skip (by omega),look_skip (by omega),look_skip (by omega)]
    exact old
  have e : Roots.exec ((gadget_kernel.body.drop 2880).take 2)
      [(2558,u w),(187,u l),(2574,u (k+3))] =
      some ([(193,u (k+3)),(2576,if (u w).toNat % 2^32 = (u l).toNat % 2^32 then 0 else 1)] ++
        [(2558,u w),(187,u l),(2574,u (k+3))]) := rfl
  rw [neFlag hw' hl] at e
  obtain ⟨z,more,hz⟩ := seg (R := R) (M := M) (N := N) hc hw hb
    (A := [(2558,u w),(187,u l),(2574,u (k+3))])
    ⟨keep (by decide) (by decide) win,keep (by decide) (by decide) lane,rfl,trivial⟩ 2 e rfl
  exact ⟨z,run.before (stay.before more),
    shadow (X := [(193,u (k+3)),(2576,if w = l then 0 else 1)]) rfl hz⟩

/-- Instructions 2871 to 2882 of a lane other than the winner whose
broadcast test is 2 and whose cursor leaves room: the lane takes the branch
to instruction 4948 with the cursor `k+3` in register 193. -/
theorem lose' (hc : (P.env t).code = gadget_kernel.body) (hw : (P.env t).window = 0)
    (room : k+3 ≤ attempts) (hw' : w < 2^32) (hl : l < 2^32) (ne : w ≠ l)
    (h : Abs s 2871 ρ) (test : look ρ 2571 = some (u 2)) (cur : look ρ 2560 = some (u k))
    (win : look ρ 2558 = some (u w)) (lane : look ρ 187 = some (u l)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 4948 (loser' k ++ ρ) := by
  obtain ⟨a,run,ha⟩ := compare' (R := R) (M := M) (N := N) hc hw room hw' hl h test cur
    win lane
  rw [ite_eq_right ne] at ha
  obtain ⟨z,jump,hz⟩ := taken (R := R) (M := M) (N := N) (v := 1) ha hc (dest := 4948)
    (p := 2576) rfl rfl (by decide)
  exact ⟨z,run.before jump,hz⟩

/-- Instructions 2871 to 2882 of the winner when the broadcast test is 2 and
the cursor leaves room: the lane falls through to instruction 2883 with the
cursor `k+3` in registers 193 and 2574. Register 2560 still holds `k`. -/
theorem win' (hc : (P.env t).code = gadget_kernel.body) (hw : (P.env t).window = 0)
    (room : k+3 ≤ attempts) (hl : l < 2^32)
    (h : Abs s 2871 ρ) (test : look ρ 2571 = some (u 2)) (cur : look ρ 2560 = some (u k))
    (win : look ρ 2558 = some (u l)) (lane : look ρ 187 = some (u l)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 2883 (winner' k ++ ρ) := by
  obtain ⟨a,run,ha⟩ := compare' (R := R) (M := M) (N := N) hc hw room hl hl h test cur
    win lane
  rw [ite_eq_left rfl] at ha
  obtain ⟨z,stay,hz⟩ := fall (R := R) (M := M) (N := N) ha hc (dest := 4948) (p := 2576)
    rfl rfl
  exact ⟨z,run.before stay,hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Tie.Guard

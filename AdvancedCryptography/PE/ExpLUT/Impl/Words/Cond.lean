import SigabaNeoStd.Machines.Prog.WordMod

/-!
# Conditional blocks and one-bit logic for oblivious word machines

Small generic blocks for the word machines of the ExpLUT Components, independent of the Component tape layout:

* one-bit digit operations (`orOp`, `andOp`, `andNotOp`, `notAndOp`, `norOp`, `orNotOp`,
  `oneOp`) and their action on one-bit words (`carryOp_one`);
* `condCarry f i j op₁ op₂`: `carry op₁ i j` if the first bit of `f` is set, else `carry op₂ i j`;
  both branches have the same skeleton, so the block is oblivious (`obl_condCarry`);
* `oblTac`: proves `Obl p` for programs whose bit branches choose between programs with the same
  skeleton.
-/

namespace SigabaNeo.ComponentMachines.ExpLUTWords

open SigabaNeo.Tape SigabaNeo.Tape.Prog

variable {k : ℕ}

/-- `x ∨ y`. -/
def orOp : DigitOp := fun x y _ => (x || y, false)
/-- `x ∧ y`. -/
def andOp : DigitOp := fun x y _ => (x && y, false)
/-- `x ∧ ¬y`. -/
def andNotOp : DigitOp := fun x y _ => (x && !y, false)
/-- `¬x ∧ y`. -/
def notAndOp : DigitOp := fun x y _ => (!x && y, false)
/-- `¬x ∧ ¬y`. -/
def norOp : DigitOp := fun x y _ => (!x && !y, false)
/-- `x ∨ ¬y`. -/
def orNotOp : DigitOp := fun x y _ => (x || !y, false)
/-- The word `0…01` of the same width (the last digit `1`). -/
def oneOp : DigitOp := fun _ _ c => (!c, true)

theorem carryOp_one (f : DigitOp) (x : Bool) (ys : List Bool) :
    (carryOp f [x] ys).2 = [(f x (ys.headD false) false).1] := rfl

theorem carryOp_oneOp_snd : ∀ (xs ys : List Bool),
    (carryOp oneOp xs ys).2 = (List.replicate xs.length false ++ [true]).tail
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: xs, ys => by
    have h1 := carryOp_oneOp_snd (y :: xs) ys.tail
    have h2 : (carryOp oneOp (y :: xs) ys.tail).1 = true := by
      simp [carryOp, oneOp]
    simp only [carryOp] at h1 h2 ⊢
    rw [h1, h2]
    simp [oneOp, List.replicate_succ]

/-- `carry op₁ i j` if the first bit of `f` is set, else `carry op₂ i j`. -/
def condCarry (f i j : Fin k) (op₁ op₂ : DigitOp) : Prog k :=
  .ifBit f (.prim (.carry op₁ i j)) (.prim (.carry op₂ i j))

@[simp] theorem run_condCarry (f i j : Fin k) (op₁ op₂ : DigitOp) (s : Store k) :
    run (condCarry f i j op₁ op₂) s =
      Function.update s i (if hd (s f) = true then (carryOp op₁ (s i) (s j)).2
        else (carryOp op₂ (s i) (s j)).2) := by
  simp only [condCarry, run_ifBit, run_prim, Prim.apply]
  split_ifs <;> rfl

theorem obl_condCarry (f i j : Fin k) (op₁ op₂ : DigitOp) : (condCarry f i j op₁ op₂).Obl :=
  .ifBit _ (.prim _) (.prim _) rfl

/-! ### Conditional blocks -/

/-- Shift the first bit of `b` into `y` if the first bit of `g` is set. -/
def condPush (g y b : Fin k) : Prog k :=
  .ifBit g (push y b) (.ifBit b (.prim (.carry keepOp y y)) (.prim (.carry keepOp y y)))

@[simp] theorem run_condPush (g y b : Fin k) (s : Store k) :
    run (condPush g y b) s =
      Function.update s y (if hd (s g) = true then (s y ++ [hd (s b)]).tail else s y) := by
  simp only [condPush, run_ifBit, run_push, run_prim, Prim.apply, carryOp_keepOp,
    Function.update_eq_self, ite_self]
  split_ifs <;> simp

theorem obl_condPush (g y b : Fin k) : (condPush g y b).Obl :=
  .ifBit _ (.ifBit _ (.prim _) (.prim _) rfl) (.ifBit _ (.prim _) (.prim _) rfl) rfl

/-- If the first bit of `h` is set: `a := [r = z]`, `u := u ∨ a`, `r := r − o`. -/
def condDec (h r z a u o : Fin k) : Prog k :=
  .ifBit h (seqs (.prim (.eq r z a)) [.prim (.carry orOp u a), .prim (.carry subBit r o)])
    (seqs (.prim (.eq r z a)) [.prim (.carry keepOp u a), .prim (.carry keepOp r o)])

theorem run_condDec (h r z a u o : Fin k) (hra : r ≠ a) (hua : u ≠ a)
    (hur : u ≠ r) (hoa : o ≠ a) (hou : o ≠ u) (s : Store k) :
    run (condDec h r z a u o) s =
      Function.update (Function.update (Function.update s a [decide (s r = s z)]) u
        (if hd (s h) = true then (carryOp orOp (s u) [decide (s r = s z)]).2 else s u)) r
        (if hd (s h) = true then (carryOp subBit (s r) (s o)).2 else s r) := by
  simp only [condDec, run_ifBit, seqs, run_seq, run_prim, Prim.apply, carryOp_keepOp,
    Function.update_self, Function.update_of_ne hra, Function.update_of_ne hua,
    Function.update_of_ne hoa, Function.update_of_ne hou, Function.update_of_ne hur.symm]
  split_ifs
  · rfl
  · funext t
    by_cases h1 : t = r
    · subst h1; simp
    · by_cases h2 : t = u
      · subst h2; simp [h1]
      · simp [h1, h2]

theorem obl_condDec (h r z a u o : Fin k) : (condDec h r z a u o).Obl :=
  .ifBit _ (.seq (.prim _) (.seq (.prim _) (.prim _))) (.seq (.prim _) (.seq (.prim _) (.prim _))) rfl

/-- Prove `Obl p` when every bit branch chooses between programs with the same skeleton. -/
macro "oblTac" : tactic => `(tactic| (repeat' first
  | exact Obl.prim _
  | exact obl_condCarry _ _ _ _ _
  | exact obl_condPush _ _ _
  | exact obl_condDec _ _ _ _ _ _
  | apply Obl.seq
  | apply Obl.loop
  | apply Obl.ifBlank
  | (refine Obl.ifBit _ ?_ ?_ rfl)))

end SigabaNeo.ComponentMachines.ExpLUTWords

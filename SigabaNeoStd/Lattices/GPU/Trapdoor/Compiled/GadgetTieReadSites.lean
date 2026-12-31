import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetReadSites

/-!
# The three tie words of a winner of `gadget_kernel`

A lane that wins a tied round reads three more tape words before the exact
comparison. The cursor `k` is the first attempt of the three, and the words
are attempts `k`, `k+1` and `k+2` of coefficient `c`, that is the 64-bit
words `Read.index c k j` for `j < 3`. The guard before either site leaves
through the capacity exit unless `k+3 ≤ 896`.

* Instructions 421 to 438 end at instruction 439. They read the cursor from
  register 352 and leave the words in registers 373, 379 and 385.
* Instructions 2883 to 2901 end at instruction 2902. They read the cursor
  from register 2560, leave the constant 16 in register 2577 and the words
  in registers 2583, 2589 and 2595.

Both sites read the coefficient index from register 17 and the tape pointer
from register 16. The first site writes registers 368 to 385 and the second
writes registers 2577 to 2595. All other registers, among them every
predicate, keep the values listed before. No step writes memory.

The steps apply to any machine that runs the decoded body, to any memory and
to any state that holds the operands. The branches that lead to the sites
and the comparison that follows are not part of this file.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Tie
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open White.Entry (held unheld look_skip loadStep)
open Read (attempts scaleWord shiftWord)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {s : Thread} {ρ : SymRegs} {k c coins j : ℕ} {v : ℕ → UInt64}

/-! ## Word arithmetic -/

theorem baseWord (hk : k+3 ≤ attempts) : shl32 (u k) (UInt64.ofNat 10) = u (k*1024) := by
  unfold attempts at hk
  exact shiftWord (by omega)

theorem lowWord (hk : k+3 ≤ attempts) (hj : j < 3) :
    low32 (u ((k+j)*1024)) = u ((k+j)*1024) := by
  unfold attempts at hk
  exact low32_ofNat (by omega)

theorem stepWord (hk : k+3 ≤ attempts) (hj : j < 3) :
    low32 (u (k*1024) + UInt64.ofNat (j*1024)) = u ((k+j)*1024) := by
  unfold attempts at hk
  rw [← UInt64.ofNat_add,low32_ofNat (by omega),Nat.add_mul]

theorem indexWord : u ((k+j)*1024) + u c = u (Read.index c k j) :=
  (UInt64.ofNat_add _ _).symm

/-! ## Instructions 421 to 438 -/

/-- The registers that the first site reads. -/
def operands (coins c k : ℕ) : SymRegs := [(352,u k),(17,u c),(16,u coins)]

/-- The five address registers of tie word `j`, the first being `b`. -/
def address (b coins c k j : ℕ) : SymRegs :=
  [(b+4,addPtr coins (8*Read.index c k j)),(b+3,u (8*Read.index c k j)),(b+2,u (Read.index c k j)),
    (b+1,u ((k+j)*1024)),(b,u ((k+j)*1024))]

/-- Registers 368 to 385 once the three tie words `v` are loaded. -/
def fetched (coins c k : ℕ) (v : ℕ → UInt64) : SymRegs :=
  (385,v 2) :: address 380 coins c k 2 ++ (379,v 1) :: address 374 coins c k 1 ++
    (373,v 0) :: address 368 coins c k 0

private def raw0 (coins c k : ℕ) : SymRegs :=
  [(372,u coins + shl64 (low32 (shl32 (u k) (UInt64.ofNat 10)) + u c) (UInt64.ofNat 3)),
    (371,shl64 (low32 (shl32 (u k) (UInt64.ofNat 10)) + u c) (UInt64.ofNat 3)),
    (370,low32 (shl32 (u k) (UInt64.ofNat 10)) + u c),
    (369,low32 (shl32 (u k) (UInt64.ofNat 10))),(368,shl32 (u k) (UInt64.ofNat 10))]

private theorem raw0_eq (hk : k+3 ≤ attempts) : raw0 coins c k = address 368 coins c k 0 := by
  rw [raw0,baseWord hk,show k*1024 = (k+0)*1024 from rfl,lowWord hk (by decide),indexWord,
    scaleWord]
  rfl

private def raw (b j coins c k : ℕ) : SymRegs :=
  [(b+4,u coins + shl64 (low32 (low32 (u (k*1024) + UInt64.ofNat (j*1024))) + u c)
      (UInt64.ofNat 3)),
    (b+3,shl64 (low32 (low32 (u (k*1024) + UInt64.ofNat (j*1024))) + u c) (UInt64.ofNat 3)),
    (b+2,low32 (low32 (u (k*1024) + UInt64.ofNat (j*1024))) + u c),
    (b+1,low32 (low32 (u (k*1024) + UInt64.ofNat (j*1024)))),
    (b,low32 (u (k*1024) + UInt64.ofNat (j*1024)))]

private theorem raw_eq {b : ℕ} (hk : k+3 ≤ attempts) (hj : j < 3) :
    raw b j coins c k = address b coins c k j := by
  rw [raw,stepWord hk hj,lowWord hk hj,indexWord,scaleWord]
  rfl

theorem address_keep {b r : ℕ} (hr : r < b ∨ b+4 < r) :
    look (address b coins c k j ++ ρ) r = look ρ r := by
  simp only [address,List.cons_append,List.nil_append]
  rw [look_skip (by omega),look_skip (by omega),look_skip (by omega),look_skip (by omega),
    look_skip (by omega)]

theorem fetched_keep {r : ℕ} (hr : r < 368 ∨ 385 < r) :
    look (fetched coins c k v ++ ρ) r = look ρ r := by
  simp only [fetched,List.cons_append,List.append_assoc]
  rw [look_skip (by omega),address_keep (by omega),look_skip (by omega),
    address_keep (by omega),look_skip (by omega),address_keep (by omega)]

/-- The three tie words are in registers 373, 379 and 385. -/
theorem fetched_words :
    look (fetched coins c k v ++ ρ) 373 = some (v 0) ∧
    look (fetched coins c k v ++ ρ) 379 = some (v 1) ∧
    look (fetched coins c k v ++ ρ) 385 = some (v 2) :=
  ⟨rfl,rfl,rfl⟩

/-- Instructions 421 to 438 of a winner whose cursor is `k`: the lane loads
the tape words `Read.index c k j` for `j < 3` into registers 373, 379 and 385. -/
theorem read (hc : (P.env t).code = gadget_kernel.body) (hw : (P.env t).window = 0)
    (hk : k+3 ≤ attempts) (h : Abs s 421 ρ) (live : Live ρ (operands coins c k))
    (ld : ∀ j < 3, Load (P.env t) R M (.sp .global) 8
      (addPtr coins (8*Read.index c k j)).toNat (v j).toNat) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 439 (fetched coins c k v ++ ρ) := by
  have code : ∀ (pc n : ℕ) (j : ℕ) (hj : j < ((gadget_kernel.body.drop pc).take n).length),
      gadget_kernel.body[pc+j]? = some ((gadget_kernel.body.drop pc).take n)[j] := by
    intro pc n j hj
    rw [List.getElem_take,List.getElem_drop]
    exact List.getElem?_eq_getElem _
  -- word 0
  have e0 : Roots.exec ((gadget_kernel.body.drop 421).take 5) (operands coins c k) =
      some (raw0 coins c k ++ operands coins c k) := rfl
  rw [raw0_eq hk] at e0
  obtain ⟨a0,run0,h0⟩ := Roots.run (R := R) (M := M) (N := N) hc hw (held h live)
    (is := (gadget_kernel.body.drop 421).take 5) (code 421 5) (Roots.exec_append e0)
  obtain ⟨b0,load0,g0⟩ := loadStep (R := R) (M := M) (N := N) (v := v 0) h0 hc hw
    (sp := .sp .global) (w := 8) (d := 373) (a := .disp 372 64 0) rfl rfl (ld 0 (by decide))
  -- word 1
  have e1 : Roots.exec ((gadget_kernel.body.drop 427).take 5)
      ((373,v 0) :: address 368 coins c k 0 ++ operands coins c k) =
      some (raw 374 1 coins c k ++ ((373,v 0) :: address 368 coins c k 0 ++
        operands coins c k)) := rfl
  rw [raw_eq hk (by decide)] at e1
  have g0' : Abs b0 427 (((373,v 0) :: address 368 coins c k 0 ++ operands coins c k) ++ ρ) :=
    g0
  obtain ⟨a1,run1,h1⟩ := Roots.run (R := R) (M := M) (N := N) hc hw g0'
    (is := (gadget_kernel.body.drop 427).take 5) (code 427 5) (Roots.exec_append e1)
  obtain ⟨b1,load1,g1⟩ := loadStep (R := R) (M := M) (N := N) (v := v 1) h1 hc hw
    (sp := .sp .global) (w := 8) (d := 379) (a := .disp 378 64 0) rfl rfl (ld 1 (by decide))
  -- word 2
  have e2 : Roots.exec ((gadget_kernel.body.drop 433).take 5)
      ((379,v 1) :: address 374 coins c k 1 ++ (373,v 0) :: address 368 coins c k 0 ++
        operands coins c k) =
      some (raw 380 2 coins c k ++ ((379,v 1) :: address 374 coins c k 1 ++
        (373,v 0) :: address 368 coins c k 0 ++ operands coins c k)) := rfl
  rw [raw_eq hk (by decide)] at e2
  have g1' : Abs b1 433 (((379,v 1) :: address 374 coins c k 1 ++
      (373,v 0) :: address 368 coins c k 0 ++ operands coins c k) ++ ρ) := g1
  obtain ⟨a2,run2,h2⟩ := Roots.run (R := R) (M := M) (N := N) hc hw g1'
    (is := (gadget_kernel.body.drop 433).take 5) (code 433 5) (Roots.exec_append e2)
  obtain ⟨z,load2,g2⟩ := loadStep (R := R) (M := M) (N := N) (v := v 2) h2 hc hw
    (sp := .sp .global) (w := 8) (d := 385) (a := .disp 384 64 0) rfl rfl (ld 2 (by decide))
  have g2' : Abs z 439 (fetched coins c k v ++ (operands coins c k ++ ρ)) := g2
  exact ⟨z,run0.before (load0.before (run1.before (load1.before (run2.before load2)))),
    unheld g2' live⟩

/-! ## Instructions 2883 to 2901 -/

/-- The registers that the second site reads. -/
def operands' (coins c k : ℕ) : SymRegs := [(2560,u k),(17,u c),(16,u coins)]

/-- Registers 2577 to 2595 once the three tie words `v` are loaded. Register
2577 holds the constant 16 of the comparison. -/
def fetched' (coins c k : ℕ) (v : ℕ → UInt64) : SymRegs :=
  (2595,v 2) :: address 2590 coins c k 2 ++ (2589,v 1) :: address 2584 coins c k 1 ++
    (2583,v 0) :: address 2578 coins c k 0 ++ [(2577,16)]

private def raw0' (coins c k : ℕ) : SymRegs :=
  [(2582,u coins + shl64 (low32 (shl32 (u k) (UInt64.ofNat 10)) + u c) (UInt64.ofNat 3)),
    (2581,shl64 (low32 (shl32 (u k) (UInt64.ofNat 10)) + u c) (UInt64.ofNat 3)),
    (2580,low32 (shl32 (u k) (UInt64.ofNat 10)) + u c),
    (2579,low32 (shl32 (u k) (UInt64.ofNat 10))),(2578,shl32 (u k) (UInt64.ofNat 10)),
    (2577,UInt64.ofNat 16)]

private theorem raw0'_eq (hk : k+3 ≤ attempts) :
    raw0' coins c k = address 2578 coins c k 0 ++ [(2577,16)] := by
  rw [raw0',baseWord hk,show k*1024 = (k+0)*1024 from rfl,lowWord hk (by decide),indexWord,
    scaleWord]
  rfl

theorem fetched'_keep {r : ℕ} (hr : r < 2577 ∨ 2595 < r) :
    look (fetched' coins c k v ++ ρ) r = look ρ r := by
  simp only [fetched',List.cons_append,List.append_assoc,List.nil_append]
  rw [look_skip (by omega),address_keep (by omega),look_skip (by omega),
    address_keep (by omega),look_skip (by omega),address_keep (by omega),look_skip (by omega)]

/-- The constant 16 is in register 2577 and the three tie words are in
registers 2583, 2589 and 2595. -/
theorem fetched'_words :
    look (fetched' coins c k v ++ ρ) 2577 = some 16 ∧
    look (fetched' coins c k v ++ ρ) 2583 = some (v 0) ∧
    look (fetched' coins c k v ++ ρ) 2589 = some (v 1) ∧
    look (fetched' coins c k v ++ ρ) 2595 = some (v 2) :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- Instructions 2883 to 2901 of a winner whose cursor is `k`: the lane loads
the tape words `Read.index c k j` for `j < 3` into registers 2583, 2589 and 2595. -/
theorem read' (hc : (P.env t).code = gadget_kernel.body) (hw : (P.env t).window = 0)
    (hk : k+3 ≤ attempts) (h : Abs s 2883 ρ) (live : Live ρ (operands' coins c k))
    (ld : ∀ j < 3, Load (P.env t) R M (.sp .global) 8
      (addPtr coins (8*Read.index c k j)).toNat (v j).toNat) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 2902 (fetched' coins c k v ++ ρ) := by
  have code : ∀ (pc n : ℕ) (j : ℕ) (hj : j < ((gadget_kernel.body.drop pc).take n).length),
      gadget_kernel.body[pc+j]? = some ((gadget_kernel.body.drop pc).take n)[j] := by
    intro pc n j hj
    rw [List.getElem_take,List.getElem_drop]
    exact List.getElem?_eq_getElem _
  -- the constant and word 0
  have e0 : Roots.exec ((gadget_kernel.body.drop 2883).take 6) (operands' coins c k) =
      some (raw0' coins c k ++ operands' coins c k) := rfl
  rw [raw0'_eq hk] at e0
  obtain ⟨a0,run0,h0⟩ := Roots.run (R := R) (M := M) (N := N) hc hw (held h live)
    (is := (gadget_kernel.body.drop 2883).take 6) (code 2883 6) (Roots.exec_append e0)
  obtain ⟨b0,load0,g0⟩ := loadStep (R := R) (M := M) (N := N) (v := v 0) h0 hc hw
    (sp := .sp .global) (w := 8) (d := 2583) (a := .disp 2582 64 0) rfl rfl (ld 0 (by decide))
  -- word 1
  have e1 : Roots.exec ((gadget_kernel.body.drop 2890).take 5)
      ((2583,v 0) :: address 2578 coins c k 0 ++ [(2577,16)] ++ operands' coins c k) =
      some (raw 2584 1 coins c k ++ ((2583,v 0) :: address 2578 coins c k 0 ++ [(2577,16)] ++
        operands' coins c k)) := rfl
  rw [raw_eq hk (by decide)] at e1
  have g0' : Abs b0 2890 (((2583,v 0) :: address 2578 coins c k 0 ++ [(2577,16)] ++
      operands' coins c k) ++ ρ) := g0
  obtain ⟨a1,run1,h1⟩ := Roots.run (R := R) (M := M) (N := N) hc hw g0'
    (is := (gadget_kernel.body.drop 2890).take 5) (code 2890 5) (Roots.exec_append e1)
  obtain ⟨b1,load1,g1⟩ := loadStep (R := R) (M := M) (N := N) (v := v 1) h1 hc hw
    (sp := .sp .global) (w := 8) (d := 2589) (a := .disp 2588 64 0) rfl rfl (ld 1 (by decide))
  -- word 2
  have e2 : Roots.exec ((gadget_kernel.body.drop 2896).take 5)
      ((2589,v 1) :: address 2584 coins c k 1 ++ (2583,v 0) :: address 2578 coins c k 0 ++
        [(2577,16)] ++ operands' coins c k) =
      some (raw 2590 2 coins c k ++ ((2589,v 1) :: address 2584 coins c k 1 ++
        (2583,v 0) :: address 2578 coins c k 0 ++ [(2577,16)] ++ operands' coins c k)) := rfl
  rw [raw_eq hk (by decide)] at e2
  have g1' : Abs b1 2896 (((2589,v 1) :: address 2584 coins c k 1 ++
      (2583,v 0) :: address 2578 coins c k 0 ++ [(2577,16)] ++ operands' coins c k) ++ ρ) := g1
  obtain ⟨a2,run2,h2⟩ := Roots.run (R := R) (M := M) (N := N) hc hw g1'
    (is := (gadget_kernel.body.drop 2896).take 5) (code 2896 5) (Roots.exec_append e2)
  obtain ⟨z,load2,g2⟩ := loadStep (R := R) (M := M) (N := N) (v := v 2) h2 hc hw
    (sp := .sp .global) (w := 8) (d := 2595) (a := .disp 2594 64 0) rfl rfl (ld 2 (by decide))
  have g2' : Abs z 2902 (fetched' coins c k v ++ (operands' coins c k ++ ρ)) := g2
  exact ⟨z,run0.before (load0.before (run1.before (load1.before (run2.before load2)))),
    unheld g2' live⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Tie

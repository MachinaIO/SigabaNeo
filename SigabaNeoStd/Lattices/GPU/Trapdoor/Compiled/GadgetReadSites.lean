import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetReadWords

/-!
# The two tape reads of a round of `gadget_kernel`

A round reads the tape twice with the same address computation.

* Instructions 225 to 235 end at instruction 236 with the word in register
  197. Out of range the register holds the copy of register 166.
* Instructions 2679 to 2690 end at instruction 2691 with the word in register
  2403. Out of range the register holds the zero of instruction 2682.

Both sites read the round counter `k` from register 193, the lane offset `l`
from register 187, the coefficient index `c` from register 17 and the tape
pointer from register 16. An attempt `k+l` below 896 falls through the guard
and loads the 64-bit word `(k+l)*1024+c`. Any other attempt takes the guard
and touches no memory.

The steps apply to any machine that runs the decoded body, to any memory and
to any state that holds the operands, so they serve every round. The first
site writes registers 194 to 202 and the second writes registers 2399 to
2408. All other registers, among them every predicate, keep the values listed
before. No step writes memory.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Read
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open White.Entry (held unheld look_skip loadStep)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {s : Thread} {ρ : SymRegs} {k l c coins : ℕ} {z v b : UInt64}

/-- A later pair of a written register is not visible. -/
theorem look_shadow {a r : ℕ} {x y : UInt64} {A B : SymRegs} :
    look ((a,x) :: (A ++ (a,y) :: B)) r = look ((a,x) :: (A ++ B)) r := by
  rw [look,look]
  cases hb : Nat.beq a r
  · simp only [Bool.cond_false]
    rw [Roots.look_append,Roots.look_append,look,hb]
    rfl
  · rfl

private theorem shiftLow (hv : Valid k l) :
    low32 (shl32 (u (k+l)) (UInt64.ofNat 10)) = u ((k+l)*1024) := by
  unfold Valid attempts at hv
  rw [shiftWord (by omega),low32_ofNat (by omega)]

private theorem shiftRaw (hv : Valid k l) :
    shl32 (u (k+l)) (UInt64.ofNat 10) = u ((k+l)*1024) := by
  unfold Valid attempts at hv
  exact shiftWord (by omega)

private theorem indexWord : u ((k+l)*1024) + u c = u (index c k l) :=
  (UInt64.ofNat_add _ _).symm

/-! ## Instructions 225 to 235 -/

/-- The registers that the first site reads. Register 166 holds `z`. -/
def operands (coins c k l : ℕ) (z : UInt64) : SymRegs :=
  [(193,u k),(187,u l),(166,z),(17,u c),(16,u coins)]

/-- Registers 194 to 197 at the guard of instruction 229 with the flag `b`. -/
def gate (k l : ℕ) (z b : UInt64) : SymRegs :=
  [(197,z),(196,b),(195,u (k+l+1)),(194,u (k+l))]

/-- Registers 198 to 202 of the address of the tape word. -/
def address (coins c k l : ℕ) : SymRegs :=
  [(202,addPtr coins (8*index c k l)),(201,u (8*index c k l)),(200,u (index c k l)),
    (199,u ((k+l)*1024)),(198,u ((k+l)*1024))]

/-- Registers 194 to 202 once the tape word `v` is loaded. -/
def fetched (coins c k l : ℕ) (v : UInt64) : SymRegs :=
  (197,v) :: address coins c k l ++ [(196,0),(195,u (k+l+1)),(194,u (k+l))]

private def rawGate (k l : ℕ) (z : UInt64) : SymRegs :=
  [(197,z),
    (196,if (UInt64.ofNat 896).toNat % 2^32 <
      (low32 (low32 (u k + u l) + UInt64.ofNat 1)).toNat % 2^32 then 1 else 0),
    (195,low32 (low32 (u k + u l) + UInt64.ofNat 1)),(194,low32 (u k + u l))]

private theorem rawGate_eq (hk : k+l+1 < 2^32) :
    rawGate k l z = gate k l z (if Valid k l then 0 else 1) := by
  rw [rawGate,sumWord (by omega),nextWord hk,flagWord hk]
  rfl

private def rawAddress (coins c k l : ℕ) : SymRegs :=
  [(202,u coins + shl64 (low32 (shl32 (u (k+l)) (UInt64.ofNat 10)) + u c) (UInt64.ofNat 3)),
    (201,shl64 (low32 (shl32 (u (k+l)) (UInt64.ofNat 10)) + u c) (UInt64.ofNat 3)),
    (200,low32 (shl32 (u (k+l)) (UInt64.ofNat 10)) + u c),
    (199,low32 (shl32 (u (k+l)) (UInt64.ofNat 10))),(198,shl32 (u (k+l)) (UInt64.ofNat 10))]

private theorem rawAddress_eq (hv : Valid k l) :
    rawAddress coins c k l = address coins c k l := by
  rw [rawAddress,shiftLow hv,shiftRaw hv,indexWord,scaleWord]
  rfl

theorem gate_keep {r : ℕ} (hr : r < 194 ∨ 197 < r) : look (gate k l z b ++ ρ) r = look ρ r := by
  simp only [gate,List.cons_append,List.nil_append]
  rw [look_skip (by omega),look_skip (by omega),look_skip (by omega),look_skip (by omega)]

theorem fetched_keep {r : ℕ} (hr : r < 194 ∨ 202 < r) :
    look (fetched coins c k l v ++ ρ) r = look ρ r := by
  simp only [fetched,address,List.cons_append,List.nil_append]
  rw [look_skip (by omega),look_skip (by omega),look_skip (by omega),look_skip (by omega),
    look_skip (by omega),look_skip (by omega),look_skip (by omega),look_skip (by omega),
    look_skip (by omega)]

/-- Instructions 225 to 228: the attempt and its range test. -/
theorem test (hc : (P.env t).code = gadget_kernel.body) (hw : (P.env t).window = 0)
    (hk : k+l+1 < 2^32) (h : Abs s 225 (operands coins c k l z ++ ρ)) :
    ∃ a, Lane P t R M N s a blank ∧
      Abs a 229 (gate k l z (if Valid k l then 0 else 1) ++ (operands coins c k l z ++ ρ)) := by
  have he : Roots.exec ((gadget_kernel.body.drop 225).take 4) (operands coins c k l z) =
      some (rawGate k l z ++ operands coins c k l z) := rfl
  rw [rawGate_eq hk] at he
  exact Roots.run (R := R) (M := M) (N := N) hc hw h
    (is := (gadget_kernel.body.drop 225).take 4) (fun j hj => by
      rw [List.getElem_take,List.getElem_drop]
      exact List.getElem?_eq_getElem _) (Roots.exec_append he)

/-- Instructions 225 to 229 on an attempt beyond the tape: the lane takes the
guard and register 197 keeps the value `z` of register 166. -/
theorem miss (hc : (P.env t).code = gadget_kernel.body) (hw : (P.env t).window = 0)
    (hk : k+l+1 < 2^32) (hv : ¬Valid k l) (h : Abs s 225 ρ)
    (live : Live ρ (operands coins c k l z)) :
    ∃ y, Lane P t R M N s y blank ∧ Abs y 236 (gate k l z 1 ++ ρ) := by
  obtain ⟨a,first,ha⟩ := test (R := R) (M := M) (N := N) hc hw hk (held h live)
  rw [ite_eq_right hv] at ha
  obtain ⟨y,jump,hy⟩ := taken (P := P) (t := t) (R := R) (M := M) (N := N) (v := 1) ha hc
    (dest := 236) (p := 196) rfl rfl (by decide)
  exact ⟨y,first.before jump,unheld hy live⟩

/-- Instructions 225 to 235 on an attempt on the tape: the lane loads the
word `(k+l)*1024+c` into register 197. -/
theorem hit (hc : (P.env t).code = gadget_kernel.body) (hw : (P.env t).window = 0)
    (hv : Valid k l) (h : Abs s 225 ρ) (live : Live ρ (operands coins c k l z))
    (ld : Load (P.env t) R M (.sp .global) 8 (addPtr coins (8*index c k l)).toNat v.toNat) :
    ∃ y, Lane P t R M N s y blank ∧ Abs y 236 (fetched coins c k l v ++ ρ) := by
  have hk : k+l+1 < 2^32 := by unfold Valid attempts at hv; omega
  obtain ⟨a,first,ha⟩ := test (R := R) (M := M) (N := N) hc hw hk (held h live)
  rw [ite_eq_left hv] at ha
  obtain ⟨d,stay,hd⟩ := fall (P := P) (t := t) (R := R) (M := M) (N := N) ha hc
    (dest := 236) (p := 196) rfl rfl
  have he : Roots.exec ((gadget_kernel.body.drop 230).take 5)
      (gate k l z 0 ++ operands coins c k l z) =
      some (rawAddress coins c k l ++ (gate k l z 0 ++ operands coins c k l z)) := rfl
  rw [rawAddress_eq hv] at he
  have hd' : Abs d 230 ((gate k l z 0 ++ operands coins c k l z) ++ ρ) := hd
  obtain ⟨e,run,he'⟩ := Roots.run (R := R) (M := M) (N := N) hc hw hd'
    (is := (gadget_kernel.body.drop 230).take 5) (fun j hj => by
      rw [List.getElem_take,List.getElem_drop]
      exact List.getElem?_eq_getElem _) (Roots.exec_append he)
  obtain ⟨y,last,hy⟩ := loadStep (R := R) (M := M) (N := N) (v := v) he' hc hw
    (sp := .sp .global) (w := 8) (d := 197) (a := .disp 202 64 0) rfl rfl ld
  have hy' : Abs y 236 (((197,v) :: address coins c k l ++ gate k l z 0) ++
      (operands coins c k l z ++ ρ)) := hy
  refine ⟨y,first.before (stay.before (run.before last)),(unheld hy' live).sub ?_⟩
  intro r x hx
  have e := look_shadow (r := r) (a := 197) (x := v) (y := z) (A := address coins c k l)
    (B := [(196,0),(195,u (k+l+1)),(194,u (k+l))] ++ ρ)
  simp only [fetched,address,gate,List.cons_append,List.nil_append] at e hx ⊢
  exact e.trans hx

/-- Instructions 225 to 235 in either case. Register 197 holds the loaded
word on the tape and `z` beyond it. Every register outside 194 to 202 keeps
the value listed before. -/
theorem read (hc : (P.env t).code = gadget_kernel.body) (hw : (P.env t).window = 0)
    (hk : k+l+1 < 2^32) (h : Abs s 225 ρ) (live : Live ρ (operands coins c k l z))
    (ld : Valid k l →
      Load (P.env t) R M (.sp .global) 8 (addPtr coins (8*index c k l)).toNat v.toNat) :
    ∃ y σ, Lane P t R M N s y blank ∧ Abs y 236 σ ∧
      look σ 197 = some (if Valid k l then v else z) ∧
      ∀ r, r < 194 ∨ 202 < r → look σ r = look ρ r := by
  by_cases hv : Valid k l
  · obtain ⟨y,run,hy⟩ := hit (R := R) (M := M) (N := N) hc hw hv h live (ld hv)
    exact ⟨y,_,run,hy,by rw [ite_eq_left hv]; rfl,fun r hr => fetched_keep hr⟩
  · obtain ⟨y,run,hy⟩ := miss (R := R) (M := M) (N := N) hc hw hk hv h live
    exact ⟨y,_,run,hy,by rw [ite_eq_right hv]; rfl,fun r hr => gate_keep (by omega)⟩

/-! ## Instructions 2679 to 2690 -/

/-- The registers that the second site reads. -/
def operands' (coins c k l : ℕ) : SymRegs := [(193,u k),(187,u l),(17,u c),(16,u coins)]

/-- Registers 2399 to 2403 at the guard of instruction 2684 with the flag `b`. -/
def gate' (k l : ℕ) (b : UInt64) : SymRegs :=
  [(2403,0),(2402,0),(2401,b),(2400,u (k+l+1)),(2399,u (k+l))]

/-- Registers 2404 to 2408 of the address of the tape word. -/
def address' (coins c k l : ℕ) : SymRegs :=
  [(2408,addPtr coins (8*index c k l)),(2407,u (8*index c k l)),(2406,u (index c k l)),
    (2405,u ((k+l)*1024)),(2404,u ((k+l)*1024))]

/-- Registers 2399 to 2408 once the tape word `v` is loaded. -/
def fetched' (coins c k l : ℕ) (v : UInt64) : SymRegs :=
  (2403,v) :: address' coins c k l ++ [(2402,0),(2401,0),(2400,u (k+l+1)),(2399,u (k+l))]

private def rawGate' (k l : ℕ) : SymRegs :=
  [(2403,UInt64.ofNat 0),(2402,UInt64.ofNat 0),
    (2401,if (UInt64.ofNat 896).toNat % 2^32 <
      (low32 (low32 (u k + u l) + UInt64.ofNat 1)).toNat % 2^32 then 1 else 0),
    (2400,low32 (low32 (u k + u l) + UInt64.ofNat 1)),(2399,low32 (u k + u l))]

private theorem rawGate'_eq (hk : k+l+1 < 2^32) :
    rawGate' k l = gate' k l (if Valid k l then 0 else 1) := by
  rw [rawGate',sumWord (by omega),nextWord hk,flagWord hk]
  rfl

private def rawAddress' (coins c k l : ℕ) : SymRegs :=
  [(2408,u coins + shl64 (low32 (shl32 (u (k+l)) (UInt64.ofNat 10)) + u c) (UInt64.ofNat 3)),
    (2407,shl64 (low32 (shl32 (u (k+l)) (UInt64.ofNat 10)) + u c) (UInt64.ofNat 3)),
    (2406,low32 (shl32 (u (k+l)) (UInt64.ofNat 10)) + u c),
    (2405,low32 (shl32 (u (k+l)) (UInt64.ofNat 10))),(2404,shl32 (u (k+l)) (UInt64.ofNat 10))]

private theorem rawAddress'_eq (hv : Valid k l) :
    rawAddress' coins c k l = address' coins c k l := by
  rw [rawAddress',shiftLow hv,shiftRaw hv,indexWord,scaleWord]
  rfl

theorem gate'_keep {r : ℕ} (hr : r < 2399 ∨ 2403 < r) :
    look (gate' k l b ++ ρ) r = look ρ r := by
  simp only [gate',List.cons_append,List.nil_append]
  rw [look_skip (by omega),look_skip (by omega),look_skip (by omega),look_skip (by omega),
    look_skip (by omega)]

theorem fetched'_keep {r : ℕ} (hr : r < 2399 ∨ 2408 < r) :
    look (fetched' coins c k l v ++ ρ) r = look ρ r := by
  simp only [fetched',address',List.cons_append,List.nil_append]
  rw [look_skip (by omega),look_skip (by omega),look_skip (by omega),look_skip (by omega),
    look_skip (by omega),look_skip (by omega),look_skip (by omega),look_skip (by omega),
    look_skip (by omega),look_skip (by omega)]

/-- Instructions 2679 to 2683: the attempt and its range test. -/
theorem test' (hc : (P.env t).code = gadget_kernel.body) (hw : (P.env t).window = 0)
    (hk : k+l+1 < 2^32) (h : Abs s 2679 (operands' coins c k l ++ ρ)) :
    ∃ a, Lane P t R M N s a blank ∧
      Abs a 2684 (gate' k l (if Valid k l then 0 else 1) ++ (operands' coins c k l ++ ρ)) := by
  have he : Roots.exec ((gadget_kernel.body.drop 2679).take 5) (operands' coins c k l) =
      some (rawGate' k l ++ operands' coins c k l) := rfl
  rw [rawGate'_eq hk] at he
  exact Roots.run (R := R) (M := M) (N := N) hc hw h
    (is := (gadget_kernel.body.drop 2679).take 5) (fun j hj => by
      rw [List.getElem_take,List.getElem_drop]
      exact List.getElem?_eq_getElem _) (Roots.exec_append he)

/-- Instructions 2679 to 2684 on an attempt beyond the tape: the lane takes
the guard and register 2403 holds zero. -/
theorem miss' (hc : (P.env t).code = gadget_kernel.body) (hw : (P.env t).window = 0)
    (hk : k+l+1 < 2^32) (hv : ¬Valid k l) (h : Abs s 2679 ρ)
    (live : Live ρ (operands' coins c k l)) :
    ∃ y, Lane P t R M N s y blank ∧ Abs y 2691 (gate' k l 1 ++ ρ) := by
  obtain ⟨a,first,ha⟩ := test' (R := R) (M := M) (N := N) hc hw hk (held h live)
  rw [ite_eq_right hv] at ha
  obtain ⟨y,jump,hy⟩ := taken (P := P) (t := t) (R := R) (M := M) (N := N) (v := 1) ha hc
    (dest := 2691) (p := 2401) rfl rfl (by decide)
  exact ⟨y,first.before jump,unheld hy live⟩

/-- Instructions 2679 to 2690 on an attempt on the tape: the lane loads the
word `(k+l)*1024+c` into register 2403. -/
theorem hit' (hc : (P.env t).code = gadget_kernel.body) (hw : (P.env t).window = 0)
    (hv : Valid k l) (h : Abs s 2679 ρ) (live : Live ρ (operands' coins c k l))
    (ld : Load (P.env t) R M (.sp .global) 8 (addPtr coins (8*index c k l)).toNat v.toNat) :
    ∃ y, Lane P t R M N s y blank ∧ Abs y 2691 (fetched' coins c k l v ++ ρ) := by
  have hk : k+l+1 < 2^32 := by unfold Valid attempts at hv; omega
  obtain ⟨a,first,ha⟩ := test' (R := R) (M := M) (N := N) hc hw hk (held h live)
  rw [ite_eq_left hv] at ha
  obtain ⟨d,stay,hd⟩ := fall (P := P) (t := t) (R := R) (M := M) (N := N) ha hc
    (dest := 2691) (p := 2401) rfl rfl
  have he : Roots.exec ((gadget_kernel.body.drop 2685).take 5)
      (gate' k l 0 ++ operands' coins c k l) =
      some (rawAddress' coins c k l ++ (gate' k l 0 ++ operands' coins c k l)) := rfl
  rw [rawAddress'_eq hv] at he
  have hd' : Abs d 2685 ((gate' k l 0 ++ operands' coins c k l) ++ ρ) := hd
  obtain ⟨e,run,he'⟩ := Roots.run (R := R) (M := M) (N := N) hc hw hd'
    (is := (gadget_kernel.body.drop 2685).take 5) (fun j hj => by
      rw [List.getElem_take,List.getElem_drop]
      exact List.getElem?_eq_getElem _) (Roots.exec_append he)
  obtain ⟨y,last,hy⟩ := loadStep (R := R) (M := M) (N := N) (v := v) he' hc hw
    (sp := .sp .global) (w := 8) (d := 2403) (a := .disp 2408 64 0) rfl rfl ld
  have hy' : Abs y 2691 (((2403,v) :: address' coins c k l ++ gate' k l 0) ++
      (operands' coins c k l ++ ρ)) := hy
  refine ⟨y,first.before (stay.before (run.before last)),(unheld hy' live).sub ?_⟩
  intro r x hx
  have e := look_shadow (r := r) (a := 2403) (x := v) (y := 0) (A := address' coins c k l)
    (B := [(2402,0),(2401,0),(2400,u (k+l+1)),(2399,u (k+l))] ++ ρ)
  simp only [fetched',address',gate',List.cons_append,List.nil_append] at e hx ⊢
  exact e.trans hx

/-- Instructions 2679 to 2690 in either case. Register 2403 holds the loaded
word on the tape and zero beyond it. Every register outside 2399 to 2408
keeps the value listed before. -/
theorem read' (hc : (P.env t).code = gadget_kernel.body) (hw : (P.env t).window = 0)
    (hk : k+l+1 < 2^32) (h : Abs s 2679 ρ) (live : Live ρ (operands' coins c k l))
    (ld : Valid k l →
      Load (P.env t) R M (.sp .global) 8 (addPtr coins (8*index c k l)).toNat v.toNat) :
    ∃ y σ, Lane P t R M N s y blank ∧ Abs y 2691 σ ∧
      look σ 2403 = some (if Valid k l then v else 0) ∧ look σ 2402 = some 0 ∧
      ∀ r, r < 2399 ∨ 2408 < r → look σ r = look ρ r := by
  by_cases hv : Valid k l
  · obtain ⟨y,run,hy⟩ := hit' (R := R) (M := M) (N := N) hc hw hv h live (ld hv)
    exact ⟨y,_,run,hy,by rw [ite_eq_left hv]; rfl,rfl,fun r hr => fetched'_keep hr⟩
  · obtain ⟨y,run,hy⟩ := miss' (R := R) (M := M) (N := N) hc hw hk hv h live
    exact ⟨y,_,run,hy,by rw [ite_eq_right hv]; rfl,rfl,fun r hr => gate'_keep (by omega)⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Read

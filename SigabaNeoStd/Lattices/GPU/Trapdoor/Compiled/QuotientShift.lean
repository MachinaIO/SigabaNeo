import SigabaNeoStd.GPU.PTX.Block.Symbolic
import SigabaNeoStd.Lattices.GPU.Trapdoor.Fixed

/-!
# The 256-bit left shift of the quotient remainder

The compiler keeps the eight remainder words in registers and unrolls the
descending loop of `Wide<8>::shl`. Each word is written back to its local
slot. The three compiled copies differ only by a register offset, so one
proof covers every site that carries a code certificate.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Shift
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- A compiled copy starts at `pc`. Register `ptr` addresses the local array. -/
structure Site where
  pc : ℕ
  ptr : ℕ

namespace Site

def offset (i : ℕ) : ℕ := [7,22,40,214,62,67,72,74].getD i 0

/-- The register that holds remainder word `i`. -/
def word (c : Site) (i : ℕ) : ℕ := c.ptr + offset i

/-- The loop counter and the copy made by the first instruction. -/
def count (c : Site) : ℕ := c.ptr+223
def copy (c : Site) : ℕ := c.ptr+224

/-- The first of the two temporaries used to update word `k`. -/
def temp (c : Site) (k : ℕ) : ℕ := c.ptr+225+2*(7-k)

def stop (c : Site) := c.pc+31

/-- The registers that the block leaves unchanged. -/
def Kept (c : Site) (r : ℕ) : Prop :=
  (∀ i < 8, r ≠ c.word i) ∧ (r < c.copy ∨ c.ptr+238 < r)

end Site

def round (c : Site) (k : ℕ) : List PInstr :=
  [(none,.alu (.shr 32 false) (c.temp k) [.reg (c.word (k-1)),.imm 31]),
   (none,.alu (.shl 32) (c.temp k+1) [.reg (c.word k),.imm 1]),
   (none,.alu (.or 32) (c.word k) [.reg (c.temp k),.reg (c.temp k+1)]),
   (none,.st .weak (.sp .local) 4 (.disp c.ptr 64 ((4*k : ℕ) : ℤ)) [.reg (c.word k)])]

def program (c : Site) : List PInstr :=
  (none,.alu .mov c.copy [.reg c.count]) ::
    (round c 7 ++ round c 6 ++ round c 5 ++ round c 4 ++ round c 3 ++ round c 2 ++ round c 1 ++
      [(none,.alu (.shl 32) (c.word 0) [.reg (c.word 0),.imm 1]),
       (none,.st .weak (.sp .local) 4 (.disp c.ptr 64 ((4*0 : ℕ) : ℤ)) [.reg (c.word 0)])])

/-- The thirty-one instructions of a site, with every operand and width. -/
def Code (c : Site) (C : List PInstr) : Prop := (C.drop c.pc).take 31 = program c

variable {c : Site} {C : List PInstr} {i j k m : ℕ}

theorem Code.get (h : Code c C) (hm : m < 31) : C[c.pc+m]? = (program c)[m]? := by
  rw [← h,List.getElem?_take_of_lt hm,List.getElem?_drop]

theorem Code.round (h : Code c C) (hj : j < 7) (hm : m < 4) :
    C[c.pc+(1+4*(6-j))+m]? = (round c (j+1))[m]? := by
  rw [Nat.add_assoc,h.get (by omega)]
  interval_cases j <;> interval_cases m <;> rfl

/-! ## Registers -/

theorem offset_range : ∀ i < 8, 7 ≤ Site.offset i ∧ Site.offset i ≤ 214 := by decide

theorem offset_inj : ∀ i < 8, ∀ k < 8, Site.offset i = Site.offset k → i = k := by decide

theorem word_ne (hi : i < 8) (hk : k < 8) (ne : i ≠ k) : c.word i ≠ c.word k :=
  fun e => ne (offset_inj i hi k hk (Nat.add_left_cancel e))

theorem word_range (hi : i < 8) : c.ptr < c.word i ∧ c.word i < c.count := by
  have := offset_range i hi
  unfold Site.word Site.count
  omega

theorem temp_range (hk : 1 ≤ k) : c.copy < c.temp k ∧ c.temp k+1 ≤ c.ptr+238 := by
  unfold Site.temp Site.copy
  omega

theorem Site.Kept.ptr (c : Site) : c.Kept c.ptr :=
  ⟨fun _ hi => (word_range hi).1.ne,.inl (by unfold Site.copy; omega)⟩

theorem Site.Kept.count (c : Site) : c.Kept c.count :=
  ⟨fun _ hi => (word_range hi).2.ne',.inl (by unfold Site.copy Site.count; omega)⟩

/-! ## Word arithmetic -/

theorem join (x : ℕ) (hj : j < 7) :
    (AluOp.or 32).apply [(AluOp.shr 32 false).apply [Fixed.word x j,31],
      (AluOp.shl 32).apply [Fixed.word x (j+1),1]] = Fixed.word (Fixed.shl 8 x) (j+1) := by
  have ha : Fixed.word x j < 2^32 := Nat.mod_lt _ (by decide)
  have hb : Fixed.word x (j+1) < 2^32 := Nat.mod_lt _ (by decide)
  have carry : Fixed.word x j / 2^31 < 2^1 := by omega
  have left : Fixed.word x (j+1) <<< 1 % 2^32 = 2^1 * (Fixed.word x (j+1) % 2^31) := by
    rw [Nat.shiftLeft_eq]
    omega
  have value : 2^1 * (Fixed.word x (j+1) % 2^31) + Fixed.word x j / 2^31 =
      Fixed.word (Fixed.shl 8 x) (j+1) := by
    unfold Fixed.word Fixed.shl
    interval_cases j <;> omega
  change ((Fixed.word x j % 2^32) >>> 31 ||| Fixed.word x (j+1) <<< 1 % 2^32) % 2^32 = _
  rw [Nat.mod_eq_of_lt ha,Nat.shiftRight_eq_div_pow,left,Nat.lor_comm,
    ← Nat.two_pow_add_eq_or_of_lt carry,value]
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))

theorem bottom (x : ℕ) :
    (AluOp.shl 32).apply [Fixed.word x 0,1] = Fixed.word (Fixed.shl 8 x) 0 := by
  change Fixed.word x 0 <<< 1 % 2^32 = _
  rw [Nat.shiftLeft_eq]
  unfold Fixed.word Fixed.shl
  omega

theorem address {l : ℕ} (room : l+32 ≤ 2^64) (hi : i < 8) :
    Lachesis.ofInt 64 ((l : ℤ) + ((4*i : ℕ) : ℤ)) = l+4*i := by
  unfold Lachesis.ofInt
  omega

/-! ## Instruction sequences that write memory -/

variable {T : Type} {P : Machine T} {t : T} {M N : Mem} {s z : Thread} {pc : ℕ}
  {W U : WriteSet} {r : Reg}

/-- A path that reads no memory. Its stores accumulate in `W`. -/
structure Run (P : Machine T) (t : T) (M N : Mem) (C : List PInstr) (s : Thread) (pc : ℕ)
    (z : Thread) (W : WriteSet) : Prop where
  code : (P.env t).code = C
  path : Lane P t blank M N s z W
  safe : z.fault = false
  line : z.pc = pc

namespace Run

theorem start (hc : (P.env t).code = C) (safe : s.fault = false) (line : s.pc = pc) :
    Run P t M N C s pc s blank := ⟨hc,Lane.nil _,safe,line⟩

theorem next {x : PInstr} (h : Run P t M N C s pc z W) (atPC : C[pc]? = some x) :
    (P.env t).code[z.pc]? = some x := by rw [h.code,h.line,atPC]

theorem move {pc' : ℕ} (h : Run P t M N C s pc z W) (e : pc = pc') :
    Run P t M N C s pc' z W := e ▸ h

theorem cast (h : Run P t M N C s pc z W) (e : ∀ l, W l ↔ U l) :
    Run P t M N C s pc z U := by
  have : W = U := funext fun l => propext (e l)
  exact this ▸ h

theorem alu (h : Run P t M N C s pc z W) {o : AluOp} {xs : List (Src Reg)}
    (atPC : C[pc]? = some (none,.alu o r xs)) (vs : List ℕ) (v : ℕ)
    (len : xs.length = o.arity) (read : xs.mapM (z.val (P.env t)) = some vs)
    (spec : o.unspec vs = none) (eq : o.apply vs = v) :
    Run P t M N C s (pc+1) (z.set r v).adv W := by
  have line := h.next atPC
  have step := ptx_step_alu h.safe line len read spec
  rw [eq] at step
  exact ⟨h.code,h.path.after (Lane.pure
    (fun sc => by cases sc <;> simp [reached,line]) step) (fun _ _ b => b),h.safe,
    congrArg (·+1) h.line⟩

theorem store (h : Run P t M N C s pc z W) {sp : Win} {w addr v : ℕ} {a b : Src Reg}
    (atPC : C[pc]? = some (none,.st .weak sp w a [b]))
    (ha : z.val (P.env t) a = some addr) (hb : z.val (P.env t) b = some v)
    (mem : Store (P.env t) N sp w addr v U) :
    Run P t M N C s (pc+1) z.adv (fun l => W l ∨ U l) :=
  ⟨h.code,h.path.append (Lane.store h.safe (h.next atPC) ha hb mem) (fun _ _ b => b),h.safe,
    congrArg (·+1) h.line⟩

end Run

/-! ## The descending loop -/

/-- The state before the update of word `j`. Words above `j` are shifted
and stored. The others still hold the input. -/
structure Inv (c : Site) (P : Machine T) (t : T) (M N : Mem) (C : List PInstr)
    (W : ℕ → WriteSet) (x l n : ℕ) (s : Thread) (j : ℕ) (z : Thread) : Prop where
  run : Run P t M N C s (c.pc+(1+4*(7-j))) z (fun a => ∃ i, j < i ∧ i < 8 ∧ W i a)
  low : ∀ i ≤ j, z.regs (c.word i) = some (Fixed.word x i)
  high : ∀ i, j < i → i < 8 → z.regs (c.word i) = some (Fixed.word (Fixed.shl 8 x) i)
  copy : z.regs c.copy = some n
  frame : ∀ r, c.Kept r → z.regs r = s.regs r

variable {W : ℕ → WriteSet} {x l n : ℕ}

theorem Inv.start (code : Code c C) (hc : (P.env t).code = C) (safe : s.fault = false)
    (line : s.pc = c.pc) (count : s.regs c.count = some n)
    (words : ∀ i < 8, s.regs (c.word i) = some (Fixed.word x i)) :
    ∃ z, Inv c P t M N C W x l n s 7 z := by
  have h := (Run.start (M := M) (N := N) hc safe line).alu
    ((code.get (m := 0) (by decide)).trans rfl) [n] n rfl (by simp [TState.val,count]) rfl rfl
  have hw : ∀ i < 8, c.word i ≠ c.copy := fun i hi => by
    have := word_range (c := c) hi
    unfold Site.count Site.copy at *
    omega
  refine ⟨_,(h.move rfl).cast fun a => ⟨False.elim,?_⟩,?_,?_,?_,?_⟩
  · rintro ⟨i,lo,hi,-⟩
    omega
  · intro i hi
    simp [TState.set,TState.adv,hw i (by omega),words i (by omega)]
  · intro i lo hi
    omega
  · simp [TState.set,TState.adv]
  · rintro r ⟨-,hr⟩
    have ne : r ≠ c.copy := by
      unfold Site.copy at *
      omega
    simp [TState.set,TState.adv,ne]

theorem Inv.step (code : Code c C) (ptr : s.regs c.ptr = some l) (room : l+32 ≤ 2^64)
    (stores : ∀ i < 8, Store (P.env t) N (.sp .local) 4 (l+4*i)
      (Fixed.word (Fixed.shl 8 x) i) (W i))
    (hj : j < 7) (h : Inv c P t M N C W x l n s (j+1) z) :
    ∃ y, Inv c P t M N C W x l n s j y := by
  have tr := temp_range (c := c) (k := j+1) (by omega)
  have a := h.low j (by omega)
  have b := h.low (j+1) le_rfl
  have hp : z.regs c.ptr = some l := (h.frame _ (Site.Kept.ptr c)).trans ptr
  have wt : ∀ i < 8, c.word i ≠ c.temp (j+1) ∧ c.word i ≠ c.temp (j+1)+1 := fun i hi => by
    have := word_range (c := c) hi
    unfold Site.count Site.copy at *
    omega
  have pt : c.ptr ≠ c.temp (j+1) ∧ c.ptr ≠ c.temp (j+1)+1 ∧ c.ptr ≠ c.word (j+1) := by
    have := word_range (c := c) (i := j+1) (by omega)
    unfold Site.copy at *
    omega
  have ct : c.copy ≠ c.temp (j+1) ∧ c.copy ≠ c.temp (j+1)+1 ∧ c.copy ≠ c.word (j+1) := by
    have := word_range (c := c) (i := j+1) (by omega)
    unfold Site.count Site.copy at *
    omega
  have r₀ := h.run.move (show c.pc+(1+4*(7-(j+1))) = c.pc+(1+4*(6-j)) by omega)
  have r₁ := r₀.alu ((code.round hj (m := 0) (by decide)).trans rfl) [Fixed.word x j,31] _ rfl
    (by simp [TState.val,a]) rfl rfl
  have r₂ := r₁.alu ((code.round hj (m := 1) (by decide)).trans rfl) [Fixed.word x (j+1),1] _ rfl
    (by simp [TState.val,TState.set,TState.adv,b,(wt (j+1) (by omega)).1]) rfl rfl
  have r₃ := r₂.alu ((code.round hj (m := 2) (by decide)).trans rfl) _ _ rfl
    (by simp [TState.val,TState.set,TState.adv]) rfl (join x hj)
  have r₄ := r₃.store ((code.round hj (m := 3) (by decide)).trans rfl)
    (addr := l+4*(j+1)) (v := Fixed.word (Fixed.shl 8 x) (j+1))
    (by
      change Option.map _ _ = _
      rw [show TState.regs _ c.ptr = some l by simp [TState.set,TState.adv,pt,hp]]
      exact congrArg some (address room (by omega)))
    (by simp [TState.val,TState.set,TState.adv])
    (stores (j+1) (by omega))
  refine ⟨_,(r₄.move (by omega)).cast fun a => ?_,?_,?_,?_,?_⟩
  · constructor
    · rintro (⟨i,lo,hi,hw⟩|hw)
      · exact ⟨i,by omega,hi,hw⟩
      · exact ⟨j+1,by omega,by omega,hw⟩
    · rintro ⟨i,lo,hi,hw⟩
      by_cases e : i = j+1
      · subst i
        exact .inr hw
      · exact .inl ⟨i,by omega,hi,hw⟩
  · intro i hi
    have := wt i (by omega)
    simp [TState.set,TState.adv,this,word_ne (c := c) (show i < 8 by omega)
      (show j+1 < 8 by omega) (by omega),h.low i (by omega)]
  · intro i lo hi
    have := wt i hi
    by_cases e : i = j+1
    · subst i
      simp [TState.set,TState.adv]
    · simp [TState.set,TState.adv,this,word_ne (c := c) hi (show j+1 < 8 by omega) e,
        h.high i (by omega) hi]
  · simp [TState.set,TState.adv,ct,h.copy]
  · intro r hr
    have ne : r ≠ c.temp (j+1) ∧ r ≠ c.temp (j+1)+1 := by
      rcases hr.2 with lt | gt <;> omega
    simp [TState.set,TState.adv,ne,hr.1 (j+1) (by omega),h.frame r hr]

theorem Inv.all (code : Code c C) (hc : (P.env t).code = C) (safe : s.fault = false)
    (line : s.pc = c.pc) (ptr : s.regs c.ptr = some l) (room : l+32 ≤ 2^64)
    (count : s.regs c.count = some n)
    (words : ∀ i < 8, s.regs (c.word i) = some (Fixed.word x i))
    (stores : ∀ i < 8, Store (P.env t) N (.sp .local) 4 (l+4*i)
      (Fixed.word (Fixed.shl 8 x) i) (W i)) :
    ∀ k ≤ 7, ∃ z, Inv c P t M N C W x l n s (7-k) z := by
  intro k
  induction k with
  | zero => exact fun _ => Inv.start code hc safe line count words
  | succ k ih =>
    intro hk
    obtain ⟨z,hz⟩ := ih (by omega)
    rw [show 7-k = 7-(k+1)+1 by omega] at hz
    exact Inv.step code ptr room stores (by omega) hz

/-- Functional correctness of one compiled copy. The block shifts the
register words, stores all eight and copies the loop counter. Every other
register keeps its value, including the address of the local array. -/
theorem run {R : Loc → Prop} (code : Code c C) (hc : (P.env t).code = C)
    (safe : s.fault = false) (line : s.pc = c.pc)
    (ptr : s.regs c.ptr = some l) (room : l+32 ≤ 2^64)
    (count : s.regs c.count = some n)
    (words : ∀ i < 8, s.regs (c.word i) = some (Fixed.word x i))
    (stores : ∀ i < 8, Store (P.env t) N (.sp .local) 4 (l+4*i)
      (Fixed.word (Fixed.shl 8 x) i) (W i)) :
    ∃ z, Lane P t R M N s z (fun a => ∃ i < 8, W i a) ∧ z.fault = false ∧ z.pc = c.stop ∧
      (∀ i < 8, z.regs (c.word i) = some (Fixed.word (Fixed.shl 8 x) i)) ∧
      z.regs c.copy = some n ∧ ∀ r, c.Kept r → z.regs r = s.regs r := by
  obtain ⟨y,h⟩ := Inv.all (M := M) code hc safe line ptr room count words stores 7 le_rfl
  have hp : y.regs c.ptr = some l := (h.frame _ (Site.Kept.ptr c)).trans ptr
  have w₀ := word_range (c := c) (i := 0) (by decide)
  have r₁ := h.run.alu ((code.get (m := 29) (by decide)).trans rfl) [Fixed.word x 0,1] _ rfl
    (by simp [TState.val,h.low 0 le_rfl]) rfl (bottom x)
  have r₂ := r₁.store ((code.get (m := 30) (by decide)).trans rfl)
    (addr := l+4*0) (v := Fixed.word (Fixed.shl 8 x) 0)
    (by
      change Option.map _ _ = _
      rw [show TState.regs _ c.ptr = some l by simp [TState.set,TState.adv,w₀.1.ne,hp]]
      exact congrArg some (address room (by decide)))
    (by simp [TState.val,TState.set,TState.adv])
    (stores 0 (by decide))
  have r₃ := r₂.cast (U := fun a => ∃ i < 8, W i a) fun a => by
    constructor
    · rintro (⟨i,-,hi,hw⟩|hw)
      · exact ⟨i,hi,hw⟩
      · exact ⟨0,by decide,hw⟩
    · rintro ⟨i,hi,hw⟩
      by_cases e : i = 0
      · subst i
        exact .inr hw
      · exact .inl ⟨i,by omega,hi,hw⟩
  refine ⟨_,Spec.inputs r₃.path fun _ b => b.elim,r₃.safe,r₃.line,?_,?_,?_⟩
  · intro i hi
    by_cases e : i = 0
    · subst i
      simp [TState.set,TState.adv]
    · simp [TState.set,TState.adv,word_ne (c := c) hi (show 0 < 8 by decide) e,
        h.high i (by omega) hi]
  · have ne : c.copy ≠ c.word 0 := by
      unfold Site.count Site.copy at *
      omega
    simp [TState.set,TState.adv,ne,h.copy]
  · intro r hr
    simp [TState.set,TState.adv,hr.1 0 (by decide),h.frame r hr]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Shift

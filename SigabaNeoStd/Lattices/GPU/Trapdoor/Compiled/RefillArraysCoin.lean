import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillArraysStore

/-!
# Instructions 999 to 1013 of decision_refill_kernel

Both branches of the lower endpoint meet at instruction 999 with word 7 of that endpoint
in register 795. The leader loads the address of the comparison coin from the fourth
parameter, stores register 795 in word 7 of its local frame, loads the three 64-bit
words of the coin and stores their six halves in words 16 to 21 of the frame, least
significant first. Registers 826, 828 and 830 keep coin words 2, 1 and 0, and no register
outside 824 to 831 changes.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill.Arrays
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Bounds (Stack.name Stack.byte Stack.field Stack.elems Stack.image Stack.both
  Stack.outside Stack.apart Stack.atByte)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 512

variable {σ : Shape} {radix width : ℕ} {key draw work : Buffer} {k : ℕ} {heap : List Alloc}
variable {p w x y L : ℕ} {c : ℕ → ℕ} {m M N : Mem} {R : WriteSet} {s : Thread} {ρ : SymRegs}

/-- The 192-bit coin of three 64-bit words in transmission order. -/
def join (c : ℕ → ℕ) : ℕ := c 0 * 2^128 + c 1 * 2^64 + c 2

/-- The six words of the coin are the halves of its three 64-bit words. -/
def half (c : ℕ → ℕ) (i : ℕ) : ℕ := c (2-i/2) / 2^(32*(i%2))

theorem join_lt (hc : ∀ i < 3, c i < 2^64) : join c < 2^192 := by
  have h₀ := hc 0 (by decide)
  have h₁ := hc 1 (by decide)
  have h₂ := hc 2 (by decide)
  unfold join
  omega

theorem join_word (hc : ∀ i < 3, c i < 2^64) {i : ℕ} (hi : i < 6) :
    half c i % 2^32 = Fixed.word (join c) i := by
  have h₀ := hc 0 (by decide)
  have h₁ := hc 1 (by decide)
  have h₂ := hc 2 (by decide)
  unfold half Fixed.word join
  interval_cases i <;> norm_num <;> omega

/-- The registers that instructions 999 to 1013 leave. -/
structure Loaded (σ : Shape) (p : ℕ) (c : ℕ → ℕ) (s z : Thread) : Prop where
  safe : z.fault = false
  line : z.pc = σ.pc 1014
  pointer : z.regs (σ.reg 824) = some (u p).toNat
  copy : z.regs (σ.reg 825) = some (u p).toNat
  words : ∀ i < 6, z.regs (σ.reg 826+i) = some (half c i)
  frame : ∀ r : ℕ, r < σ.reg 824 ∨ σ.reg 831 < r → z.regs r = s.regs r

/-- The registers of `Loaded` in the order of their definitions. -/
def loaded (σ : Shape) (p : ℕ) (c : ℕ → ℕ) (ρ : SymRegs) : SymRegs :=
  (σ.reg 831,u (c 0 / 2^32))::(σ.reg 830,u (c 0))::(σ.reg 829,u (c 1 / 2^32))::
    (σ.reg 828,u (c 1))::(σ.reg 827,u (c 2 / 2^32))::(σ.reg 826,u (c 2))::
    (σ.reg 825,u p)::(σ.reg 824,u p)::ρ

theorem address (p n : ℕ) (hn : n < 2^64) :
    Lachesis.ofInt 64 (((u p).toNat : ℤ) + Int.ofNat n) = (addPtr p n).toNat := by
  have h := (u p).toNat_lt
  rw [addPtr,UInt64.toNat_add,toNat_ofNat_lt hn]
  unfold Lachesis.ofInt
  simp only [Int.ofNat_eq_natCast]
  omega

theorem shift {a : ℕ} (ha : a < 2^64) : (AluOp.shr 64 false).apply [a,32] = a / 2^32 := by
  change (if false = true then _ else (a % 2^64) >>> _) = _
  rw [ite_eq_right (by decide),Nat.mod_eq_of_lt ha,Nat.shiftRight_eq_div_pow]
  rfl

/-- Instructions 999 to 1013. The coin is read through the pointer `p` of the fourth
parameter, and the final memory holds word 7 of the lower endpoint and the coin in the
local frame. Every other byte of the final memory is arbitrary. -/
private theorem coinRunBinary (hR : ∀ l, Stack.field 7 l ∨ region coinWord l → ¬R l)
    (safe : s.fault = false) (line : s.pc = 999)
    (frame : s.regs 4 = some base) (array : s.regs 6 = some coinAddr)
    (top : s.regs (795) = some w)
    (ptr : Load ((Shape.binary.machine radix width key draw work k heap).env headLane) R M
        (.sp .param) 8 1048576
      (u p).toNat)
    (tape : ∀ i < 3, Load ((Shape.binary.machine radix width key draw work k heap).env headLane) R M
        (.sp .global) 8
      (addPtr p (8*i)).toNat (c i))
    (last : Word 7 (w % 2^32) N) (coin : Holds coinWord (join c) N) :
    ∃ z, Lane (Shape.binary.machine radix width key draw work k heap) headLane R M N s z
        (fun l => Stack.field 7 l ∨ region coinWord l) ∧ Loaded Shape.binary p c s z := by
  let P := Shape.binary.machine radix width key draw work k heap
  have hc : (P.env headLane).code = (Shape.binary.kernel radix width).body := rfl
  have small : ∀ i < 3, c i < 2^64 := fun i hi => by
    obtain ⟨_,_,_,_,h,_⟩ := tape i hi
    exact h
  have cell (i : ℕ) (hi : i < 6) : Word (coinWord+i) (half c i % 2^32) N := by
    rw [join_word small hi]
    exact coin i hi
  have put (a v : ℕ) (ha : a < 34) (h : Word a (v % 2^32) N) :=
    Arrays.put (w := v) Shape.binary radix width key draw work k heap ha h
  -- The pointer and its copy.
  have h := Prefix.start (P := P) (t := headLane) (R := R) (M := M) (N := N) hc safe line
  replace h := h.load (r := 824) rfl ptr rfl
  replace h := h.mov (r := 825) rfl (u p).toNat (by simp [TState.val,TState.set,TState.adv])
  -- Word 7 of the lower endpoint.
  have st := Lane.store (R := R) (M := M) (N := N) (addr := base+4*7) (v := w) h.safe
    (h.next rfl)
    (by
      simp only [TState.val,TState.set,TState.adv,ite_eq_right (show ¬(4:ℕ) = 825 by decide),
        ite_eq_right (show ¬(4:ℕ) = 824 by decide),frame]
      exact congrArg some (offset (x := base) (n := 28) (by decide)))
    (by simp [TState.val,TState.set,TState.adv,top]) (put 7 w (by decide) last)
  have l₁ := h.path.before st
  -- The three words of the coin.
  have g := Prefix.start (P := P) (t := headLane) (R := R) (M := M) (N := N) hc
    (s := ((s.set 824 (u p).toNat).adv.set 825 (u p).toNat).adv.adv) h.safe
    (congrArg (·+1) h.line)
  replace g := g.load (r := 826) rfl (tape 2 (by decide))
    (by simp only [TState.val,TState.set,TState.adv,ite_eq_left];
        exact congrArg some (address p 16 (by decide)))
  replace g := g.alu (r := 827) rfl [c 2,32] (c 2 / 2^32) rfl
    (by simp [TState.val,TState.set,TState.adv]) rfl (shift (small 2 (by decide)))
  replace g := g.load (r := 828) rfl (tape 1 (by decide))
    (by simp only [TState.val,TState.set,TState.adv,ite_eq_left,
          ite_eq_right (show ¬(825:ℕ) = 827 by decide),
          ite_eq_right (show ¬(825:ℕ) = 826 by decide)];
        exact congrArg some (address p 8 (by decide)))
  replace g := g.alu (r := 829) rfl [c 1,32] (c 1 / 2^32) rfl
    (by simp [TState.val,TState.set,TState.adv]) rfl (shift (small 1 (by decide)))
  replace g := g.load (r := 830) rfl (tape 0 (by decide))
    (by simp only [TState.val,TState.set,TState.adv,ite_eq_left,
          ite_eq_right (show ¬(825:ℕ) = 827 by decide),
          ite_eq_right (show ¬(825:ℕ) = 826 by decide),
          ite_eq_right (show ¬(825:ℕ) = 828 by decide),
          ite_eq_right (show ¬(825:ℕ) = 829 by decide)];
        exact congrArg some (address p 0 (by decide)))
  replace g := g.alu (r := 831) rfl [c 0,32] (c 0 / 2^32) rfl
    (by simp [TState.val,TState.set,TState.adv]) rfl (shift (small 0 (by decide)))
  have l₂ := l₁.after g.path fun l e => hR l (.inl e)
  -- The six halves.
  obtain ⟨z,l₃,sz,pz,rz⟩ := stores (M := M) (N := N) (v := half c) Shape.binary radix width key draw
      work k heap
    (pc := 1008) (ptr := 6) (reg := 826) (a := coinWord)
    (fun i hi => by interval_cases i <;> rfl) (by decide) (fun l e => hR l (.inr e))
    g.safe g.line (by simp [TState.set,TState.adv,array];rfl)
    (fun i hi => by interval_cases i <;> simp [TState.set,TState.adv,half]) cell
  refine ⟨z,l₂.append l₃ (fun l e => hR l (.inl e)),sz,pz,?_,?_,?_,?_⟩
  · rw [rz];simp [TState.set,TState.adv]
  · rw [rz];simp [TState.set,TState.adv]
  · intro i hi
    rw [rz]
    interval_cases i <;> simp [TState.set,TState.adv,half]
  · intro r hr
    simp [Shape.reg] at hr
    rw [rz]
    simp [TState.set,TState.adv,show r ≠ 824 by omega,show r ≠ 825 by omega,
      show r ≠ 826 by omega,show r ≠ 827 by omega,show r ≠ 828 by omega,
      show r ≠ 829 by omega,show r ≠ 830 by omega,show r ≠ 831 by omega]

private theorem coinRunSplit (hR : ∀ l, Stack.field 7 l ∨ region coinWord l → ¬R l)
    (safe : s.fault = false) (line : s.pc = 1070)
    (frame : s.regs 4 = some base) (array : s.regs 6 = some coinAddr)
    (top : s.regs (869) = some w)
    (ptr : Load ((Shape.split.machine radix width key draw work k heap).env headLane) R M
        (.sp .param) 8 1048576
      (u p).toNat)
    (tape : ∀ i < 3, Load ((Shape.split.machine radix width key draw work k heap).env headLane) R M
        (.sp .global) 8
      (addPtr p (8*i)).toNat (c i))
    (last : Word 7 (w % 2^32) N) (coin : Holds coinWord (join c) N) :
    ∃ z, Lane (Shape.split.machine radix width key draw work k heap) headLane R M N s z
        (fun l => Stack.field 7 l ∨ region coinWord l) ∧ Loaded Shape.split p c s z := by
  let P := Shape.split.machine radix width key draw work k heap
  have hc : (P.env headLane).code = (Shape.split.kernel radix width).body := rfl
  have small : ∀ i < 3, c i < 2^64 := fun i hi => by
    obtain ⟨_,_,_,_,h,_⟩ := tape i hi
    exact h
  have cell (i : ℕ) (hi : i < 6) : Word (coinWord+i) (half c i % 2^32) N := by
    rw [join_word small hi]
    exact coin i hi
  have put (a v : ℕ) (ha : a < 34) (h : Word a (v % 2^32) N) :=
    Arrays.put (w := v) Shape.split radix width key draw work k heap ha h
  -- The pointer and its copy.
  have h := Prefix.start (P := P) (t := headLane) (R := R) (M := M) (N := N) hc safe line
  replace h := h.load (r := 895) rfl ptr rfl
  replace h := h.mov (r := 896) rfl (u p).toNat (by simp [TState.val,TState.set,TState.adv])
  -- Word 7 of the lower endpoint.
  have st := Lane.store (R := R) (M := M) (N := N) (addr := base+4*7) (v := w) h.safe
    (h.next rfl)
    (by
      simp only [TState.val,TState.set,TState.adv,ite_eq_right (show ¬(4:ℕ) = 896 by decide),
        ite_eq_right (show ¬(4:ℕ) = 895 by decide),frame]
      exact congrArg some (offset (x := base) (n := 28) (by decide)))
    (by simp [TState.val,TState.set,TState.adv,top]) (put 7 w (by decide) last)
  have l₁ := h.path.before st
  -- The three words of the coin.
  have g := Prefix.start (P := P) (t := headLane) (R := R) (M := M) (N := N) hc
    (s := ((s.set 895 (u p).toNat).adv.set 896 (u p).toNat).adv.adv) h.safe
    (congrArg (·+1) h.line)
  replace g := g.load (r := 897) rfl (tape 2 (by decide))
    (by simp only [TState.val,TState.set,TState.adv,ite_eq_left];
        exact congrArg some (address p 16 (by decide)))
  replace g := g.alu (r := 898) rfl [c 2,32] (c 2 / 2^32) rfl
    (by simp [TState.val,TState.set,TState.adv]) rfl (shift (small 2 (by decide)))
  replace g := g.load (r := 899) rfl (tape 1 (by decide))
    (by simp only [TState.val,TState.set,TState.adv,ite_eq_left,
          ite_eq_right (show ¬(896:ℕ) = 898 by decide),
          ite_eq_right (show ¬(896:ℕ) = 897 by decide)];
        exact congrArg some (address p 8 (by decide)))
  replace g := g.alu (r := 900) rfl [c 1,32] (c 1 / 2^32) rfl
    (by simp [TState.val,TState.set,TState.adv]) rfl (shift (small 1 (by decide)))
  replace g := g.load (r := 901) rfl (tape 0 (by decide))
    (by simp only [TState.val,TState.set,TState.adv,ite_eq_left,
          ite_eq_right (show ¬(896:ℕ) = 898 by decide),
          ite_eq_right (show ¬(896:ℕ) = 897 by decide),
          ite_eq_right (show ¬(896:ℕ) = 899 by decide),
          ite_eq_right (show ¬(896:ℕ) = 900 by decide)];
        exact congrArg some (address p 0 (by decide)))
  replace g := g.alu (r := 902) rfl [c 0,32] (c 0 / 2^32) rfl
    (by simp [TState.val,TState.set,TState.adv]) rfl (shift (small 0 (by decide)))
  have l₂ := l₁.after g.path fun l e => hR l (.inl e)
  -- The six halves.
  obtain ⟨z,l₃,sz,pz,rz⟩ := stores (M := M) (N := N) (v := half c) Shape.split radix width key draw
      work k heap
    (pc := 1079) (ptr := 6) (reg := 897) (a := coinWord)
    (fun i hi => by interval_cases i <;> rfl) (by decide) (fun l e => hR l (.inr e))
    g.safe g.line (by simp [TState.set,TState.adv,array];rfl)
    (fun i hi => by interval_cases i <;> simp [TState.set,TState.adv,half]) cell
  refine ⟨z,l₂.append l₃ (fun l e => hR l (.inl e)),sz,pz,?_,?_,?_,?_⟩
  · rw [rz];simp [TState.set,TState.adv]
  · rw [rz];simp [TState.set,TState.adv]
  · intro i hi
    rw [rz]
    interval_cases i <;> simp [TState.set,TState.adv,half]
  · intro r hr
    simp [Shape.reg] at hr
    rw [rz]
    simp [TState.set,TState.adv,show r ≠ 895 by omega,show r ≠ 896 by omega,
      show r ≠ 897 by omega,show r ≠ 898 by omega,show r ≠ 899 by omega,
      show r ≠ 900 by omega,show r ≠ 901 by omega,show r ≠ 902 by omega]

theorem coinRun (hR : ∀ l, Stack.field 7 l ∨ region coinWord l → ¬R l)
    (safe : s.fault = false) (line : s.pc = σ.pc 999)
    (frame : s.regs 4 = some base) (array : s.regs 6 = some coinAddr)
    (top : s.regs (σ.reg 795) = some w)
    (ptr : Load ((σ.machine radix width key draw work k heap).env headLane) R M (.sp .param) 8
        1048576
      (u p).toNat)
    (tape : ∀ i < 3, Load ((σ.machine radix width key draw work k heap).env headLane) R M
        (.sp .global) 8
      (addPtr p (8*i)).toNat (c i))
    (last : Word 7 (w % 2^32) N) (coin : Holds coinWord (join c) N) :
    ∃ z, Lane (σ.machine radix width key draw work k heap) headLane R M N s z
        (fun l => Stack.field 7 l ∨ region coinWord l) ∧ Loaded σ p c s z := by
  cases σ
  · apply coinRunBinary <;> assumption
  · apply coinRunSplit <;> assumption

/-- The first array of the two endpoint arrays holds word 7 of its value. -/
theorem last_image (L y : ℕ) (m : Mem) : Word 7 (Fixed.word L 7) (Stack.image L y m) := by
  intro j hj
  exact Stack.atByte (i := 7) (by decide) hj

/-- A register that a list names is the first component of one of its pairs. -/
theorem named {r : ℕ} {v : UInt64} : ∀ {ρ : SymRegs}, look ρ r = some v → ∃ b ∈ ρ, b.1 = r
  | [], h => by cases h
  | (d,x)::ρ, h => by
    unfold look at h
    cases e : Nat.beq d r <;> rw [e] at h
    · obtain ⟨b,hb,rfl⟩ := named (ρ := ρ) h
      exact ⟨b,List.mem_cons_of_mem _ hb,rfl⟩
    · exact ⟨(d,x),List.mem_cons_self,Nat.eq_of_beq_eq_true e⟩

/-- One more register above the registers a thread already holds. -/
theorem held {z : Thread} {d : ℕ} {x : UInt64}
    (h : ∀ r v, look ρ r = some v → z.regs r = some v.toNat) (hd : z.regs d = some x.toNat) :
    ∀ r v, look ((d,x)::ρ) r = some v → z.regs r = some v.toNat := by
  intro r v hv
  unfold look at hv
  cases e : Nat.beq d r <;> rw [e] at hv
  · exact h r v hv
  · obtain rfl := Nat.eq_of_beq_eq_true e
    cases hv
    exact hd

/-- `Loaded` over registers below 824, as a register list. -/
private theorem Loaded_absBinary {z : Thread} (h : Loaded Shape.binary p c s z)
    (small : ∀ i < 3, c i < 2^64)
    (hρ : ∀ b ∈ ρ, b.1 < 824) (hs : Abs s (999) ρ) :
    Abs z (1014) (loaded Shape.binary p c ρ) := by
  have fit (i : ℕ) (hi : i < 3) (n : ℕ) : (u (c i / 2^n)).toNat = c i / 2^n :=
    toNat_ofNat_lt ((Nat.div_le_self _ _).trans_lt (small i hi))
  have word (i j n : ℕ) (hi : i < 6) (hj : j < 3) (e : half c i = c j / 2^n) :
      z.regs (826+i) = some (u (c j / 2^n)).toNat := by
    rw [fit j hj,← e]
    exact h.words i hi
  have whole (i : ℕ) (hi : i < 3) : c i / 2^0 = c i := Nat.div_one _
  refine ⟨h.safe,h.line,?_⟩
  have h₀ : ∀ r v, look ρ r = some v → z.regs r = some v.toNat := by
    intro r v hv
    obtain ⟨b,hb,rfl⟩ := named hv
    rw [h.frame _ (.inl (hρ b hb))]
    exact hs.2.2 _ v hv
  have h₅ := word 5 0 32 (by decide) (by decide) rfl
  have h₄ := word 4 0 0 (by decide) (by decide) rfl
  have h₃ := word 3 1 32 (by decide) (by decide) rfl
  have h₂ := word 2 1 0 (by decide) (by decide) rfl
  have h₁ := word 1 2 32 (by decide) (by decide) rfl
  have h₆ := word 0 2 0 (by decide) (by decide) rfl
  rw [whole 0 (by decide)] at h₄
  rw [whole 1 (by decide)] at h₂
  rw [whole 2 (by decide)] at h₆
  exact held (held (held (held (held (held (held (held h₀ h.pointer) h.copy) h₆) h₁) h₂) h₃)
    h₄) h₅

private theorem Loaded_absSplit {z : Thread} (h : Loaded Shape.split p c s z)
    (small : ∀ i < 3, c i < 2^64)
    (hρ : ∀ b ∈ ρ, b.1 < 895) (hs : Abs s (1070) ρ) :
    Abs z (1085) (loaded Shape.split p c ρ) := by
  have fit (i : ℕ) (hi : i < 3) (n : ℕ) : (u (c i / 2^n)).toNat = c i / 2^n :=
    toNat_ofNat_lt ((Nat.div_le_self _ _).trans_lt (small i hi))
  have word (i j n : ℕ) (hi : i < 6) (hj : j < 3) (e : half c i = c j / 2^n) :
      z.regs (897+i) = some (u (c j / 2^n)).toNat := by
    rw [fit j hj,← e]
    exact h.words i hi
  have whole (i : ℕ) (hi : i < 3) : c i / 2^0 = c i := Nat.div_one _
  refine ⟨h.safe,h.line,?_⟩
  have h₀ : ∀ r v, look ρ r = some v → z.regs r = some v.toNat := by
    intro r v hv
    obtain ⟨b,hb,rfl⟩ := named hv
    rw [h.frame _ (.inl (hρ b hb))]
    exact hs.2.2 _ v hv
  have h₅ := word 5 0 32 (by decide) (by decide) rfl
  have h₄ := word 4 0 0 (by decide) (by decide) rfl
  have h₃ := word 3 1 32 (by decide) (by decide) rfl
  have h₂ := word 2 1 0 (by decide) (by decide) rfl
  have h₁ := word 1 2 32 (by decide) (by decide) rfl
  have h₆ := word 0 2 0 (by decide) (by decide) rfl
  rw [whole 0 (by decide)] at h₄
  rw [whole 1 (by decide)] at h₂
  rw [whole 2 (by decide)] at h₆
  exact held (held (held (held (held (held (held (held h₀ h.pointer) h.copy) h₆) h₁) h₂) h₃)
    h₄) h₅

theorem Loaded.abs {z : Thread} (h : Loaded σ p c s z) (small : ∀ i < 3, c i < 2^64)
    (hρ : ∀ b ∈ ρ, b.1 < σ.reg 824) (hs : Abs s (σ.pc 999) ρ) :
    Abs z (σ.pc 1014) (loaded σ p c ρ) := by
  cases σ
  · apply Loaded_absBinary <;> assumption
  · apply Loaded_absSplit <;> assumption

/-- Instructions 999 to 1013 over a register list. The registers of the list lie below
824 and hold the frame address, the address of the coin array and word 7 of the lower
endpoint `L`. The lane reaches 1014 with the coin words above the list, where
`Quick.words` finds registers 795, 802, 782, 778 and 830. -/
theorem coinStep (hR : ∀ l, Stack.field 7 l ∨ region coinWord l → ¬R l)
    (hρ : ∀ b ∈ ρ, b.1 < σ.reg 824) (hs : Abs s (σ.pc 999) ρ)
    (frame : look ρ 4 = some (u base)) (array : look ρ 6 = some (u coinAddr))
    (top : look ρ (σ.reg 795) = some (u (Fixed.word L 7)))
    (ptr : Load ((σ.machine radix width key draw work k heap).env headLane) R M (.sp .param) 8
        1048576
      (u p).toNat)
    (tape : ∀ i < 3, Load ((σ.machine radix width key draw work k heap).env headLane) R M
        (.sp .global) 8
      (addPtr p (8*i)).toNat (c i))
    (last : Word 7 (Fixed.word L 7) N) (coin : Holds coinWord (join c) N) :
    ∃ z, Lane (σ.machine radix width key draw work k heap) headLane R M N s z
        (fun l => Stack.field 7 l ∨ region coinWord l) ∧ Abs z (σ.pc 1014) (loaded σ p c ρ) := by
  have small : ∀ i < 3, c i < 2^64 := fun i hi => by
    obtain ⟨_,_,_,_,h,_⟩ := tape i hi
    exact h
  have value : (u (Fixed.word L 7)).toNat = Fixed.word L 7 :=
    toNat_ofNat_lt ((Nat.mod_lt _ (by decide)).trans (by decide))
  obtain ⟨z,path,hz⟩ := coinRun (w := Fixed.word L 7) hR hs.1 hs.2.1 (hs.2.2 4 _ frame)
    (hs.2.2 6 _ array) ((hs.2.2 (σ.reg 795) _ top).trans (congrArg some value)) ptr tape
    (by rw [Nat.mod_eq_of_lt (show Fixed.word L 7 < 2^32 from Nat.mod_lt _ (by decide))]
        exact last) coin
  exact ⟨z,path,hz.abs small hρ hs⟩

/-- The memory `m` with the lower endpoint `L`, a second endpoint `y` and the coin in the
local frame satisfies both memory premises of `coinStep`. -/
theorem coin_image (L y : ℕ) (c : ℕ → ℕ) (m : Mem) :
    Word 7 (Fixed.word L 7) (Stack.image L y (six coinWord (join c) m)) ∧
      Holds coinWord (join c) (Stack.image L y (six coinWord (join c) m)) :=
  ⟨last_image L y _,(holds coinWord (join c) m).image (by decide) L y⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill.Arrays

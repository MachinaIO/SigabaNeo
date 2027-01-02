import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WordScan

/-!
# The read pair and loop-back branch of the local word comparison
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Lex
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 2250000

variable {T : Type} {P : Machine T} {t : T} {R : Loc → Prop} {M N : Mem}
  {s : Thread} {c : Site} {C : List PInstr} {x y l r i : ℕ}

theorem readPair (code : Code c C) (hc : (P.env t).code = C)
    (arrays : Arrays c (P.env t) R M x y l r)
    (hi : i+1 ≤ c.size) (h : Start c s (i+1) l r) :
    ∃ z, Prefix P t R M N C s (c.stop+8) z ∧ Outside c s z ∧
      z.regs c.base = some i ∧ z.regs (c.temp+4) = some (Fixed.word x i) ∧
      z.regs (c.temp+3) = some (Fixed.word y i) ∧
      z.regs (c.temp+5) = some (if Fixed.word x i = Fixed.word y i then 1 else 0) := by
  obtain ⟨a,h₀,frame,hdec,flag,_⟩ :=
    countdown (R := R) (M := M) (N := N) code hc hi h
  have size := code.small
  have hl := (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (show i ≤ c.size by omega)) l).trans_lt
    arrays.lo
  have hr := (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (show i ≤ c.size by omega)) r).trans_lt
    arrays.hi
  have hleft := (frame _ (.inl code.left)).trans h.2.2.2.1
  have hright := (frame _ (.inl code.right)).trans h.2.2.2.2
  have sb : c.base+1 < c.temp := by unfold Site.temp;omega
  have sl : c.left < c.temp := by have := code.left;omega
  have sr : c.right < c.temp := by have := code.right;omega
  rw [show (i+1+4294967295)%2^32 = i by omega] at hdec
  have h₁ := h₀.skip code.done (by simp [Guard.eval,TState.val,flag])
  have h₂ := h₁.alu code.mul [i,4] (4*i) rfl
    (by simp [TState.val,TState.adv,hdec]) rfl (times4 (by omega))
  have h₃ := h₂.alu code.addrL [l,4*i] (l+4*i) rfl
    (by simp [TState.val,TState.adv,TState.set,sl.ne,hleft]) rfl (Nat.mod_eq_of_lt hl)
  have h₄ := h₃.alu code.addrR [r,4*i] (r+4*i) rfl
    (by simp [TState.val,TState.adv,TState.set,sr.ne,show c.right ≠ c.temp+1 by omega,hright])
    rfl (Nat.mod_eq_of_lt hr)
  have h₅ := h₄.load code.loadR (arrays.right i hi)
    (by simp only [TState.val,TState.set,TState.adv,ite_true]
        exact congrArg some (displacement hr))
  have h₆ := h₅.load code.loadL (arrays.left i hi)
    (by simp [TState.val,TState.set,TState.adv];unfold Lachesis.ofInt;omega)
  have h₇ := h₆.alu code.cmp [Fixed.word x i,Fixed.word y i]
    (if Fixed.word x i = Fixed.word y i then 1 else 0)
    rfl (by simp [TState.val,TState.set,TState.adv]) rfl
    (equal32 (Fixed.word_lt _ _) (Fixed.word_lt _ _))
  have h₈ := h₇.mov code.update i (by
    simp [TState.val,TState.adv,TState.set,hdec,sb.ne,show c.base ≠ c.temp by omega,
      show c.base ≠ c.temp+1 by omega,show c.base ≠ c.temp+2 by omega,
      show c.base ≠ c.temp+3 by omega,show c.base ≠ c.temp+4 by omega])
  refine ⟨_,h₈,?_,?_,?_,?_,?_⟩
  · intro d hd
    simp [TState.adv,TState.set,hd.counter,hd.first,hd.temp (k := 1) (by decide),
      hd.temp (k := 2) (by decide),hd.temp (k := 3) (by decide),hd.temp (k := 4) (by decide),
      hd.temp (k := 5) (by decide),frame d hd]
  · simp [TState.adv,TState.set]
  · simp [TState.adv,TState.set,show c.temp+4 ≠ c.base by omega]
  · simp [TState.adv,TState.set,show c.temp+3 ≠ c.base by omega]
  · simp [TState.adv,TState.set,show c.temp+5 ≠ c.base by omega]

theorem loop (code : Code c C) (hc : (P.env t).code = C)
    (arrays : Arrays c (P.env t) R M x y l r)
    (hi : i ≤ c.size) (h : Start c s i l r) :
    ∃ z, Lane P t R M N s z blank ∧ z.fault = false ∧ Outside c s z ∧
      Result c z (Fixed.Wide.ge i x y) (Fixed.Wide.ge i y x) := by
  induction i generalizing s with
  | zero =>
    obtain ⟨a,pread,frame,_,flag,cleared⟩ :=
      countdown (R := R) (M := M) (N := N) code hc hi h
    have j := pread.jump code.done (by simp [Guard.eval,TState.val,flag])
    rw [Fixed.Wide.ge,Fixed.Wide.ge]
    exact ⟨_,j.path,j.safe,frame,.same j.line cleared⟩
  | succ i ih =>
    obtain ⟨a,pread,frame,cnt,left,right,flag⟩ :=
      readPair (N := N) code hc arrays hi h
    rw [Fixed.Wide.ge,Fixed.Wide.ge]
    by_cases he : Fixed.word x i = Fixed.word y i
    · rw [ite_eq_left he,ite_eq_left he.symm]
      have j := pread.jump code.back (by simp [Guard.eval,TState.val,flag,he])
      obtain ⟨z,path,hz,keep,out⟩ := ih (by omega)
        ⟨j.safe,j.line,cnt,(frame _ (.inl code.left)).trans h.2.2.2.1,
          (frame _ (.inl code.right)).trans h.2.2.2.2⟩
      exact ⟨z,j.path.before path,hz,frame.trans keep,out⟩
    · rw [ite_eq_right he,ite_eq_right (Ne.symm he)]
      have j := pread.skip code.back (by simp [Guard.eval,TState.val,flag,he])
      exact ⟨_,j.path,j.safe,frame,
        .diff j.line (Fixed.word_lt _ _) (Fixed.word_lt _ _) left right he⟩

theorem run (code : Code c C) (hc : (P.env t).code = C)
    (arrays : Arrays c (P.env t) R M x y l r) (safe : s.fault = false) (line : s.pc = c.pc)
    (left : s.regs c.left = some l) (right : s.regs c.right = some r) :
    ∃ z, Lane P t R M N s z blank ∧ z.fault = false ∧ Outside c s z ∧
      Result c z (Fixed.Wide.ge c.size x y) (Fixed.Wide.ge c.size y x) := by
  have h := (Prefix.start (R := R) (M := M) (N := N) hc safe line).mov code.start c.size rfl
  have hold : Outside c s (s.set c.base c.size).adv := by
    intro a ha
    simp [TState.adv,TState.set,ha.counter]
  obtain ⟨u,path,ok,frame,out⟩ := loop (N := N) code hc arrays le_rfl
    (s := (s.set c.base c.size).adv)
    ⟨h.safe,h.line,by simp [TState.adv,TState.set],(hold _ (.inl code.left)).trans left,
      (hold _ (.inl code.right)).trans right⟩
  exact ⟨u,h.path.before path,ok,hold.trans frame,out⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Lex

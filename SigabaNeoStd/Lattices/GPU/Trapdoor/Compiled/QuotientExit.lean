import SigabaNeoStd.GPU.PTX.Block.Prefix
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientShift

/-!
# The exits of the quotient loop

The division loop of the quotient leaves its result in the eight words of a local array.
Two paths lead from there to the call of the cutoff. The normal path loads the eight words
into registers. The saturated path stores 64 to local word 7 and sets the registers to the
words of `2^230`. Both paths then join the three 64-bit tie coins from their bytes.

The three compiled copies differ only by the offsets of `Shift.Site`, so one proof covers
every site that carries a code certificate.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Exit
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Shift (Site)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-! ## Registers and positions -/

/-- The register that addresses the local quotient array. -/
def ptr (c : Site) : ℕ := c.ptr+2

/-- The register that receives quotient word `i`. -/
def word (c : Site) (i : ℕ) : ℕ := c.ptr+293+(7-i)

/-- The register that receives tie coin `k`. -/
def coin (c : Site) (k : ℕ) : ℕ := c.ptr+301+k

/-- The register that holds byte `j` of the twenty-four coin bytes. -/
def byte (c : Site) (j : ℕ) : ℕ := c.ptr-125+j

/-- The first load of the normal path. -/
def normal (c : Site) : ℕ := c.pc+109

/-- The first instruction of the saturated path. -/
def saturated (c : Site) : ℕ := c.pc+118

/-- The first instruction of the coin packing, where both paths meet. -/
def join (c : Site) : ℕ := c.pc+127

/-- The first instruction after the block, which starts the call of the cutoff. -/
def stop (c : Site) : ℕ := c.pc+151

/-- The registers that both paths leave unchanged. The block writes exactly the eight word
registers and the three coin registers. -/
def Kept (c : Site) (r : ℕ) : Prop := r < c.ptr+293 ∨ c.ptr+303 < r

/-! ## The program -/

def load (c : Site) (m : ℕ) : PInstr :=
  (none,.ld .weak (.sp .local) 4 [c.ptr+293+m] (.disp (ptr c) 64 ((4*(7-m) : ℕ) : ℤ)))

def fill (c : Site) (m : ℕ) : PInstr := (none,.alu .mov (c.ptr+299-m) [.reg (c.ptr+300)])

def glue (c : Site) (k j : ℕ) : PInstr :=
  (none,.alu (.pack (8*j)) (coin c k) [.reg (coin c k),.reg (byte c (8*k+j))])

def coinCode (c : Site) (k : ℕ) : List PInstr :=
  [(none,.alu .mov (coin c k) [.reg (byte c (8*k+0))]),
   glue c k 1,glue c k 2,glue c k 3,glue c k 4,glue c k 5,glue c k 6,glue c k 7]

def program (c : Site) : List PInstr :=
  [load c 0,load c 1,load c 2,load c 3,load c 4,load c 5,load c 6,load c 7,
   (none,.bra (join c)),
   (none,.alu .mov (c.ptr+293) [.imm 64]),
   (none,.st .weak (.sp .local) 4 (.disp (ptr c) 64 ((4*7 : ℕ) : ℤ)) [.reg (c.ptr+293)]),
   (none,.alu .mov (c.ptr+300) [.imm 0]),
   fill c 0,fill c 1,fill c 2,fill c 3,fill c 4,fill c 5] ++
  coinCode c 0 ++ coinCode c 1 ++ coinCode c 2

/-- The forty-two instructions of a site, with every operand and width. -/
def Code (c : Site) (C : List PInstr) : Prop := (C.drop (normal c)).take 42 = program c

variable {c : Site} {C : List PInstr} {i j k m : ℕ}

theorem Code.get (h : Code c C) (hm : m < 42) : C[normal c+m]? = (program c)[m]? := by
  rw [← h,List.getElem?_take_of_lt hm,List.getElem?_drop]

theorem Code.load (h : Code c C) (hm : m < 8) : C[normal c+m]? = some (load c m) := by
  rw [h.get (by omega)]
  interval_cases m <;> rfl

theorem Code.coin (h : Code c C) (hk : k < 3) (hm : m < 8) :
    C[join c+8*k+m]? = (coinCode c k)[m]? := by
  rw [show join c+8*k+m = normal c+(18+8*k+m) by unfold join normal; omega,h.get (by omega)]
  interval_cases k <;> interval_cases m <;> rfl

/-! ## Values -/

/-- The partial coin after byte `j` has been joined. -/
def acc (x : ℕ) : ℕ → ℕ
  | 0 => bits x (8*0) 8
  | j+1 => (AluOp.pack (8*(j+1))).apply [acc x j,bits x (8*(j+1)) 8]

/-- Joining the eight bytes of a 64-bit value gives the value back. -/
theorem acc_eq {x : ℕ} (hx : x < 2^64) : acc x 7 = x := by
  change cat 56 (bits x 56 8) (cat 48 (bits x 48 8) (cat 40 (bits x 40 8) (cat 32 (bits x 32 8)
    (cat 24 (bits x 24 8) (cat 16 (bits x 16 8) (cat 8 (bits x 8 8) (bits x 0 8))))))) = x
  unfold cat bits
  omega

/-- The words of the saturated quotient. -/
theorem word_saturated (hi : i < 8) : Fixed.word (2^230) i = if i = 7 then 64 else 0 := by
  unfold Fixed.word
  interval_cases i <;> norm_num

/-! ## Register updates -/

variable {T : Type} {P : Machine T} {t : T} {R : Loc → Prop} {M N : Mem} {s z a : Thread}
  {W : WriteSet} {q l : ℕ} {x : ℕ → ℕ}

theorem set_eq (y : Thread) (d v : ℕ) : ((y.set d v).adv).regs d = some v := by
  simp [TState.set,TState.adv]

theorem set_ne (y : Thread) {r d : ℕ} (v : ℕ) (h : r ≠ d) :
    ((y.set d v).adv).regs r = y.regs r := by
  simp [TState.set,TState.adv,h]

theorem set_regs (y : Thread) {r d : ℕ} (v : ℕ) (h : r ≠ d) : (y.set d v).regs r = y.regs r := by
  simp [TState.set,h]

theorem adv_regs (y : Thread) : y.adv.regs = y.regs := rfl

theorem address (y : Thread) (hp : y.regs (ptr c) = some l) (room : l+32 ≤ 2^64) (hi : i < 8) :
    y.val (P.env t) (.disp (ptr c) 64 ((4*i : ℕ) : ℤ)) = some (l+4*i) := by
  change Option.map _ _ = _
  rw [hp]
  exact congrArg some (Shift.address room hi)

/-! ## The three coins -/

theorem coin_step {x : ℕ} (code : Code c C) (hk : k < 3)
    (h : Prefix P t R M N C s (join c+8*k) z)
    (bytes : ∀ j < 8, z.regs (byte c (8*k+j)) = some (bits x (8*j) 8)) (hx : x < 2^64) :
    ∃ y, Prefix P t R M N C s (join c+8*(k+1)) y ∧ y.regs (coin c k) = some x ∧
      ∀ r, r ≠ coin c k → y.regs r = z.regs r := by
  have ne : ∀ j < 8, byte c (8*k+j) ≠ coin c k := fun j hj => by
    unfold byte coin
    omega
  have r₀ := h.mov ((code.coin hk (m := 0) (by decide)).trans rfl) (acc x 0)
    (bytes 0 (by decide))
  have glue : ∀ j < 7, ∀ y, Prefix P t R M N C s (join c+8*k+(j+1)) y →
      y.regs (coin c k) = some (acc x j) → (∀ r, r ≠ coin c k → y.regs r = z.regs r) →
      Prefix P t R M N C s (join c+8*k+(j+1)+1) ((y.set (coin c k) (acc x (j+1))).adv) := by
    intro j hj y hy val frame
    refine hy.alu (o := .pack (8*(j+1)))
      (xs := [.reg (coin c k),.reg (byte c (8*k+(j+1)))])
      ((code.coin hk (m := j+1) (by omega)).trans (by interval_cases j <;> rfl))
      [acc x j,bits x (8*(j+1)) 8] _ rfl ?_ rfl rfl
    simp [TState.val,val,frame _ (ne (j+1) (by omega)),bytes (j+1) (by omega)]
  have keep : ∀ (y : Thread) (v : ℕ), (∀ r, r ≠ coin c k → y.regs r = z.regs r) →
      ∀ r, r ≠ coin c k → ((y.set (coin c k) v).adv).regs r = z.regs r :=
    fun y v frame r hr => (set_ne y v hr).trans (frame r hr)
  have f₀ := keep z (acc x 0) (fun _ _ => rfl)
  have r₁ := glue 0 (by decide) _ r₀ (set_eq _ _ _) f₀
  have f₁ := keep _ (acc x 1) f₀
  have r₂ := glue 1 (by decide) _ r₁ (set_eq _ _ _) f₁
  have f₂ := keep _ (acc x 2) f₁
  have r₃ := glue 2 (by decide) _ r₂ (set_eq _ _ _) f₂
  have f₃ := keep _ (acc x 3) f₂
  have r₄ := glue 3 (by decide) _ r₃ (set_eq _ _ _) f₃
  have f₄ := keep _ (acc x 4) f₃
  have r₅ := glue 4 (by decide) _ r₄ (set_eq _ _ _) f₄
  have f₅ := keep _ (acc x 5) f₄
  have r₆ := glue 5 (by decide) _ r₅ (set_eq _ _ _) f₅
  have f₆ := keep _ (acc x 6) f₅
  have r₇ := glue 6 (by decide) _ r₆ (set_eq _ _ _) f₆
  have f₇ := keep _ (acc x 7) f₆
  exact ⟨_,r₇,(set_eq _ _ _).trans (congrArg some (acc_eq hx)),f₇⟩

/-- The packing of the three coins. Each coin register receives the 64-bit value whose
bytes the byte registers hold. Every other register keeps its value. -/
theorem pack (code : Code c C) (hc : (P.env t).code = C) (safe : a.fault = false)
    (line : a.pc = join c)
    (bytes : ∀ k < 3, ∀ j < 8, a.regs (byte c (8*k+j)) = some (bits (x k) (8*j) 8))
    (hx : ∀ k < 3, x k < 2^64) :
    ∃ z, Lane P t R M N a z blank ∧ z.fault = false ∧ z.pc = stop c ∧
      (∀ k < 3, z.regs (coin c k) = some (x k)) ∧
      ∀ r, r < c.ptr+301 ∨ c.ptr+303 < r → z.regs r = a.regs r := by
  let I := fun (k : ℕ) (y : Thread) => y.fault = false ∧ y.pc = join c+8*k ∧
    (∀ n < k, y.regs (coin c n) = some (x n)) ∧
    ∀ r, r < c.ptr+301 ∨ c.ptr+301+k ≤ r → y.regs r = a.regs r
  have go : ∀ k < 3, ∀ y, I k y → ∃ u, Lane P t R M N y u blank ∧ I (k+1) u := by
    rintro k hk y ⟨sy,loc,done,frame⟩
    obtain ⟨u,run,val,keep⟩ := coin_step (x := x k) code hk
      (Prefix.start (R := R) (M := M) (N := N) hc sy loc)
      (fun j hj => (frame _ (.inl (by unfold byte; omega))).trans (bytes k hk j hj)) (hx k hk)
    refine ⟨u,run.path,run.safe,run.line,?_,?_⟩
    · intro n hn
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with lt | rfl
      · exact (keep _ (by unfold coin; omega)).trans (done n lt)
      · exact val
    · intro r hr
      exact (keep r (by unfold coin; omega)).trans (frame r (by omega))
  obtain ⟨z,path,sz,loc,done,frame⟩ :=
    Lane.loop (n := 3) I go ⟨safe,line,fun _ h => by omega,fun _ _ => rfl⟩
  exact ⟨z,path,sz,loc.trans (by unfold join stop; omega),done,
    fun r hr => frame r (by omega)⟩

/-! ## The state at the call of the cutoff -/

/-- The registers at the first instruction of the cutoff call. The word registers hold the
quotient `q` and the coin registers hold the three coins. -/
structure Output (c : Site) (s z : Thread) (q : ℕ) (x : ℕ → ℕ) : Prop where
  safe : z.fault = false
  line : z.pc = stop c
  words : ∀ i < 8, z.regs (word c i) = some (Fixed.word q i)
  coins : ∀ k < 3, z.regs (coin c k) = some (x k)
  frame : ∀ r, Kept c r → z.regs r = s.regs r

/-! ## The normal path -/

/-- The eight loads of the normal path, from the top word down. -/
theorem loads (code : Code c C) (hc : (P.env t).code = C) (safe : s.fault = false)
    (line : s.pc = normal c) (hp : s.regs (ptr c) = some l) (room : l+32 ≤ 2^64)
    (mem : ∀ i < 8, Load (P.env t) R M (.sp .local) 4 (l+4*i) (Fixed.word q i)) :
    ∃ z, Lane P t R M N s z blank ∧ z.fault = false ∧ z.pc = normal c+8 ∧
      (∀ i < 8, z.regs (word c i) = some (Fixed.word q i)) ∧
      ∀ r, r < c.ptr+293 ∨ c.ptr+301 ≤ r → z.regs r = s.regs r := by
  let I := fun (k : ℕ) (y : Thread) => y.fault = false ∧ y.pc = normal c+k ∧
    (∀ m < k, y.regs (c.ptr+293+m) = some (Fixed.word q (7-m))) ∧
    ∀ r, r < c.ptr+293 ∨ c.ptr+293+k ≤ r → y.regs r = s.regs r
  have go : ∀ k < 8, ∀ y, I k y → ∃ u, Lane P t R M N y u blank ∧ I (k+1) u := by
    rintro k hk y ⟨sy,loc,done,frame⟩
    have insn : (P.env t).code[y.pc]? = some (load c k) := by
      rw [hc,loc]
      exact code.load hk
    have step := Lane.load (N := N) sy insn
      (address y ((frame _ (.inl (by unfold ptr; omega))).trans hp) room (by omega))
      (mem (7-k) (by omega))
    refine ⟨_,step,sy,congrArg (·+1) loc,?_,?_⟩
    · intro m hm
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with lt | rfl
      · exact (set_ne y _ (by omega)).trans (done m lt)
      · exact set_eq _ _ _
    · intro r hr
      exact (set_ne y _ (by omega)).trans (frame r (by omega))
  obtain ⟨z,path,sz,loc,done,frame⟩ :=
    Lane.loop (n := 8) I go ⟨safe,line,fun _ h => by omega,fun _ _ => rfl⟩
  refine ⟨z,path,sz,loc,fun i hi => ?_,fun r hr => frame r (by omega)⟩
  have := done (7-i) (by omega)
  rwa [show 7-(7-i) = i by omega] at this

/-- Functional correctness of the normal exit. The block reads the eight local words of the
quotient `q`, writes no memory and reaches the call of the cutoff. -/
theorem run_normal (code : Code c C) (hc : (P.env t).code = C) (safe : s.fault = false)
    (line : s.pc = normal c) (hp : s.regs (ptr c) = some l) (room : l+32 ≤ 2^64)
    (mem : ∀ i < 8, Load (P.env t) R M (.sp .local) 4 (l+4*i) (Fixed.word q i))
    (bytes : ∀ k < 3, ∀ j < 8, s.regs (byte c (8*k+j)) = some (bits (x k) (8*j) 8))
    (hx : ∀ k < 3, x k < 2^64) :
    ∃ z, Lane P t R M N s z blank ∧ Output c s z q x := by
  obtain ⟨u,first,su,loc,words,keep⟩ := loads (N := N) code hc safe line hp room mem
  have jump := (Prefix.mk hc first su loc).jump
    (d := join c) ((code.get (m := 8) (by decide)).trans rfl) rfl
  obtain ⟨z,last,sz,stop,coins,frame⟩ := pack (R := R) (M := M) (N := N) (x := x) code hc
    jump.safe jump.line
    (fun k hk j hj => (keep _ (.inl (by unfold byte; omega))).trans (bytes k hk j hj)) hx
  refine ⟨z,jump.path.before last,sz,stop,?_,coins,?_⟩
  · intro i hi
    exact (frame _ (.inl (by unfold word; omega))).trans (words i hi)
  · rintro r (lt | gt)
    · exact (frame r (.inl (by omega))).trans (keep r (.inl lt))
    · exact (frame r (.inr gt)).trans (keep r (.inr (by omega)))

/-! ## The saturated path -/

open Shift (Run)

/-- Functional correctness of the saturated exit. The block stores 64 to local word 7, so
the local array holds `2^230` when its low seven words are zero. The registers receive
the words of `2^230`. -/
theorem run_saturated (code : Code c C) (hc : (P.env t).code = C) (safe : s.fault = false)
    (line : s.pc = saturated c) (hp : s.regs (ptr c) = some l) (room : l+32 ≤ 2^64)
    (mem : Store (P.env t) N (.sp .local) 4 (l+28) 64 W)
    (bytes : ∀ k < 3, ∀ j < 8, s.regs (byte c (8*k+j)) = some (bits (x k) (8*j) 8))
    (hx : ∀ k < 3, x k < 2^64) :
    ∃ z, Lane P t R M N s z W ∧ Output c s z (2^230) x := by
  have at' : ∀ m, 9 ≤ m → m < 18 → C[saturated c+(m-9)]? = (program c)[m]? := fun m lo hi => by
    rw [show saturated c+(m-9) = normal c+m by unfold saturated normal; omega,code.get (by omega)]
  have pn : ptr c ≠ c.ptr+293 := by unfold ptr; omega
  have r₀ := (Run.start (M := M) (N := N) hc safe line).alu (r := c.ptr+293)
    ((at' 9 (by decide) (by decide)).trans rfl) [64] 64 rfl rfl rfl rfl
  have r₁ := r₀.store ((at' 10 (by decide) (by decide)).trans rfl) (addr := l+28) (v := 64)
    (address _ ((set_ne s 64 pn).trans hp) room (i := 7) (by decide))
    (by simp [TState.val,TState.set,TState.adv]) mem
  have r₂ := r₁.alu (r := c.ptr+300) ((at' 11 (by decide) (by decide)).trans rfl) [0] 0 rfl rfl
    rfl rfl
  have r₃ := r₂.alu (r := c.ptr+299) ((at' 12 (by decide) (by decide)).trans rfl) [0] 0 rfl
    (by simp [TState.val,TState.set,TState.adv]) rfl rfl
  have r₄ := r₃.alu (r := c.ptr+298) ((at' 13 (by decide) (by decide)).trans rfl) [0] 0 rfl
    (by simp [TState.val,TState.set,TState.adv]) rfl rfl
  have r₅ := r₄.alu (r := c.ptr+297) ((at' 14 (by decide) (by decide)).trans rfl) [0] 0 rfl
    (by simp [TState.val,TState.set,TState.adv]) rfl rfl
  have r₆ := r₅.alu (r := c.ptr+296) ((at' 15 (by decide) (by decide)).trans rfl) [0] 0 rfl
    (by simp [TState.val,TState.set,TState.adv]) rfl rfl
  have r₇ := r₆.alu (r := c.ptr+295) ((at' 16 (by decide) (by decide)).trans rfl) [0] 0 rfl
    (by simp [TState.val,TState.set,TState.adv]) rfl rfl
  have r₈ := r₇.alu (r := c.ptr+294) ((at' 17 (by decide) (by decide)).trans rfl) [0] 0 rfl
    (by simp [TState.val,TState.set,TState.adv]) rfl rfl
  obtain ⟨y,run,keep,vals⟩ : ∃ y, Run P t M N C s (join c) y W ∧
      (∀ r, r < c.ptr+293 ∨ c.ptr+301 ≤ r → y.regs r = s.regs r) ∧
      ∀ i < 8, y.regs (word c i) = some (if i = 7 then 64 else 0) := by
    refine ⟨_,(r₈.cast (U := W) fun a => ⟨fun h => h.elim False.elim id,.inr⟩).move
      (by unfold saturated join; omega),fun r hr => ?_,fun i hi => ?_⟩
    · simp (disch := omega) only [set_regs,adv_regs]
    · unfold word
      interval_cases i <;> simp [TState.set,TState.adv]
  obtain ⟨z,last,sz,stop,coins,frame⟩ := pack (R := blank) (M := M) (N := N) (x := x) code hc
    run.safe run.line
    (fun k hk j hj => (keep _ (.inl (by unfold byte; omega))).trans (bytes k hk j hj)) hx
  refine ⟨z,Spec.inputs (run.path.after last fun _ _ b => b) fun _ b => b.elim,sz,stop,?_,
    coins,?_⟩
  · intro i hi
    rw [frame _ (.inl (by unfold word; omega)),word_saturated hi]
    exact vals i hi
  · rintro r (lt | gt)
    · exact (frame r (.inl (by omega))).trans (keep r (.inl lt))
    · exact (frame r (.inr gt)).trans (keep r (.inr (by omega)))

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Exit

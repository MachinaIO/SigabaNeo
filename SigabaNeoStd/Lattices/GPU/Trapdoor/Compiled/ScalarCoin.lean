import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientShift
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CutoffCall
import SigabaNeoStd.Lattices.GPU.Trapdoor.Fields

/-!
# The threshold and the comparison coin written after a cutoff call

After `cutoff` returns, `compare` in `cuda/gaussian.cuh` keeps the six
threshold words in a local array and builds
`coin((uint64_t(prefix) << 38) | (a >> 26), b, d)` in a second one. The
compiler stores the six returned registers, injects the prefix into the top
word and stores six 32-bit halves. The fifth coin word is taken from
`a >> 26` before the injection, because the prefix only changes bits 38 and
above. The three compiled copies differ by a register offset, so one proof
covers every site that carries a code certificate. The block ends at the
first instruction of the lexicographic comparison.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Scalar.Coin
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Quotient.Shift (Run)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- A compiled copy starts at `pc`. Register `low` holds the 26-bit prefix. -/
structure Site where
  pc : ℕ
  low : ℕ

namespace Site

/-- The prefix and the three tie words `a`, `b` and `d`. -/
def pre (c : Site) : ℕ := c.low
def a (c : Site) : ℕ := c.low+390
def b (c : Site) : ℕ := c.low+391
def d (c : Site) : ℕ := c.low+392

/-- The addresses of the local threshold and coin arrays. -/
def thr (c : Site) : ℕ := c.low+92
def coin (c : Site) : ℕ := c.low+93

/-- The register that holds threshold word `i` after the cutoff call. -/
def out (c : Site) (i : ℕ) : ℕ := c.low+(1736+i)

/-- The seven temporaries of the block. -/
def temp (c : Site) (k : ℕ) : ℕ := c.low+(1742+k)

def stop (c : Site) := c.pc+19

/-- The registers that the block leaves unchanged. -/
def Kept (c : Site) (r : ℕ) : Prop := r < c.low+1742 ∨ c.low+1748 < r

end Site

/-- The 192-bit comparison coin `coin((prefix << 38) | (a >> 26), b, d)`. -/
def value (p a b d : ℕ) : ℕ := p*2^166 + a/2^26*2^128 + b*2^64 + d

def put (ptr k src : ℕ) : PInstr :=
  (none,.st .weak (.sp .local) 4 (.disp ptr 64 ((4*k : ℕ) : ℤ)) [.reg src])

def program (c : Site) : List PInstr :=
  [put c.thr 0 (c.out 0),put c.thr 1 (c.out 1),put c.thr 2 (c.out 2),
   put c.thr 3 (c.out 3),put c.thr 4 (c.out 4),put c.thr 5 (c.out 5),
   (none,.alu (.cvt 64 32 false) (c.temp 0) [.reg c.pre]),
   (none,.alu (.shl 64) (c.temp 1) [.reg (c.temp 0),.imm 38]),
   (none,.alu (.shr 64 false) (c.temp 2) [.reg c.a,.imm 26]),
   (none,.alu (.or 64) (c.temp 3) [.reg (c.temp 2),.reg (c.temp 1)]),
   (none,.alu (.shr 64 false) (c.temp 4) [.reg c.d,.imm 32]),
   (none,.alu (.shr 64 false) (c.temp 5) [.reg c.b,.imm 32]),
   (none,.alu (.shr 64 false) (c.temp 6) [.reg (c.temp 3),.imm 32]),
   put c.coin 0 c.d,put c.coin 1 (c.temp 4),put c.coin 2 c.b,
   put c.coin 3 (c.temp 5),put c.coin 4 (c.temp 2),put c.coin 5 (c.temp 6)]

/-- The nineteen instructions of a site, with every operand and width. -/
def Code (c : Site) (C : List PInstr) : Prop := (C.drop c.pc).take 19 = program c

variable {c : Site} {C : List PInstr} {i k m : ℕ}

theorem Code.get (h : Code c C) (m : ℕ) (hm : m < 19) {x : PInstr}
    (e : (program c)[m]? = some x) : C[c.pc+m]? = some x := by
  rw [← e,← h,List.getElem?_take_of_lt hm,List.getElem?_drop]

/-! ## The coin and the specification -/

/-- The value agrees with the coin of `decode` in `Fields.lean`. -/
theorem value_decode (h : ℕ) [NeZero h] (r extra a b d : Word64) :
    value (r.val/2^38) a.val b.val d.val = (decode h (r,extra,a,b,d)).2.2.2.val := rfl

/-- The three words passed to `coin` in `cuda/fixed.cuh`, most significant first. -/
theorem value_words {p a b d : ℕ} (hp : p < 2^26) (ha : a < 2^64) :
    value p a b d = (p*2^38+a/2^26)*2^128 + b*2^64 + d ∧ p*2^38+a/2^26 < 2^64 := by
  unfold value
  omega

theorem value_lt {p a b d : ℕ} (hp : p < 2^26) (ha : a < 2^64) (hb : b < 2^64)
    (hd : d < 2^64) : value p a b d < 2^(32*6) := by
  unfold value
  omega

/-- The prefix is the top 26 bits of the coin. -/
theorem value_prefix {p a b d : ℕ} (ha : a < 2^64) (hb : b < 2^64) (hd : d < 2^64) :
    value p a b d / 2^166 = p := by
  unfold value
  omega

/-! ## Word arithmetic -/

/-- The upper half of a 64-bit register. -/
def upper (x : ℕ) : ℕ := (AluOp.shr 64 false).apply [x,32]

/-- The register `a >> 26`, before the prefix is injected. -/
def tail (a : ℕ) : ℕ := (AluOp.shr 64 false).apply [a,26]

/-- The register `(a >> 26) | (prefix << 38)`. -/
def top (p a : ℕ) : ℕ :=
  (AluOp.or 64).apply [tail a,(AluOp.shl 64).apply [(AluOp.cvt 64 32 false).apply [p],38]]

theorem upper_eq {x : ℕ} (hx : x < 2^64) : upper x = x/2^32 := by
  change (x % 2^64) >>> 32 = _
  rw [Nat.mod_eq_of_lt hx,Nat.shiftRight_eq_div_pow]

theorem tail_eq {a : ℕ} (ha : a < 2^64) : tail a = a/2^26 := by
  change (a % 2^64) >>> 26 = _
  rw [Nat.mod_eq_of_lt ha,Nat.shiftRight_eq_div_pow]

theorem top_eq (p : ℕ) {a : ℕ} (ha : a < 2^64) : top p a = 2^38*(p % 2^26) + a/2^26 := by
  have small : a/2^26 < 2^38 := by omega
  have left : (p % 2^32 % 2^64) <<< 38 % 2^64 = 2^38*(p % 2^26) := by
    rw [Nat.shiftLeft_eq]
    omega
  change (tail a ||| (p % 2^32 % 2^64) <<< 38 % 2^64) % 2^64 = _
  rw [tail_eq ha,left,Nat.lor_comm,← Nat.two_pow_add_eq_or_of_lt small]
  omega

variable {p a b d : ℕ}

theorem word0 :
    Fixed.word (value p a b d) 0 % 2^(8*4) = d % 2^(8*4) := by
  unfold Fixed.word value
  omega

theorem word1 (hd : d < 2^64) :
    Fixed.word (value p a b d) 1 % 2^(8*4) = upper d % 2^(8*4) := by
  rw [upper_eq hd]
  unfold Fixed.word value
  omega

theorem word2 (hd : d < 2^64) :
    Fixed.word (value p a b d) 2 % 2^(8*4) = b % 2^(8*4) := by
  unfold Fixed.word value
  omega

theorem word3 (hb : b < 2^64) (hd : d < 2^64) :
    Fixed.word (value p a b d) 3 % 2^(8*4) = upper b % 2^(8*4) := by
  rw [upper_eq hb]
  unfold Fixed.word value
  omega

/-- The store of `a >> 26` drops exactly the bits that the prefix would change. -/
theorem word4 (ha : a < 2^64) (hb : b < 2^64) (hd : d < 2^64) :
    Fixed.word (value p a b d) 4 % 2^(8*4) = tail a % 2^(8*4) := by
  rw [tail_eq ha]
  unfold Fixed.word value
  omega

theorem word5 (ha : a < 2^64) (hb : b < 2^64) (hd : d < 2^64) :
    Fixed.word (value p a b d) 5 % 2^(8*4) = upper (top p a) % 2^(8*4) := by
  rw [top_eq p ha,upper_eq (by omega)]
  unfold Fixed.word value
  omega

/-! ## Stores -/

variable {T : Type} {P : Machine T} {t : T} {M N : Mem} {s z : Thread}
  {W U : WriteSet} {l v u : ℕ} {e : Env Reg Loc} {sp : Win} {w addr : ℕ}

/-- A store only sees the low bytes of its operand. -/
theorem resize (h : Store e N sp w addr v W) (eq : v % 2^(8*w) = u % 2^(8*w)) :
    Store e N sp w addr u W := by
  obtain ⟨ls,he,len,nd,ok,put⟩ := h
  exact ⟨ls,he,len,nd,ok,eq ▸ put⟩

theorem offset (room : l+24 ≤ 2^64) (hk : k < 6) :
    Lachesis.ofInt 64 ((l : ℤ) + ((4*k : ℕ) : ℤ)) = l+4*k := by
  unfold Lachesis.ofInt
  omega

theorem address {r : ℕ} (ptr : z.regs r = some l) (room : l+24 ≤ 2^64) (hk : k < 6) :
    z.val e (.disp r 64 ((4*k : ℕ) : ℤ)) = some (l+4*k) := by
  change Option.map _ _ = _
  rw [ptr]
  exact congrArg some (offset room hk)

theorem six (Q : ℕ → Prop) : (∃ i < 6, Q i) ↔ Q 0 ∨ Q 1 ∨ Q 2 ∨ Q 3 ∨ Q 4 ∨ Q 5 := by
  constructor
  · rintro ⟨i,hi,h⟩
    interval_cases i <;> simp [h]
  · rintro (h|h|h|h|h|h) <;> exact ⟨_,by decide,h⟩

/-! ## The block -/

variable {W V : ℕ → WriteSet} {x n : ℕ}

/-- Functional correctness of one compiled copy. The block stores the six
threshold words held in registers and the six words of the coin. Every
register outside the seven temporaries keeps its value, including the two
array addresses. -/
theorem run {R : Loc → Prop} (code : Code c C) (hc : (P.env t).code = C)
    (safe : s.fault = false) (line : s.pc = c.pc)
    (thr : s.regs c.thr = some l) (room : l+24 ≤ 2^64)
    (coin : s.regs c.coin = some n) (space : n+24 ≤ 2^64)
    (outs : ∀ i < 6, s.regs (c.out i) = some (Fixed.word x i))
    (pre : s.regs c.pre = some p)
    (ra : s.regs c.a = some a) (rb : s.regs c.b = some b) (rd : s.regs c.d = some d)
    (ha : a < 2^64) (hb : b < 2^64) (hd : d < 2^64)
    (thresholds : ∀ i < 6, Store (P.env t) N (.sp .local) 4 (l+4*i) (Fixed.word x i) (W i))
    (coins : ∀ i < 6, Store (P.env t) N (.sp .local) 4 (n+4*i)
      (Fixed.word (value p a b d) i) (V i)) :
    ∃ z, Lane P t R M N s z (fun q => ∃ i < 6, W i q ∨ V i q) ∧ z.fault = false ∧
      z.pc = c.stop ∧ ∀ r, c.Kept r → z.regs r = s.regs r := by
  -- The six threshold words.
  have h := Run.start (M := M) (N := N) hc safe line
  have h := h.store (code.get 0 (by decide) rfl) (address thr room (by decide))
    (outs 0 (by decide)) (thresholds 0 (by decide))
  have h := h.store (code.get 1 (by decide) rfl) (address thr room (by decide))
    (outs 1 (by decide)) (thresholds 1 (by decide))
  have h := h.store (code.get 2 (by decide) rfl) (address thr room (by decide))
    (outs 2 (by decide)) (thresholds 2 (by decide))
  have h := h.store (code.get 3 (by decide) rfl) (address thr room (by decide))
    (outs 3 (by decide)) (thresholds 3 (by decide))
  have h := h.store (code.get 4 (by decide) rfl) (address thr room (by decide))
    (outs 4 (by decide)) (thresholds 4 (by decide))
  have h := h.store (code.get 5 (by decide) rfl) (address thr room (by decide))
    (outs 5 (by decide)) (thresholds 5 (by decide))
  obtain ⟨y,h,same⟩ : ∃ y, Run P t M N C s (c.pc+6) y
      (fun q => (((((blank q ∨ W 0 q) ∨ W 1 q) ∨ W 2 q) ∨ W 3 q) ∨ W 4 q) ∨ W 5 q) ∧
      y.regs = s.regs := ⟨_,h,rfl⟩
  -- The prefix enters the top word.
  have ra : s.regs (c.low+390) = some a := ra
  have rb' : s.regs (c.low+391) = some b := rb
  have rd' : s.regs (c.low+392) = some d := rd
  have h := h.alu (code.get 6 (by decide) rfl) [p] _ rfl
    (by simp [TState.val,same,pre]) rfl rfl
  have h := h.alu (code.get 7 (by decide) rfl) [(AluOp.cvt 64 32 false).apply [p],38] _ rfl
    (by simp [TState.val,TState.set,TState.adv]) rfl rfl
  have h := h.alu (code.get 8 (by decide) rfl) [a,26] (tail a) rfl
    (by simp [TState.val,TState.set,TState.adv,Site.temp,Site.a,same,ra]) rfl rfl
  have h := h.alu (code.get 9 (by decide) rfl) _ (top p a) rfl
    (by simp [TState.val,TState.set,TState.adv,Site.temp]) rfl rfl
  have h := h.alu (code.get 10 (by decide) rfl) [d,32] (upper d) rfl
    (by simp [TState.val,TState.set,TState.adv,Site.temp,Site.d,same,rd']) rfl rfl
  have h := h.alu (code.get 11 (by decide) rfl) [b,32] (upper b) rfl
    (by simp [TState.val,TState.set,TState.adv,Site.temp,Site.b,same,rb']) rfl rfl
  have h := h.alu (code.get 12 (by decide) rfl) [top p a,32] (upper (top p a)) rfl
    (by simp [TState.val,TState.set,TState.adv,Site.temp]) rfl rfl
  obtain ⟨y,h,t₂,t₄,t₅,t₆,keep⟩ : ∃ y, Run P t M N C s (c.pc+13) y
      (fun q => (((((blank q ∨ W 0 q) ∨ W 1 q) ∨ W 2 q) ∨ W 3 q) ∨ W 4 q) ∨ W 5 q) ∧
      y.regs (c.temp 2) = some (tail a) ∧ y.regs (c.temp 4) = some (upper d) ∧
      y.regs (c.temp 5) = some (upper b) ∧ y.regs (c.temp 6) = some (upper (top p a)) ∧
      ∀ r, c.Kept r → y.regs r = s.regs r := by
    refine ⟨_,h,?_,?_,?_,?_,?_⟩
    · simp [TState.set,TState.adv,Site.temp]
    · simp [TState.set,TState.adv,Site.temp]
    · simp [TState.set,TState.adv,Site.temp]
    · simp [TState.set,TState.adv,Site.temp]
    · intro r hr
      have ne : ∀ k < 7, r ≠ c.temp k := fun k hk => by
        unfold Site.Kept at hr
        unfold Site.temp
        omega
      simp [TState.set,TState.adv,same,ne 0 (by decide),ne 1 (by decide),ne 2 (by decide),
        ne 3 (by decide),ne 4 (by decide),ne 5 (by decide),ne 6 (by decide)]
  -- The six coin words.
  have kept : ∀ r, r ≤ c.low+392 → y.regs r = s.regs r := fun r hr =>
    keep r (.inl (by omega))
  have coin : y.regs c.coin = some n := (kept _ (by unfold Site.coin; omega)).trans coin
  have rb : y.regs c.b = some b := (kept _ (by unfold Site.b; omega)).trans rb
  have rd : y.regs c.d = some d := (kept _ (by unfold Site.d; omega)).trans rd
  have h := h.store (code.get 13 (by decide) rfl) (address coin space (by decide))
    rd (resize (coins 0 (by decide)) word0)
  have h := h.store (code.get 14 (by decide) rfl) (address coin space (by decide))
    t₄ (resize (coins 1 (by decide)) (word1 hd))
  have h := h.store (code.get 15 (by decide) rfl) (address coin space (by decide))
    rb (resize (coins 2 (by decide)) (word2 hd))
  have h := h.store (code.get 16 (by decide) rfl) (address coin space (by decide))
    t₅ (resize (coins 3 (by decide)) (word3 hb hd))
  have h := h.store (code.get 17 (by decide) rfl) (address coin space (by decide))
    t₂ (resize (coins 4 (by decide)) (word4 ha hb hd))
  have h := h.store (code.get 18 (by decide) rfl) (address coin space (by decide))
    t₆ (resize (coins 5 (by decide)) (word5 ha hb hd))
  have h := h.cast (U := fun q => ∃ i < 6, W i q ∨ V i q) fun q => by
    rw [six]
    simp only [blank]
    tauto
  exact ⟨_,Spec.inputs h.path fun _ q => q.elim,h.safe,h.line,keep⟩

/-! ## After the cutoff call -/

/-- The site directly follows the copy of the six returned words. -/
structure After (c : Site) (f : Cutoff.Call) : Prop where
  pc : c.pc = f.copyPc+48
  out : c.low+1736 = f.site.base+1343

/-- The block after a returned cutoff call. The threshold stored is the
cutoff of the argument `g` of the call. -/
theorem after {R : Loc → Prop} {f : Cutoff.Call} {o : Thread} {g bucket : ℕ}
    (code : Code c C) (link : After c f) (hc : (P.env t).code = C)
    (ret : f.Output o g bucket s)
    (thr : s.regs c.thr = some l) (room : l+24 ≤ 2^64)
    (coin : s.regs c.coin = some n) (space : n+24 ≤ 2^64)
    (pre : s.regs c.pre = some p)
    (ra : s.regs c.a = some a) (rb : s.regs c.b = some b) (rd : s.regs c.d = some d)
    (ha : a < 2^64) (hb : b < 2^64) (hd : d < 2^64)
    (thresholds : ∀ i < 6, Store (P.env t) N (.sp .local) 4 (l+4*i)
      (Fixed.word (Fixed.cutoff g bucket) i) (W i))
    (coins : ∀ i < 6, Store (P.env t) N (.sp .local) 4 (n+4*i)
      (Fixed.word (value p a b d) i) (V i)) :
    ∃ z, Lane P t R M N s z (fun q => ∃ i < 6, W i q ∨ V i q) ∧ z.fault = false ∧
      z.pc = c.stop ∧ ∀ r, c.Kept r → z.regs r = s.regs r := by
  obtain ⟨safe,line,-,outs⟩ := ret
  refine run code hc safe (line.trans link.pc.symm) thr room coin space (fun i hi => ?_)
    pre ra rb rd ha hb hd thresholds coins
  rw [← outs i hi]
  refine congrArg _ ?_
  have := link.out
  unfold Site.out Cutoff.Call.outReg
  omega

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Scalar.Coin

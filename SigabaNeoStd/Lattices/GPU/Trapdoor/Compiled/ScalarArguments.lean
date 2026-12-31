import SigabaNeoStd.GPU.PTX.Block.Straight
import SigabaNeoStd.GPU.PTX.Block.ChoicePath
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ScalarProduct

/-!
# The arguments of the exact Gaussian comparison

A tied proposal calls `resolve` in `cuda/gaussian.cuh`. The compiler inlines
the call and first passes the eleven arguments through byte registers:

| argument | bytes | source field      |
|----------|-------|-------------------|
| 0        | 8     | `c.value`         |
| 1        | 4     | `c.bucket`        |
| 2        | 4     | `c.prefix`        |
| 3, 4     | 8, 8  | `distance`, low word first |
| 5, 6, 7  | 8 each | `den.a`, `den.b`, `den.width` |
| 8, 9, 10 | 8 each | the tie words `a`, `b`, `d` |

It then loads the address of the local frame, packs arguments 1 to 7 again
and forms the two 128-bit factors `den.a * den.b` and `den.width * den.width`
of the denominator, each as a low register, a high register and the upper
half of the high register. The block ends just before the first instruction
of the product in 32-bit limbs.

The gadget kernel also invalidates the carry register between the unpacks and
the packs. `run` therefore gives a `Choice.Path`, and its continuation must
hold for both carry values. `lane` gives an ordinary lane for a site without
that instruction.

The three compiled copies differ by a register offset, the eleven sources,
the frame address and the carry register. `program` lists the block for a
site and `Code` compares it with the decoded instructions.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Scalar.Arguments
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open PtxSym.Block.Straight (File find scan Tracks Reads relocate)
open PtxSym.Block.Choice (Path)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- A compiled copy starts at `pc`. Register `low` is the first byte register.
`src i` is the source of argument `i`, `cc` the carry register that the block
invalidates, if any, and `frame` the address of the local frame. -/
structure Site where
  pc : ℕ
  low : ℕ
  src : ℕ → Src Reg
  cc : Option ℕ
  frame : ℕ

/-- The first byte of argument `i`, relative to `low`. -/
def offset (i : ℕ) : ℕ := [0,8,12,16,24,32,40,48,56,64,72].getD i 0

/-- The number of bytes of argument `i`. -/
def width (i : ℕ) : ℕ := cond (Nat.beq i 1 || Nat.beq i 2) 4 8

/-- A source is an immediate or a register below the block. -/
def below (low : ℕ) : Src Reg → Bool
  | .reg r => Nat.blt r low
  | .imm _ => true
  | _ => false

namespace Site

/-- Byte `j` of argument `i`. -/
def byte (c : Site) (i j : ℕ) : ℕ := c.low+(offset i+j)

/-- Output register `k`. Register 0 is the frame address. -/
def out (c : Site) (k : ℕ) : ℕ := c.low+(88+k)

/-- The first instruction after the unpacks. -/
def mid (c : Site) : ℕ := c.pc+11

/-- The first of the 56 register computations. -/
def alu (c : Site) : ℕ := c.mid+c.cc.elim 0 fun _ => 1

def stop (c : Site) : ℕ := c.alu+56

/-- The block reads its sources and its carry register below its own
registers, and the frame address is a 64-bit value. -/
structure Valid (c : Site) : Prop where
  src : ∀ i < 11, below c.low (c.src i) = true
  cc : ∀ r : ℕ, c.cc = some r → r < c.low
  frame : c.frame < 2^64

/-- The registers that the block leaves unchanged. Eight byte registers
between the arguments and the outputs are not assigned. -/
def Kept (c : Site) (r : ℕ) : Prop :=
  (r < c.low ∨ (c.low+80 ≤ r ∧ r < c.low+88) ∨ c.low+102 < r) ∧ c.cc ≠ some r

end Site

/-! ## The program -/

def bytes (b : ℕ) : ℕ → List Reg
  | 0 => []
  | n+1 => b :: bytes (b+1) n

def arg (c : Site) (i : ℕ) : PInstr :=
  (none,.unpack 8 (bytes (c.byte i 0) (width i)) (c.src i))

/-- The carry register holds a call-clobbered value. -/
def carry : Option ℕ → List PInstr
  | none => []
  | some r => [(none,.havoc 1 r [])]

/-- The pack of `n+1` byte registers from `b` on into register `d`. -/
def join (d b : Reg) : ℕ → List PInstr
  | 0 => [(none,.alu .mov d [.reg b])]
  | n+1 => join d b n ++ [(none,.alu (.pack (8*(n+1))) d [.reg d,.reg (b+(n+1))])]

def high (d a : Reg) : PInstr := (none,.alu (.shr 64 false) d [.reg a,.imm 32])
def mulLo (d a b : Reg) : PInstr := (none,.alu (.mulLo 64) d [.reg a,.reg b])
def mulHi (d a b : Reg) : PInstr := (none,.alu (.mulHi 64 false) d [.reg a,.reg b])

/-- The 56 register computations, with registers relative to `low`. -/
def body (frame : ℕ) : List PInstr :=
  (none,.alu .mov 88 [.imm frame]) ::
    (join 89 16 7 ++ join 90 24 7 ++ join 91 8 3 ++ join 92 12 3 ++ [high 93 90] ++
      join 94 32 7 ++ join 95 40 7 ++ [mulLo 96 94 95,mulHi 97 94 95,high 98 97] ++
      join 99 48 7 ++ [mulLo 100 99 99,mulHi 101 99 99,high 102 101])

def program (c : Site) : List PInstr :=
  (List.range 11).map (arg c) ++ (carry c.cc ++ (body c.frame).map (relocate c.low))

/-- The 67 or 68 instructions of a site, with every operand and width. -/
def Code (c : Site) (C : List PInstr) : Prop :=
  (C.drop c.pc).take (c.stop-c.pc) = program c

variable {c : Site} {C : List PInstr} {i j k m : ℕ}

theorem Code.get (h : Code c C) {x : PInstr} (e : (program c)[m]? = some x) :
    C[c.pc+m]? = some x := by
  rw [← h,List.getElem?_take] at e
  split at e
  · rwa [List.getElem?_drop] at e
  · cases e

theorem Code.unpack (h : Code c C) (hi : i < 11) : C[c.pc+i]? = some (arg c i) := by
  apply h.get
  unfold program
  rw [List.getElem?_append_left (by simpa using hi)]
  simp [hi]

theorem Code.clobber (h : Code c C) {r : ℕ} (e : c.cc = some r) :
    C[c.mid]? = some (none,.havoc 1 r []) := by
  apply h.get (m := 11)
  unfold program
  rw [List.getElem?_append_right (by simp),e]
  rfl

theorem Code.compute (h : Code c C) : Straight.At c.low (body c.frame) C c.alu 56 := by
  have len : ((List.range 11).map (arg c) ++ carry c.cc).length = c.alu-c.pc := by
    unfold Site.alu Site.mid
    cases c.cc with
    | none => simp [carry]
    | some r =>
      simp [carry]
      omega
  have cut := congrArg (List.drop (c.alu-c.pc)) h
  unfold program at cut
  rw [← List.append_assoc,← len,List.drop_left,len,List.drop_take,List.drop_drop] at cut
  rw [show c.pc+(c.alu-c.pc) = c.alu by unfold Site.alu Site.mid; omega,
    show c.stop-c.pc-(c.alu-c.pc) = 56 by unfold Site.stop Site.alu Site.mid; omega] at cut
  exact cut

/-! ## Evaluation over natural numbers -/

def source (ρ : File ℕ) : Src Reg → Option ℕ
  | .reg r => find ρ r
  | .imm n => some n
  | _ => none

def sources (ρ : File ℕ) : List (Src Reg) → Option (List ℕ)
  | [] => some []
  | a::t => (source ρ a).bind fun x => (sources ρ t).map (x :: ·)

/-- The operations of the block with their operand counts. The model leaves
no result of them open. -/
def exact : AluOp → List ℕ → Bool
  | .mov, [_] => true
  | .pack _, [_,_] => true
  | .shr _ false, [_,_] => true
  | .mulLo _, [_,_] => true
  | .mulHi _ false, [_,_] => true
  | _, _ => false

def eval : Straight.Eval ℕ := fun ρ o args =>
  (sources ρ args).bind fun vs => cond (exact o vs) (some (o.apply vs)) none

theorem exact_sound {o : AluOp} {vs : List ℕ} (h : exact o vs = true) :
    vs.length = o.arity ∧ o.unspec vs = none := by
  unfold exact at h
  split at h <;> first | exact ⟨rfl,rfl⟩ | cases h

theorem sources_sound {b : ℕ} {s : Thread} {ρ : File ℕ} (h : Tracks id b s ρ)
    (e : Env Reg Loc) {args : List (Src Reg)} {xs : List ℕ} (ok : sources ρ args = some xs) :
    args.length = xs.length ∧ (args.map (Straight.shift b)).mapM (s.val e) = some xs := by
  induction args generalizing xs with
  | nil =>
    cases ok
    exact ⟨rfl,rfl⟩
  | cons a t ih =>
    obtain ⟨x,hx,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ys,hy,rfl⟩ := Option.map_eq_some_iff.mp rest
    obtain ⟨len,read⟩ := ih hy
    have hv : s.val e (Straight.shift b a) = some x := by
      cases a with
      | reg r => exact h r x hx
      | imm n => exact hx
      | _ => cases hx
    refine ⟨congrArg (·+1) len,?_⟩
    rw [List.map_cons,List.mapM_cons,hv,read]
    rfl

theorem eval_sound {b : ℕ} : Straight.Sound eval id b := by
  intro s ρ o args v h e ok
  obtain ⟨xs,hx,hop⟩ := Option.bind_eq_some_iff.mp ok
  cases hp : exact o xs <;> rw [hp] at hop
  · cases hop
  · cases hop
    obtain ⟨len,read⟩ := sources_sound h e hx
    obtain ⟨arity,spec⟩ := exact_sound hp
    exact ⟨xs,len.trans arity,read,spec,rfl⟩

/-! ## Unpacking into consecutive byte registers -/

variable {T : Type} {P : Machine T} {t : T} {R : Loc → Prop} {M N : Mem}
  {s z : Thread} {b n x : ℕ} {a : Src Reg}

/-- The registers after an unpack, before the PC moves. -/
def spread (x : ℕ) (ds : List Reg) (k : ℕ) (s : Thread) : Thread :=
  (ds.zipIdx k).foldl (fun t (d,i) => t.set d (bits x (i*8) 8)) s

theorem spread_regs (x : ℕ) (r : ℕ) : ∀ (n b k : ℕ) (s : Thread),
    (spread x (bytes b n) k s).regs r =
      if b ≤ r ∧ r < b+n then some (bits x ((k+(r-b))*8) 8) else s.regs r
  | 0, b, k, s => by
    have out : ¬(b ≤ r ∧ r < b+0) := by omega
    simp only [out,ite_false]
    rfl
  | n+1, b, k, s => by
    change (spread x (bytes (b+1) n) (k+1) (s.set b (bits x (k*8) 8))).regs r = _
    rw [spread_regs x r n (b+1) (k+1)]
    by_cases e : r = b
    · subst r
      simp [TState.set]
    · by_cases h : b+1 ≤ r ∧ r < b+1+n
      · have inside : b ≤ r ∧ r < b+(n+1) := by omega
        simp only [h,inside,and_self,ite_true]
        congr 3
        omega
      · have out : ¬(b ≤ r ∧ r < b+(n+1)) := by omega
        simp only [h,out,ite_false]
        simp [TState.set,e]

theorem spread_state (x : ℕ) : ∀ (ds : List Reg) (k : ℕ) (s : Thread),
    (spread x ds k s).fault = s.fault ∧ (spread x ds k s).pc = s.pc
  | [], _, _ => ⟨rfl,rfl⟩
  | d::ds, k, s => spread_state x ds (k+1) (s.set d (bits x (k*8) 8))

theorem unpack {ds : List Reg} (safe : s.fault = false)
    (line : (P.env t).code[s.pc]? = some (none,.unpack 8 ds a))
    (read : s.val (P.env t) a = some x) :
    Lane P t R M N s (spread x ds 0 s).adv blank := by
  refine Lane.pure (fun sc => by cases sc <;> simp [reached,line]) ?_
  simp [Valid,line,Lachesis.step,Instr.step,safe,Guard.eval,read,recPure,spread]

/-! ## Values -/

/-- The pack of bytes 0 to `k` of `x`, as the block computes it. -/
def glue (x : ℕ) : ℕ → ℕ
  | 0 => AluOp.mov.apply [bits x (0*8) 8]
  | k+1 => (AluOp.pack (8*(k+1))).apply [glue x k,bits x ((k+1)*8) 8]

def upper (v : ℕ) : ℕ := (AluOp.shr 64 false).apply [v,32]
def mulLow (v w : ℕ) : ℕ := (AluOp.mulLo 64).apply [v,w]
def mulHigh (v w : ℕ) : ℕ := (AluOp.mulHi 64 false).apply [v,w]

/-- The byte registers of argument `i`. -/
def cells (x : ℕ → ℕ) (i : ℕ) : File ℕ :=
  (List.range (width i)).map fun j => (offset i+j,bits (x i) (j*8) 8)

/-- The byte registers that the block packs. -/
def inputs (x : ℕ → ℕ) : File ℕ := [1,2,3,4,5,6,7].flatMap (cells x)

/-- The fifteen output registers. -/
def outputs (f : ℕ) (x : ℕ → ℕ) : File ℕ :=
  [(88,f),(89,glue (x 3) 7),(90,glue (x 4) 7),(91,glue (x 1) 3),(92,glue (x 2) 3),
   (93,upper (glue (x 4) 7)),(94,glue (x 5) 7),(95,glue (x 6) 7),
   (96,mulLow (glue (x 5) 7) (glue (x 6) 7)),(97,mulHigh (glue (x 5) 7) (glue (x 6) 7)),
   (98,upper (mulHigh (glue (x 5) 7) (glue (x 6) 7))),(99,glue (x 7) 7),
   (100,mulLow (glue (x 7) 7) (glue (x 7) 7)),(101,mulHigh (glue (x 7) 7) (glue (x 7) 7)),
   (102,upper (mulHigh (glue (x 7) 7) (glue (x 7) 7)))]

/-- The block assigns exactly the relative registers 88 to 102. -/
def permit (r : ℕ) : Bool := Nat.ble 88 r && Nat.ble r 102

theorem permit_range {r : ℕ} (h : permit r = true) : 88 ≤ r ∧ r ≤ 102 := by
  unfold permit at h
  rw [Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq] at h
  exact h

/-- The requested registers of a scanned file. -/
def Holds (f : File ℕ) : File ℕ → Prop
  | [] => True
  | (r,v)::σ => find f r = some v ∧ Holds f σ

theorem Holds.reads {b : ℕ} {f σ : File ℕ} (h : Tracks id b s f) (ok : Holds f σ) :
    Reads id b s σ := by
  intro r v hv
  induction σ with
  | nil => cases hv
  | cons a σ ih =>
    obtain ⟨j,y⟩ := a
    rcases List.mem_cons.mp hv with e|e
    · cases e
      exact h _ _ ok.1
    · exact ih ok.2 e

/-- The listing evaluates on every input, and the registers at its end are
the packed arguments and the halves of the two factors. -/
theorem checked (f : ℕ) (x : ℕ → ℕ) :
    ∃ σ, scan eval permit 56 (body f) (inputs x) = some σ ∧ Holds σ (outputs f x) :=
  ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem glue_quad (x : ℕ) : glue x 3 = x % 2^32 := by
  simp only [glue,AluOp.apply,cat,bits]
  omega

theorem glue_oct (x : ℕ) : glue x 7 = x % 2^64 := by
  simp only [glue,AluOp.apply,cat,bits]
  omega

theorem upper_eq {v : ℕ} (hv : v < 2^64) : upper v = v/2^32 := by
  change (v % 2^64) >>> 32 = _
  rw [Nat.mod_eq_of_lt hv,Nat.shiftRight_eq_div_pow]

theorem mulLow_eq (v w : ℕ) : mulLow v w = v*w % 2^64 := rfl

theorem mulHigh_eq {v w : ℕ} (hv : v < 2^64) (hw : w < 2^64) : mulHigh v w = v*w/2^64 := by
  have h := alu_mulHi_u64 (UInt64.ofNat v) (UInt64.ofNat w)
  rwa [toNat_ofNat_lt hv,toNat_ofNat_lt hw] at h

theorem mulHigh_lt {v w : ℕ} (hv : v < 2^64) (hw : w < 2^64) : v*w/2^64 < 2^64 := by
  have := Nat.mul_lt_mul'' hv hw
  omega

/-! ## The block -/

/-- The 128-bit factor `den.a * den.b` of the denominator. -/
def factor (x : ℕ → ℕ) : ℕ := x 5 % 2^64 * (x 6 % 2^64)

/-- The 128-bit factor `den.width * den.width` of the denominator. -/
def square (x : ℕ → ℕ) : ℕ := x 7 % 2^64 * (x 7 % 2^64)

/-- The state before the first instruction of the product in 32-bit limbs.
`x i` is the value of argument `i`. Every argument stays in its byte
registers, the tie words 8 to 10 only there. -/
structure Exit (c : Site) (x : ℕ → ℕ) (s z : Thread) : Prop where
  safe : z.fault = false
  line : z.pc = c.stop
  bytes : ∀ i < 11, ∀ j < width i, z.regs (c.byte i j) = some (bits (x i) (8*j) 8)
  frame : z.regs (c.out 0) = some c.frame
  /-- The halves of the numerator `distance` and the upper half of its high word. -/
  numLow : z.regs (c.out 1) = some (x 3 % 2^64)
  numHigh : z.regs (c.out 2) = some (x 4 % 2^64)
  numTop : z.regs (c.out 5) = some (x 4 % 2^64 / 2^32)
  bucket : z.regs (c.out 3) = some (x 1 % 2^32)
  pre : z.regs (c.out 4) = some (x 2 % 2^32)
  a : z.regs (c.out 6) = some (x 5 % 2^64)
  b : z.regs (c.out 7) = some (x 6 % 2^64)
  /-- The halves of `den.a * den.b` and the upper half of its high word. -/
  factorLow : z.regs (c.out 8) = some (factor x % 2^64)
  factorHigh : z.regs (c.out 9) = some (factor x / 2^64)
  factorTop : z.regs (c.out 10) = some (factor x / 2^64 / 2^32)
  width : z.regs (c.out 11) = some (x 7 % 2^64)
  /-- The halves of `den.width * den.width` and the upper half of its high word. -/
  squareLow : z.regs (c.out 12) = some (square x % 2^64)
  squareHigh : z.regs (c.out 13) = some (square x / 2^64)
  squareTop : z.regs (c.out 14) = some (square x / 2^64 / 2^32)
  /-- The carry register holds one of its two values. -/
  carry : ∀ r : ℕ, c.cc = some r → ∃ y < 2, z.regs r = some y
  kept : ∀ r : ℕ, c.Kept r → z.regs r = s.regs r

theorem layout : ∀ k < 11, offset k+width k ≤ 80 ∧ ∀ i < k, offset i+width i ≤ offset k := by
  decide

theorem val_below {e : Env Reg Loc} {y : Thread} {l : ℕ} (h : below l a = true)
    (same : ∀ r : ℕ, r < l → y.regs r = s.regs r) : y.val e a = s.val e a := by
  cases a with
  | reg r => exact same r (Nat.blt_eq.mp h)
  | imm n => rfl
  | _ => cases h

variable {x : ℕ → ℕ}

/-- The eleven unpacks. -/
theorem head (ok : c.Valid) (code : Code c C) (hc : (P.env t).code = C)
    (safe : s.fault = false) (line : s.pc = c.pc)
    (args : ∀ i < 11, s.val (P.env t) (c.src i) = some (x i)) :
    ∃ y, Lane P t R M N s y blank ∧ y.fault = false ∧ y.pc = c.mid ∧
      (∀ i < 11, ∀ j < width i, y.regs (c.byte i j) = some (bits (x i) (j*8) 8)) ∧
      ∀ r : ℕ, r < c.low ∨ c.low+80 ≤ r → y.regs r = s.regs r := by
  let I := fun (k : ℕ) (y : Thread) => y.fault = false ∧ y.pc = c.pc+k ∧
    (∀ i < k, ∀ j < width i, y.regs (c.byte i j) = some (bits (x i) (j*8) 8)) ∧
    ∀ r : ℕ, r < c.low ∨ c.low+80 ≤ r → y.regs r = s.regs r
  have start : I 0 s := ⟨safe,line,by omega,fun _ _ => rfl⟩
  have go : ∀ k < 11, ∀ y, I k y → ∃ v, Lane P t R M N y v blank ∧ I (k+1) v := by
    rintro k hk y ⟨hy,loc,regs,same⟩
    obtain ⟨room,apart⟩ := layout k hk
    have read : y.val (P.env t) (c.src k) = some (x k) :=
      (val_below (ok.src k hk) fun r hr => same r (.inl hr)).trans (args k hk)
    have step := unpack (R := R) (M := M) (N := N) hy
      (show (P.env t).code[y.pc]? = some (arg c k) by rw [hc,loc];exact code.unpack hk) read
    have value : ∀ r, (spread (x k) (bytes (c.byte k 0) (width k)) 0 y).adv.regs r = _ :=
      fun r => spread_regs (x k) r (width k) (c.byte k 0) 0 y
    refine ⟨_,step,(spread_state _ _ _ _).1.trans hy,
      (congrArg (·+1) (spread_state _ _ _ _).2).trans (congrArg (·+1) loc),?_,?_⟩
    · intro i hi j hj
      rw [value]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
      · have := apart i lt
        have out : ¬(c.byte k 0 ≤ c.byte i j ∧ c.byte i j < c.byte k 0+width k) := by
          unfold Site.byte
          omega
        simp only [out,ite_false]
        exact regs i lt j hj
      · have inside : c.byte i 0 ≤ c.byte i j ∧ c.byte i j < c.byte i 0+width i := by
          unfold Site.byte
          omega
        simp only [inside,and_self,ite_true]
        congr 3
        unfold Site.byte
        omega
    · intro r hr
      rw [value]
      have out : ¬(c.byte k 0 ≤ r ∧ r < c.byte k 0+width k) := by
        unfold Site.byte
        omega
      simp only [out,ite_false]
      exact same r hr
  exact Lane.loop I go start

theorem inputs_mem {r v : ℕ} (h : (r,v) ∈ inputs x) :
    ∃ i < 11, ∃ j < width i, r = offset i+j ∧ v = bits (x i) (j*8) 8 := by
  unfold inputs at h
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp h
  obtain ⟨j,hj,e⟩ := List.mem_map.mp hm
  cases e
  refine ⟨i,?_,j,List.mem_range.mp hj,rfl,rfl⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  omega

/-- The 56 register computations after the carry register is settled. -/
theorem tail {y : Thread} (ok : c.Valid) (code : Code c C) (hc : (P.env t).code = C)
    (safe : y.fault = false) (line : y.pc = c.alu)
    (bytes : ∀ i < 11, ∀ j < width i, y.regs (c.byte i j) = some (bits (x i) (j*8) 8))
    (same : ∀ r : ℕ, (r < c.low ∨ c.low+80 ≤ r) → c.cc ≠ some r → y.regs r = s.regs r)
    (cc : ∀ r : ℕ, c.cc = some r → ∃ v < 2, y.regs r = some v) :
    ∃ z, Lane P t R M N y z blank ∧ Exit c x s z := by
  obtain ⟨σ,run,hold⟩ := checked c.frame x
  have tracks : Tracks id c.low y (inputs x) := Reads.tracks fun r v hv => by
    obtain ⟨i,hi,j,hj,rfl,rfl⟩ := inputs_mem hv
    exact bytes i hi j hj
  obtain ⟨z,path,hz,pc,after,keep⟩ := Straight.scan_sound (R := R) (M := M) (N := N)
    (permit := permit) eval_sound tracks safe (by rw [hc,line];exact code.compute) run
  have reads := Holds.reads after hold
  have reg : ∀ k v, (88+k,v) ∈ outputs c.frame x → z.regs (c.out k) = some v :=
    fun k v h => reads _ _ h
  have old : ∀ r : ℕ, r < c.low+88 ∨ c.low+102 < r → z.regs r = y.regs r := fun r hr =>
    keep r fun i hi => by
      have := permit_range hi
      change (r : ℕ) ≠ c.low+i
      omega
  have w₃ := Nat.mod_lt (x 3) (show 0 < 2^64 by decide)
  have w₄ := Nat.mod_lt (x 4) (show 0 < 2^64 by decide)
  have w₅ := Nat.mod_lt (x 5) (show 0 < 2^64 by decide)
  have w₆ := Nat.mod_lt (x 6) (show 0 < 2^64 by decide)
  have w₇ := Nat.mod_lt (x 7) (show 0 < 2^64 by decide)
  refine ⟨z,path,hz,pc.trans (by rw [line];rfl),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    ?_,?_,?_⟩
  · intro i hi j hj
    have := (layout i hi).1
    rw [old (c.byte i j) (.inl (by unfold Site.byte; omega)),Nat.mul_comm]
    exact bytes i hi j hj
  · exact reg 0 _ (by simp [outputs])
  · rw [← glue_oct]
    exact reg 1 _ (by simp [outputs])
  · rw [← glue_oct]
    exact reg 2 _ (by simp [outputs])
  · rw [← upper_eq w₄,← glue_oct]
    exact reg 5 _ (by simp [outputs])
  · rw [← glue_quad]
    exact reg 3 _ (by simp [outputs])
  · rw [← glue_quad]
    exact reg 4 _ (by simp [outputs])
  · rw [← glue_oct]
    exact reg 6 _ (by simp [outputs])
  · rw [← glue_oct]
    exact reg 7 _ (by simp [outputs])
  · rw [factor,← mulLow_eq,← glue_oct,← glue_oct]
    exact reg 8 _ (by simp [outputs])
  · rw [factor,← mulHigh_eq w₅ w₆,← glue_oct,← glue_oct]
    exact reg 9 _ (by simp [outputs])
  · rw [factor,← upper_eq (mulHigh_lt w₅ w₆),← mulHigh_eq w₅ w₆,← glue_oct,← glue_oct]
    exact reg 10 _ (by simp [outputs])
  · rw [← glue_oct]
    exact reg 11 _ (by simp [outputs])
  · rw [square,← mulLow_eq,← glue_oct]
    exact reg 12 _ (by simp [outputs])
  · rw [square,← mulHigh_eq w₇ w₇,← glue_oct]
    exact reg 13 _ (by simp [outputs])
  · rw [square,← upper_eq (mulHigh_lt w₇ w₇),← mulHigh_eq w₇ w₇,← glue_oct]
    exact reg 14 _ (by simp [outputs])
  · intro r hr
    have := ok.cc r hr
    rw [old r (.inl (by omega))]
    exact cc r hr
  · rintro r ⟨hr,ne⟩
    rw [old r (by omega)]
    exact same r (by omega) ne

/-- Functional correctness of one compiled copy. The continuation receives
the exit state for each value of the carry register. -/
theorem run {H : Thread → Prop} {W : Loc → Prop} (ok : c.Valid) (code : Code c C)
    (hc : (P.env t).code = C) (safe : s.fault = false) (line : s.pc = c.pc)
    (args : ∀ i < 11, s.val (P.env t) (c.src i) = some (x i))
    (rest : ∀ z, Exit c x s z → Path P t R M N H z W) : Path P t R M N H s W := by
  obtain ⟨y,first,hy,pc,bytes,same⟩ := head (R := R) (M := M) (N := N) ok code hc safe line args
  refine Path.before first ?_
  cases e : c.cc with
  | none =>
    obtain ⟨z,second,done⟩ := tail (R := R) (M := M) (N := N) (s := s) ok code hc hy
      (pc.trans (by unfold Site.alu; rw [e]; rfl)) bytes (fun r hr _ => same r hr)
      (fun r hr => by rw [e] at hr; cases hr)
    exact Path.before second (rest z done)
  | some d =>
    have small := ok.cc d e
    have insn : (P.env t).code[y.pc]? = some (none,.havoc 1 d []) := by
      rw [hc,pc]
      exact code.clobber e
    refine Path.clobber hy insn fun v hv => ?_
    have ne : ∀ i < 11, ∀ j, c.byte i j ≠ d := fun i _ j => by
      unfold Site.byte
      omega
    obtain ⟨z,second,done⟩ := tail (R := R) (M := M) (N := N) (s := s) (x := x)
      (y := (y.set d v).adv) ok code hc hy
      ((congrArg (·+1) pc).trans (by unfold Site.alu; rw [e]; rfl))
      (fun i hi j hj => by
        simpa [TState.set,TState.adv,ne i hi j] using bytes i hi j hj)
      (fun r hr hne => by
        have : r ≠ d := fun h => hne (by rw [e,h])
        simpa [TState.set,TState.adv,this] using same r hr)
      (fun r hr => by
        rw [e] at hr
        cases hr
        exact ⟨v,hv,by simp [TState.set,TState.adv]⟩)
    exact Path.before second (rest z done)

/-- A site that leaves the carry register alone runs as an ordinary lane. -/
theorem lane (ok : c.Valid) (code : Code c C) (hc : (P.env t).code = C)
    (plain : c.cc = none) (safe : s.fault = false) (line : s.pc = c.pc)
    (args : ∀ i < 11, s.val (P.env t) (c.src i) = some (x i)) :
    ∃ z, Lane P t R M N s z blank ∧ Exit c x s z := by
  obtain ⟨y,first,hy,pc,bytes,same⟩ := head (R := R) (M := M) (N := N) ok code hc safe line args
  obtain ⟨z,second,done⟩ := tail (R := R) (M := M) (N := N) (s := s) ok code hc hy
    (pc.trans (by unfold Site.alu; rw [plain]; rfl)) bytes (fun r hr _ => same r hr)
    (fun r hr => by rw [plain] at hr; cases hr)
  exact ⟨z,first.before second,done⟩

/-! ## The registers read by the product in 32-bit limbs -/

theorem factor_eq (ha : x 5 < 2^64) (hb : x 6 < 2^64) : factor x = x 5*x 6 := by
  rw [factor,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]

theorem square_eq (hw : x 7 < 2^64) : square x = x 7*x 7 := by
  rw [square,Nat.mod_eq_of_lt hw]

/-- The low and the high register of a factor hold its 128-bit value. -/
theorem halves (v : ℕ) : v % 2^64+2^64*(v/2^64) = v := Nat.mod_add_div v (2^64)

theorem factor_lt (x : ℕ → ℕ) : factor x < 2^128 := by
  have h := Nat.mul_lt_mul'' (Nat.mod_lt (x 5) (show 0 < 2^64 by decide))
    (Nat.mod_lt (x 6) (show 0 < 2^64 by decide))
  exact h

theorem square_lt (x : ℕ → ℕ) : square x < 2^128 := by
  have h := Nat.mul_lt_mul'' (Nat.mod_lt (x 7) (show 0 < 2^64 by decide))
    (Nat.mod_lt (x 7) (show 0 < 2^64 by decide))
  exact h

/-- The registers that the product reads, relative to the frame register:
the frame address `p`, the halves `l h` of the numerator and the halves
`xl xh` and `yl yh` of the two factors of the denominator. The upper half of
each high register has its own register. -/
def limbs (p l h xl xh yl yh : UInt64) : File UInt64 :=
  [(0,p),(1,l),(2,h),(5,shrw 64 h 32),(8,xl),(9,xh),(10,shrw 64 xh 32),
   (12,yl),(13,yh),(14,shrw 64 yh 32)]

theorem mul_nat (v w : ℕ) : (u v*u w).toNat = v % 2^64*(w % 2^64) % 2^64 := by
  rw [UInt64.toNat_mul,UInt64.toNat_ofNat',UInt64.toNat_ofNat']

theorem hi_nat (v w : ℕ) : (hi64 (u v) (u w)).toNat = v % 2^64*(w % 2^64)/2^64 := by
  unfold hi64
  rw [show (u v).toNat = v % 2^64 from UInt64.toNat_ofNat',
    show (u w).toNat = w % 2^64 from UInt64.toNat_ofNat']
  exact toNat_ofNat_lt (mulHigh_lt (Nat.mod_lt v (show 0 < 2^64 by decide))
    (Nat.mod_lt w (show 0 < 2^64 by decide)))

/-- The exit state over 64-bit values, in the form that a straight-line
evaluation from the frame register starts from. -/
theorem Exit.reads (ok : c.Valid) (h : Exit c x s z) :
    Reads UInt64.toNat (c.out 0) z
      (limbs (u c.frame) (u (x 3)) (u (x 4)) (u (x 5)*u (x 6)) (hi64 (u (x 5)) (u (x 6)))
        (u (x 7)*u (x 7)) (hi64 (u (x 7)) (u (x 7)))) := by
  intro r v hv
  simp only [limbs,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at hv
  rcases hv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h.frame.trans (congrArg some (toNat_ofNat_lt ok.frame).symm)
  · exact h.numLow.trans (congrArg some (UInt64.toNat_ofNat').symm)
  · exact h.numHigh.trans (congrArg some (UInt64.toNat_ofNat').symm)
  · rw [Product.shr32_nat,UInt64.toNat_ofNat']
    exact h.numTop
  · rw [mul_nat]
    exact h.factorLow
  · rw [hi_nat]
    exact h.factorHigh
  · rw [Product.shr32_nat,hi_nat]
    exact h.factorTop
  · rw [mul_nat]
    exact h.squareLow
  · rw [hi_nat]
    exact h.squareHigh
  · rw [Product.shr32_nat,hi_nat]
    exact h.squareTop

/-- The two factors as 64-bit halves. -/
theorem factor_words (x : ℕ → ℕ) :
    (u (x 5)*u (x 6)).toNat+2^64*(hi64 (u (x 5)) (u (x 6))).toNat = factor x := by
  rw [mul_nat,hi_nat]
  exact halves _

theorem square_words (x : ℕ → ℕ) :
    (u (x 7)*u (x 7)).toNat+2^64*(hi64 (u (x 7)) (u (x 7))).toNat = square x := by
  rw [mul_nat,hi_nat]
  exact halves _

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Scalar.Arguments

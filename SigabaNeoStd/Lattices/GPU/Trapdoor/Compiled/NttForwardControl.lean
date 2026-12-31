import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttForwardControlSteps
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeNttForward
import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Ownership

/-!
# Control flow of one thread through the five passes of `ntt_forward_kernel`

The launch has `N = tile = 1024`, one block of 256 threads and radix 4. Thread `g`
arrives at instruction 294 after its four loads. The `while (remaining != 0)` loop
at 300..526 then runs five times with `log_stride = 8, 6, 4, 2, 0`.

| instructions | content |
| --- | --- |
| 294..299 | loop entry, `remaining = log_span = 10` |
| 300..316 | `bits`, `log_stride`, `local` and the choice of the barrier |
| 317, 319 | warp barrier before the passes 2 and 0, block barrier before 8, 6, 4 |
| 320..344 | dispatch on `bits` and the constants of `raw_ntt_blocked_pass` |
| 345..466 | the body of group `g` |
| 467..470 | `group += blockDim.x`, which leaves the group loop at once |
| 523..526 | `remaining -= bits`, `previous_local = local` |
| 527..532 | the final block barrier |

The theorems stop in front of each barrier and do not execute the body 345..466.
The registers of `fixed` and an arbitrary list `ρ` of registers below 246 survive.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Forward
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Transform

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {g p s pc : ℕ} {ρ : SymRegs} {a : Thread}

/-! ## Registers -/

/-- `tile`, the modulus, `log_tile`, the offset of the Shoup table, the thread
index, `blockDim.x` and the origin of the shared tile. -/
def fixed (g p : ℕ) : SymRegs :=
  [(8,1024),(20,u p),(29,10),(31,1536),(34,u g),(64,256),(88,1024)]

/-- The registers that every part of the loop preserves. -/
def kept (g p : ℕ) (ρ : SymRegs) : SymRegs := fixed g p ++ ρ

/-- `local` of the pass with `log_stride = s`. -/
def flag (s : ℕ) : UInt64 := if s < 6 then 1 else 0

/-- At the barrier in front of pass `s`: `groups = 256`, `log_span = s`,
`remaining = s + 2`, the span `s + 2` before the pass, `bits = 2` and `local`. -/
def passRegs (s g p : ℕ) : SymRegs :=
  (247,256)::(249,u s)::(250,u (s+2))::(251,u (s+2))::(256,2)::(259,flag s)::fixed g p

def atPass (s g p : ℕ) (ρ : SymRegs) : SymRegs := passRegs s g p ++ ρ

/-- At the loop head 300 in front of pass `s`: `previous_local`, `log_span` and
`remaining`. -/
def loopRegs (s g p : ℕ) : SymRegs :=
  (248,flag (s+2))::(249,u (s+2))::(250,u (s+2))::(247,256)::fixed g p

/-- At 345: the group, `log_stride`, the mask `stride - 1`, the strides of the
lanes 1, 2, 3 and the mask and twiddle shift of `log_half = 1` and `log_half = 0`. -/
def bodyRegs (s g p : ℕ) : SymRegs :=
  (286,u g)::(269,u s)::(272,u (2^s-1))::(274,u (1*2^s))::(276,u (2*2^s))::
    (278,u (3*2^s))::(280,u (2^(s+2)-1))::(281,u (10-(s+2)))::(284,u (2^(s+1)-1))::
    (285,u (10-(s+1)))::passRegs s g p

def atBody (s g p : ℕ) (ρ : SymRegs) : SymRegs := bodyRegs s g p ++ ρ

/-- At 467, after the four stores of the body. -/
def exitRegs (s g p : ℕ) : SymRegs := (286,u g)::passRegs s g p

def atExit (s g p : ℕ) (ρ : SymRegs) : SymRegs := exitRegs s g p ++ ρ

/-- The barrier in front of pass `s`: `__syncwarp` at 317 when this pass and the
previous one are local, `__syncthreads` at 319 otherwise. -/
def gate (s : ℕ) : ℕ := if s < 4 then 317 else 319

/-- The instruction after that barrier. -/
def resume (s : ℕ) : ℕ := if s < 4 then 318 else 320

theorem gate_local (hs : Ownership.Pass s) :
    gate s = 317 ↔ Ownership.Local s ∧ Ownership.Local (s+2) := by
  unfold gate Ownership.Local
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> simp

theorem flag_local (s : ℕ) (hs : Ownership.Pass s) : flag s = 1 ↔ Ownership.Local s := by
  unfold flag Ownership.Local
  rcases hs with rfl | rfl | rfl | rfl | rfl <;> simp

/-- The masks and shifts are those of `Transform.Ownership`. -/
theorem bodyRegs_eq (s g p : ℕ) :
    bodyRegs s g p =
      (286,u g)::(269,u s)::(272,u (Ownership.stride s-1))::(274,u (1*Ownership.stride s))::
        (276,u (2*Ownership.stride s))::(278,u (3*Ownership.stride s))::
        (280,u ((1 <<< Ownership.logLength s 1)-1))::(281,u (10-Ownership.logLength s 1))::
        (284,u ((1 <<< Ownership.logLength s 0)-1))::(285,u (10-Ownership.logLength s 0))::
        passRegs s g p := by
  simp only [bodyRegs,Ownership.stride_eq,Ownership.logLength,Nat.one_shiftLeft]
  rw [show 1+1+s = s+2 by omega,show 0+1+s = s+1 by omega]

/-! ## Comparisons on the thread index -/

/-- 325: `group >= groups` fails. -/
theorem notBelow (hg : g < 256) :
    (if (256 : UInt64).toNat % 2^32 ≤ (u g).toNat % 2^32 then (1 : UInt64) else 0) = 0 := by
  have e : (256 : UInt64).toNat % 2^32 = 256 := rfl
  rw [e,toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  exact ite_eq_right (by omega)

/-- 467..468: `group + blockDim.x < groups` fails. -/
theorem wrapped (hg : g < 256) :
    (if (low32 (u g + 256)).toNat % 2^32 < (256 : UInt64).toNat % 2^32
      then (1 : UInt64) else 0) = 0 := by
  have e : (256 : UInt64).toNat % 2^32 = 256 := rfl
  have sum : low32 (u g + 256) = u (g+256) := by
    change low32 (u g + u 256) = _
    rw [← UInt64.ofNat_add,low32_ofNat (by omega)]
  rw [sum,e,toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  exact ite_eq_right (by omega)

/-! ## The loop head -/

section paths

variable (hc : (P.env t).code = ntt_forward_kernel.body) (hw : (P.env t).window = 0)
  (hρ : ∀ x ∈ ρ, x.1 < 246)

local macro "head_block " s:num : tactic =>
  `(tactic| exact
    (Go.alu hc hw 15 (pc := 300) (loopRegs $s g p) ((264,0)::passRegs $s g p) hρ rfl rfl rfl
      (by live)).seq
    ((Go.fall hc (pc := 315) rfl rfl).seq ((Go.skip hc (pc := 316) rfl).seq
      (Go.drop ((264,0)::passRegs $s g p) (passRegs $s g p) hρ rfl (by live)))))

local macro "head_warp " s:num : tactic =>
  `(tactic| exact
    (Go.alu hc hw 15 (pc := 300) (loopRegs $s g p) ((264,1)::passRegs $s g p) hρ rfl rfl rfl
      (by live)).seq
    ((Go.taken hc (pc := 315) (v := 1) rfl rfl (by decide)).seq
      (Go.drop ((264,1)::passRegs $s g p) (passRegs $s g p) hρ rfl (by live))))

include hc hw hρ in
/-- 300..316: from the loop head to the barrier of pass `s`. -/
theorem head (hs : Ownership.Pass s) :
    Go P t R M N 300 (loopRegs s g p ++ ρ) (gate s) (atPass s g p ρ) := by
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · head_warp 0
  · head_warp 2
  · head_block 4
  · head_block 6
  · head_block 8

include hc hw hρ in
/-- 294..316: loop entry and the head of the first pass. -/
theorem arrive : Go P t R M N 294 (kept g p ρ) 319 (atPass 8 g p ρ) :=
  (Go.alu hc hw 1 (pc := 294) (fixed g p) ((246,0)::fixed g p) hρ rfl rfl rfl (by live)).seq
    ((Go.fall hc (pc := 295) rfl rfl).seq
      ((Go.alu hc hw 4 (pc := 296) ((246,0)::fixed g p) (loopRegs 8 g p) hρ rfl rfl rfl
        (by live)).seq (head hc hw hρ (.inr (.inr (.inr (.inr rfl)))))))

/-! ## From a barrier to the body -/

local macro "pass_start " s:num h:ident : tactic =>
  `(tactic| exact
    (Go.alu hc hw 2 (pc := 320) (passRegs $s g p) ((266,0)::(265,2)::passRegs $s g p) hρ
      rfl rfl rfl (by live)).seq
    ((Go.fall hc (pc := 322) rfl rfl).seq
    ((Go.alu hc hw 1 (pc := 323) ((266,0)::(265,2)::passRegs $s g p)
      ((267,0)::passRegs $s g p) hρ rfl rfl rfl (by live)).seq
    ((Go.fall hc (pc := 324) rfl rfl).seq
    ((Go.alu hc hw 2 (pc := 325) ((267,0)::passRegs $s g p)
      ((268,0)::(269,u $s)::passRegs $s g p) hρ rfl rfl rfl
      ⟨congrArg some (notBelow $h),by live⟩).seq
    ((Go.fall hc (pc := 327) rfl rfl).seq
    (Go.alu hc hw 17 (pc := 328) ((268,0)::(269,u $s)::passRegs $s g p) (bodyRegs $s g p) hρ
      rfl rfl rfl (by live))))))))

include hc hw hρ in
/-- 320..344: `bits = 2`, the thread owns a group, and the constants of the pass. -/
theorem start (hs : Ownership.Pass s) (hg : g < 256) :
    Go P t R M N 320 (atPass s g p ρ) 345 (atBody s g p ρ) := by
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · pass_start 0 hg
  · pass_start 2 hg
  · pass_start 4 hg
  · pass_start 6 hg
  · pass_start 8 hg

include hc hw hρ in
/-- From the instruction after the barrier of pass `s` to its body. -/
theorem enter (hs : Ownership.Pass s) (hg : g < 256) :
    Go P t R M N (resume s) (atPass s g p ρ) 345 (atBody s g p ρ) := by
  have run := start (R := R) (M := M) (N := N) (p := p) hc hw hρ hs hg
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact (Go.skip hc (pc := 318) rfl).seq run
  · exact (Go.skip hc (pc := 318) rfl).seq run
  · exact run
  · exact run
  · exact run

/-! ## From the body to the next barrier -/

include hc hw hρ in
/-- 467..470: the group loop ends after one group. -/
theorem leave (hg : g < 256) :
    Go P t R M N 467 (atExit s g p ρ) 523 (((405,0)::passRegs s g p) ++ ρ) :=
  (Go.alu hc hw 2 (pc := 467) (exitRegs s g p) ((405,0)::passRegs s g p) hρ rfl rfl rfl
    ⟨congrArg some (wrapped hg),by live⟩).seq
    ((Go.fall hc (pc := 469) rfl rfl).seq (Go.skip hc (pc := 470) rfl))

local macro "loop_back " s:num n:num : tactic =>
  `(tactic| exact
    (Go.alu hc hw 3 (pc := 523) ((405,0)::passRegs $s g p) ((453,1)::loopRegs $n g p) hρ
      rfl rfl rfl (by live)).seq
    ((Go.taken hc (pc := 526) (v := 1) rfl rfl (by decide)).seq
      (Go.drop ((453,1)::loopRegs $n g p) (loopRegs $n g p) hρ rfl (by live))))

include hc hw hρ in
/-- 523..526: the loop continues with `log_span = s`. -/
theorem again (hs : Ownership.Pass s) (h0 : s ≠ 0) :
    Go P t R M N 523 (((405,0)::passRegs s g p) ++ ρ) 300 (loopRegs (s-2) g p ++ ρ) := by
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl h0
  · loop_back 2 0
  · loop_back 4 2
  · loop_back 6 4
  · loop_back 8 6

include hc hw hρ in
/-- 467..316: from the end of pass `s` to the barrier of pass `s - 2`. -/
theorem next (hs : Ownership.Pass s) (h0 : s ≠ 0) (hg : g < 256) :
    Go P t R M N 467 (atExit s g p ρ) (gate (s-2)) (atPass (s-2) g p ρ) := by
  have pass : Ownership.Pass (s-2) := by
    unfold Ownership.Pass at hs ⊢
    omega
  exact (leave hc hw hρ hg).seq ((again hc hw hρ hs h0).seq (head hc hw hρ pass))

include hc hw hρ in
/-- 467..531: from the end of the last pass to the final block barrier. -/
theorem last (hg : g < 256) : Go P t R M N 467 (atExit 0 g p ρ) 532 (kept g p ρ) :=
  (leave hc hw hρ hg).seq
    ((Go.alu hc hw 3 (pc := 523) ((405,0)::passRegs 0 g p) ((453,0)::fixed g p) hρ
      rfl rfl rfl (by live)).seq
    ((Go.fall hc (pc := 526) rfl rfl).seq
    ((Go.alu hc hw 1 (pc := 527) ((453,0)::fixed g p) ((454,0)::fixed g p) hρ rfl rfl rfl
      (by live)).seq
    ((Go.fall hc (pc := 528) rfl rfl).seq ((Go.skip hc (pc := 529) rfl).seq
      (Go.drop ((454,0)::fixed g p) (fixed g p) hρ rfl (by live)))))))

/-! ## Statements on lanes -/

include hc hw hρ in
/-- A thread that has loaded its four words reaches the first block barrier. -/
theorem firstBarrier (ha : Abs a 294 (kept g p ρ)) :
    ∃ z, Lane P t R M N a z blank ∧ Abs z 319 (atPass 8 g p ρ) :=
  arrive hc hw hρ a ha

include hc hw hρ in
/-- After the barrier of pass `s` the thread reaches the addressing of its group
with the shifts and masks of that pass. -/
theorem enterPass (hs : Ownership.Pass s) (hg : g < 256)
    (ha : Abs a (resume s) (atPass s g p ρ)) :
    ∃ z, Lane P t R M N a z blank ∧ Abs z 345 (atBody s g p ρ) :=
  enter hc hw hρ hs hg a ha

include hc hw hρ in
/-- After the stores of pass `s` the thread reaches the barrier of the next pass. -/
theorem nextBarrier (hs : Ownership.Pass s) (h0 : s ≠ 0) (hg : g < 256)
    (ha : Abs a 467 (atExit s g p ρ)) :
    ∃ z, Lane P t R M N a z blank ∧ Abs z (gate (s-2)) (atPass (s-2) g p ρ) :=
  next hc hw hρ hs h0 hg a ha

include hc hw hρ in
/-- After the stores of the last pass the thread reaches the final block barrier. -/
theorem finalBarrier (hg : g < 256) (ha : Abs a 467 (atExit 0 g p ρ)) :
    ∃ z, Lane P t R M N a z blank ∧ Abs z 532 (kept g p ρ) :=
  last hc hw hρ hg a ha

end paths

/-! ## The registers of the body at its end -/

/-- The body 345..466 writes registers from 287 on. Whatever it leaves in them,
the registers of `atExit` are those of `atBody`. -/
theorem exitOf (hρ : ∀ x ∈ ρ, x.1 < 246) (W : SymRegs) (hW : ∀ x ∈ W, 287 ≤ x.1)
    (ha : Abs a pc (W ++ atBody s g p ρ)) : Abs a pc (atExit s g p ρ) := by
  refine ha.sub fun r v h => ?_
  have small : ∀ x ∈ exitRegs s g p, x.1 < 287 := fun x hx =>
    of_decide_eq_true (List.all_eq_true.mp
      (rfl : (exitRegs s g p).all (fun x => decide (x.1 < 287)) = true) x hx)
  have hr : r < 287 := look_lt (ρ := atExit s g p ρ) (fun x hx => by
    rcases List.mem_append.mp hx with h | h
    · exact small x h
    · exact (hρ x h).trans (by decide)) h
  have none : look W r = none := by
    cases hl : look W r with
    | none => rfl
    | some w =>
      have := look_ge hW hl
      omega
  rw [look_append_none none]
  exact keep hρ (X := bodyRegs s g p) (Y := exitRegs s g p) rfl (by live) r v h

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Forward

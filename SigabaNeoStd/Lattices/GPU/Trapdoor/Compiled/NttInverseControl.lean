import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeNttInverse
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WordSteps
import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Ownership

/-!
# Control flow of the decoded inverse transform kernel up to its first barrier

`ntt_inverse_kernel` is launched with `N = tile = 1024`, one block of 256 threads
and radix 4. After the staging loop, instruction 170 enters the `while (remaining
!= 0)` loop of the source. The loop head 176..185 chooses the barrier before a
pass: `barWarp` at 186 when both the previous and the next pass are local, and
`bar` at 188 otherwise. For the five passes `log_stride = 0, 2, 4, 6, 8` this is
188, 186, 186, 188, 188, as in `Ownership.schedule_inverse`.

This file fixes the registers a thread carries around the loop, gives the
single-instruction rules that keep an arbitrary register tail below 145, and
proves the loop head and the path from 170 to the first barrier. No barrier and
no butterfly instruction is executed here.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Inverse
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Transform

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {a : Thread} {pc : ℕ} {ρ σ κ : SymRegs} {s g p : ℕ}

/-! ## Registers -/

/-- The launch registers of thread `g` with modulus `p`: `r8 = N`, `r21 = p`,
`r30 = log_tile`, `r32` the Shoup table slot, `r35 = threadIdx.x`,
`r65 = blockDim.x` and `r91` the shared origin, above an arbitrary tail. -/
def kept (g p : ℕ) (ρ : SymRegs) : SymRegs :=
  (8,u 1024)::(21,u p)::(30,u 10)::(32,u 1536)::(35,u g)::(65,u 256)::(91,u 1024)::ρ

/-- `previous_local` of the source in `r148` before the pass of `log_stride = s`. -/
def flag (s : ℕ) : UInt64 := if 2 ≤ s ∧ s ≤ 6 then 1 else 0

/-- `log_stride < 6`, the test at instructions 177 and 395. -/
def below6 (s : ℕ) : UInt64 := if s < 6 then 1 else 0

/-- The barrier before the pass is a warp barrier. -/
def warp (s : ℕ) : UInt64 := if s = 2 ∨ s = 4 then 1 else 0

/-- The loop registers before the pass of `log_stride = s`: `r146 = tile / 4`,
`r147 = log_stride`, `r148 = previous_local` and `r149 = remaining`. -/
def control (s g p : ℕ) (ρ : SymRegs) : SymRegs :=
  (146,u 256)::(147,u s)::(148,flag s)::(149,u (10-s))::kept g p ρ

/-- The barrier instruction before the pass of `log_stride = s`. -/
def barrier (s : ℕ) : ℕ := if s = 2 ∨ s = 4 then 186 else 188

/-- The instruction a thread resumes at after that barrier. -/
def resume (s : ℕ) : ℕ := if s = 2 ∨ s = 4 then 187 else 189

/-- The decoded kernel runs in the thread, with an empty shared window offset. -/
structure Loaded (P : Machine T) (t : T) : Prop where
  code : (P.env t).code = ntt_inverse_kernel.body
  window : (P.env t).window = 0

/-! ## Reaching a line without memory access -/

/-- From `a` the thread reaches line `pc` with registers `ρ` and no store. -/
def Reached (P : Machine T) (t : T) (R : WriteSet) (M N : Mem) (a : Thread) (pc : ℕ)
    (ρ : SymRegs) : Prop :=
  ∃ z, Lane P t R M N a z blank ∧ Abs z pc ρ

theorem Reached.start (h : Abs a pc ρ) : Reached P t R M N a pc ρ := ⟨a,.nil a,h⟩

theorem Reached.bind {pc' : ℕ} {ρ' : SymRegs} (h : Reached P t R M N a pc ρ)
    (k : ∀ b, Abs b pc ρ → ∃ z, Lane P t R M N b z blank ∧ Abs z pc' ρ') :
    Reached P t R M N a pc' ρ' := by
  obtain ⟨b,l,hb⟩ := h
  obtain ⟨z,m,hz⟩ := k b hb
  exact ⟨z,l.before m,hz⟩

/-- An instruction that `Block.eval` evaluates. -/
theorem Reached.run {o : AluOp} {dst : Reg} {args : List (Src Reg)}
    (h : Reached P t R M N a pc ρ) (hk : Loaded P t) (v : UInt64)
    (hi : ntt_inverse_kernel.body[pc]? = some (none,.alu o dst args))
    (hv : (sources ρ args).bind (eval o) = some v) :
    Reached P t R M N a (pc+1) ((dst,v)::ρ) :=
  h.bind fun b hb => by
    obtain ⟨xs,hs,ho⟩ := Option.bind_eq_some_iff.mp hv
    obtain ⟨val,unspec,arity⟩ := eval_ok ho
    obtain ⟨vals,len⟩ := sources_ok hb hk.window hs
    exact aluStep hb hk.code hi (len.trans arity) _ vals unspec v val

/-- Any other integer instruction, by the PTX transition itself. -/
theorem Reached.op {o : AluOp} {dst : Reg} {args : List (Src Reg)}
    (h : Reached P t R M N a pc ρ) (hk : Loaded P t) (xs : List UInt64) (v : UInt64)
    (hi : ntt_inverse_kernel.body[pc]? = some (none,.alu o dst args))
    (hs : sources ρ args = some xs) (ha : xs.length = o.arity)
    (hu : o.unspec (xs.map UInt64.toNat) = none)
    (he : o.apply (xs.map UInt64.toNat) = v.toNat) :
    Reached P t R M N a (pc+1) ((dst,v)::ρ) :=
  h.bind fun b hb => by
    obtain ⟨vals,len⟩ := sources_ok hb hk.window hs
    exact aluStep hb hk.code hi (len.trans ha) _ vals hu v he

theorem Reached.taken {dest r : ℕ} (h : Reached P t R M N a pc ρ) (hk : Loaded P t)
    (v : UInt64) (hi : ntt_inverse_kernel.body[pc]? = some (some (r,true),.bra dest))
    (hr : look ρ r = some v) (hv : v ≠ 0) : Reached P t R M N a dest ρ :=
  h.bind fun _ hb => Block.taken hb hk.code hi hr hv

theorem Reached.fall {dest r : ℕ} (h : Reached P t R M N a pc ρ) (hk : Loaded P t)
    (hi : ntt_inverse_kernel.body[pc]? = some (some (r,true),.bra dest))
    (hr : look ρ r = some 0) : Reached P t R M N a (pc+1) ρ :=
  h.bind fun _ hb => Block.fall hb hk.code hi hr

theorem Reached.jump {dest : ℕ} (h : Reached P t R M N a pc ρ) (hk : Loaded P t)
    (hi : ntt_inverse_kernel.body[pc]? = some (none,.bra dest)) :
    Reached P t R M N a dest ρ :=
  h.bind fun _ hb => Block.branch hb hk.code hi rfl

/-! ## The untouched registers below 145 -/

/-- Registers below 145 of `κ` are still held by `σ`. Instructions 170 to 409
write only registers from 145 on. -/
def Frame (σ κ : SymRegs) : Prop := ∀ r v, r < 145 → look κ r = some v → look σ r = some v

theorem Frame.nil (κ : SymRegs) : Frame κ κ := fun _ _ _ h => h

theorem Frame.cons {d : ℕ} {w : UInt64} (hd : 145 ≤ d) (h : Frame σ κ) :
    Frame ((d,w)::σ) κ := by
  intro r v hr k
  have ne : Nat.beq d r = false := by
    cases e : Nat.beq d r
    · rfl
    · have := Nat.eq_of_beq_eq_true e
      omega
  rw [look,ne]
  exact h r v hr k

theorem look_lt {b : ℕ} : ∀ {ρ : SymRegs}, below b ρ = true →
    ∀ {r : ℕ} {v : UInt64}, look ρ r = some v → r < b
  | [], _, _, _, h => by cases h
  | (c,x) :: rest, hb, r, v, h => by
    simp only [below,List.all_cons,Bool.and_eq_true] at hb
    unfold look at h
    cases e : Nat.beq c r <;> rw [e] at h
    · exact look_lt (ρ := rest) hb.2 h
    · obtain rfl := Nat.eq_of_beq_eq_true e
      exact Nat.le_of_ble_eq_true hb.1

/-- The launch registers and the tail all lie below 145. -/
theorem kept_lt (hρ : below 145 ρ = true) (r : ℕ) (v : UInt64)
    (h : look (kept g p ρ) r = some v) : r < 145 := by
  refine look_lt (b := 145) (ρ := kept g p ρ) ?_ h
  simp only [kept,below,List.all_cons,Bool.and_eq_true]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,hρ⟩

/-- Keep the listed live registers and every register of the frame. -/
theorem Reached.prune (h : Reached P t R M N a pc σ) (live : SymRegs) (hl : Live σ live)
    (hf : Frame σ κ) (hκ : ∀ r v, look κ r = some v → r < 145) :
    Reached P t R M N a pc (live ++ κ) := by
  obtain ⟨z,l,hz⟩ := h
  refine ⟨z,l,hz.sub ?_⟩
  induction live with
  | nil => exact fun r v k => hf r v (hκ r v k) k
  | cons c rest ih =>
    obtain ⟨b,x⟩ := c
    intro r v k
    change look ((b,x)::(rest ++ κ)) r = some v at k
    unfold look at k
    cases e : Nat.beq b r <;> rw [e] at k
    · exact ih hl.2 r v k
    · obtain rfl := Nat.eq_of_beq_eq_true e
      cases k
      exact hl.1

/-- Discharge `Frame` for registers pushed by instructions 170 to 409. -/
macro "ntt_frame" : tactic =>
  `(tactic| repeat (first | exact Frame.nil _ | refine Frame.cons (by decide) ?_))

/-- Close a register value that is a closed word for each of the five passes. -/
macro "ntt_pass" h:ident : tactic =>
  `(tactic| (rcases $h:ident with e | e | e | e | e <;> subst e <;> rfl))

/-! ## The loop head -/

/-- Instructions 176..185: from the loop head to the barrier before the pass. -/
theorem head (hk : Loaded P t) (hρ : below 145 ρ = true) (hs : Ownership.Pass s)
    (h : Reached P t R M N a 176 (control s g p ρ)) :
    Reached P t R M N a (barrier s) (control s g p ρ) := by
  have h := h.run hk 1 rfl (by ntt_pass hs)
  have h := h.run hk (below6 s) rfl (by ntt_pass hs)
  have h := h.run hk (below6 s) rfl (by ntt_pass hs)
  have h := h.op hk [flag s,u 255] (flag s) rfl rfl rfl (by ntt_pass hs) (by ntt_pass hs)
  have h := h.op hk [flag s,u 0] (flag s) rfl rfl rfl (by ntt_pass hs) (by ntt_pass hs)
  have h := h.run hk (warp s) rfl (by ntt_pass hs)
  have h := h.run hk 0 rfl rfl
  have h := h.run hk (warp s) rfl (by ntt_pass hs)
  by_cases w : s = 2 ∨ s = 4
  · have h := h.taken hk (warp s) rfl rfl (by rw [warp,ite_eq_left w]; decide)
    rw [barrier,ite_eq_left w]
    exact h.prune (κ := kept g p ρ) [(146,u 256),(147,u s),(148,flag s),(149,u (10-s))]
      ⟨rfl,rfl,rfl,rfl,trivial⟩ (by ntt_frame) (kept_lt hρ)
  · have h := h.fall hk rfl (congrArg some (ite_eq_right w))
    have h := h.jump hk rfl
    rw [barrier,ite_eq_right w]
    exact h.prune (κ := kept g p ρ) [(146,u 256),(147,u s),(148,flag s),(149,u (10-s))]
      ⟨rfl,rfl,rfl,rfl,trivial⟩ (by ntt_frame) (kept_lt hρ)

/-! ## From the end of staging to the first barrier -/

/-- Instructions 170..185 with `log_tile = 10`: the thread initializes the loop
registers and stops at the block barrier 188 before the pass of stride 1. -/
theorem start (hk : Loaded P t) (hρ : below 145 ρ = true) (h : Abs a 170 (kept g p ρ)) :
    ∃ z, Lane P t R M N a z blank ∧ Abs z 188 (control 0 g p ρ) := by
  have h : Reached P t R M N a 170 (kept g p ρ) := .start h
  have h := h.run hk 0 rfl rfl
  have h := h.fall hk rfl rfl
  have h := h.run hk (u 256) rfl rfl
  have h := h.run hk (u 0) rfl rfl
  have h := h.run hk (flag 0) rfl rfl
  have h := h.run hk (u (10-0)) rfl rfl
  have h := h.prune (κ := kept g p ρ) [(146,u 256),(147,u 0),(148,flag 0),(149,u (10-0))]
    ⟨rfl,rfl,rfl,rfl,trivial⟩ (by ntt_frame) (kept_lt hρ)
  exact head hk hρ (.inl rfl) h

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Inverse

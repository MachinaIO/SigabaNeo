import PE.ExpLUT.Impl.RedBPRunComponent

/-!
# The running time of the `BPRun` machine

Counts of the phases of `BPRunTM.prog` on the canonical store: the setup (`unaryB` three times,
the fills and the repetition of the zero outputs, the residue `S mod 2^b`), the empty rounds
`pads`, the `T` steps of `b 2^b` table bits each, and the outputs. Every phase sweeps all words,
so a phase of `r` rounds costs `Θ(r B)` for the bound `B` on the words.
-/

namespace AdvancedCryptography.ExpLUT.Red

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.ExpLUTWords SigabaNeo.ComponentMachines.ExpLUTRed SigabaNeo.ComponentMachines.ExpLUTArith
open AdvancedCryptography.ExpLUT.Arch

namespace BPRunTM

theorem pres {p : Tape.Prog 31} (hc : p.CoinFree) {t : Fin 31} (hp : p.preservesB t = true)
    (s : Tape.Store 31) : run p s t = s t :=
  run_eq_of_preserves p hc (preserves_of_preservesB hp) s

theorem cnt_seq' (M : ℕ) (p q : Tape.Prog 31) (s : Tape.Store 31) :
    cnt M (.seq p q) s = cnt M p s + cnt M q (run p s) := rfl

/-! ### One step -/

/-- The bound on the steps of one step of the program. -/
def R (M b N : ℕ) : ℕ :=
  cntU M (repS hornerStep 7) + cntU M ucomp +
    ((2 * M + 3) + (2 + b * (2 * M + 4 + cntU M oU))) +
    ((2 * M + 3) + (2 + N * (2 * M + 4 + cntU M scanBit))) +
    ((2 * M + 3) + (2 + b * (2 * M + 4 + cntU M oZ))) + (2 * M + 3)

theorem cnt_stepBody (M : ℕ) (s : Tape.Store 31) {b N : ℕ} (h17 : (s 17).length = b)
    (h21 : (s 21).length = N) : cnt M stepBody s ≤ R M b N := by
  simp only [stepBody, seqs, R]
  set H := repS hornerStep 7
  set L1 : Tape.Prog 31 := .seq (Pm (.copy 25 17)) (.loop 25 oU)
  set L2 : Tape.Prog 31 := .seq (Pm (.copy 25 21)) (.loop 25 scanBit)
  set L3 : Tape.Prog 31 := .seq (Pm (.copy 25 17)) (.loop 25 oZ)
  rw [cnt_seq' M H, cnt_seq' M ucomp, cnt_seq' M L1, cnt_seq' M L2, cnt_seq' M L3]
  have e1 := cnt_le_cntU M H rfl s
  set s1 := run H s
  have e2 := cnt_le_cntU M ucomp rfl s1
  set s2 := run ucomp s1
  have t2 : (s2 17).length = b := by
    show (run ucomp (run H s) 17).length = b
    rw [pres (p := ucomp) rfl rfl, pres (p := H) rfl rfl, h17]
  have u2 : (s2 21).length = N := by
    show (run ucomp (run H s) 21).length = N
    rw [pres (p := ucomp) rfl rfl, pres (p := H) rfl rfl, h21]
  have e3 : cnt M L1 s2 ≤ _ := cnt_copyLoop M 25 17 oU rfl s2
  rw [t2] at e3
  set s3 := run L1 s2
  have u3 : (s3 21).length = N := by show (run L1 s2 21).length = N; rw [pres (p := L1) rfl rfl, u2]
  have t3 : (s3 17).length = b := by show (run L1 s2 17).length = b; rw [pres (p := L1) rfl rfl, t2]
  have e4 : cnt M L2 s3 ≤ _ := cnt_copyLoop M 25 21 scanBit rfl s3
  rw [u3] at e4
  set s4 := run L2 s3
  have t4 : (s4 17).length = b := by show (run L2 s3 17).length = b; rw [pres (p := L2) rfl rfl, t3]
  have e5 : cnt M L3 s4 ≤ _ := cnt_copyLoop M 25 17 oZ rfl s4
  rw [t4] at e5
  have e6 : cnt M (Pm (.clear 11)) (run L3 s4) = 2 * M + 3 := by simp [cnt, Prim.pad]
  omega

/-- The steps of the `T` steps. -/
theorem cnt_steps (M : ℕ) (s : Tape.Store 31) {b N : ℕ} (h17 : (s 17).length = b)
    (h21 : (s 21).length = N) :
    cnt M steps s ≤ (2 * M + 3) + (2 + (s 20).length * (2 * M + 4 + R M b N)) := by
  have h := cnt_loop_le M 24 stepBody (run (Pm (.copy 24 20)) s) (R := R M b N) fun j _ => by
    apply cnt_stepBody
    · rw [tailAt, Function.update_of_ne (by decide),
        roundStep_iter_preserves 24 17 stepBody rfl (preserves_of_preservesB rfl) (by decide)]
      simpa using h17
    · rw [tailAt, Function.update_of_ne (by decide),
        roundStep_iter_preserves 24 21 stepBody rfl (preserves_of_preservesB rfl) (by decide)]
      simpa using h21
  have e : run (Pm (.copy 24 20)) s 24 = s 20 := by simp
  rw [e] at h
  have hp : cnt M (Pm (.copy 24 20)) s = 2 * M + 3 := by simp [cnt, Prim.pad]
  show cnt M (Pm (.copy 24 20)) s + cnt M (.loop 24 stepBody) (run (Pm (.copy 24 20)) s) ≤ _
  omega

theorem cntU_R (M b N : ℕ) : R M b N ≤ (b + N + 1) * (300 * M + 900) := by
  simp only [R, cntU, cntU_repS, hornerStep, ucomp, oU, oZ, scanBit, seqs, condPush, condCarry,
    push, sin, Prim.pad, max_self, Nat.add_zero]
  nlinarith

/-! ### The setup -/

section Setup

variable (a0 a1 a2 a3 TB XB : List Bool) (b T : ℕ)

/-- `b` followed by `0^b`. -/
abbrev pw : List Bool := a1 ++ Z b

def L1 : List (List Bool) := LS a0 a1 a2 a3 TB XB [] [] [] [] [] [] [] [] [] [] [] [] [] [] a1
def L2 : List (List Bool) := LS a0 a1 a2 a3 TB XB [] [] [] [] [] (U b) [] [] [] [] [] [] [] [] a1
def L3 : List (List Bool) :=
  LS a0 a1 a2 a3 TB XB [] [] [] [] [] (U b) [] [] (U T) [] [] [] [] [] a1
def L4 : List (List Bool) :=
  LS a0 a1 a2 a3 TB XB [] [] [] [] [] (U b) [] [] (U T) [] [] [] [] [] (pw a1 b)
def L5 : List (List Bool) :=
  LS a0 a1 a2 a3 TB XB [] [] [] [] [] (U b) [] [] (U T) (U (bitsVal (pw a1 b))) [] [] [] []
    (pw a1 b)
def L6 : List (List Bool) :=
  LS a0 a1 a2 a3 TB XB (Z b) (Z b) (Z b) (Z b) (O b) (U b) (Z b) (O b) (U T)
    (U (bitsVal (pw a1 b))) [] [] (U T) [] (pw a1 b)
def L7 : List (List Bool) :=
  LS a0 a1 a2 a3 TB XB (Z b) (Z b) (Z b) (Z b) (O b) (U b) (Z b) (O b) (U T)
    (U (bitsVal (pw a1 b))) (Z (T * b)) [] [] [] (pw a1 b)
def L8 : List (List Bool) :=
  LS a0 a1 a2 a3 TB XB (Z b) (Z b) (Z b) (Z b) (O b) (U b) (Z b) (O b) (U T)
    (U (bitsVal (pw a1 b))) (Z (T * b)) (Z (T * b) ++ Z b) [] [] (pw a1 b)
def L9 : List (List Bool) :=
  LS a0 a1 a2 a3 TB XB ((Z b ++ a0).drop a0.length) (Z b) (Z b) (Z b) (O b) (U b) (Z b) (O b)
    (U T) (U (bitsVal (pw a1 b))) (Z (T * b)) (Z (T * b) ++ Z b) [] [] (pw a1 b)

variable {a1 a2 b T}

theorem r1 : run pre (ofList (l0 a0 a1 a2 a3 TB XB) : Tape.Store 31) =
    ofList (L1 a0 a1 a2 a3 TB XB) := run_pre _ _ _ _ _ _
theorem r2 (hb : bitsVal a1 = b) :
    run una1 (ofList (L1 a0 a1 a2 a3 TB XB)) = ofList (L2 a0 a1 a2 a3 TB XB b) := by
  rw [L1, run_una1, hb]; rfl
theorem r3 (hT : bitsVal a2 = T) :
    run una2 (ofList (L2 a0 a1 a2 a3 TB XB b)) = ofList (L3 a0 a1 a2 a3 TB XB b T) := by
  rw [L2, run_una2, hT]; rfl
theorem r4 : run wid (ofList (L3 a0 a1 a2 a3 TB XB b T)) = ofList (L4 a0 a1 a2 a3 TB XB b T) := by
  rw [L3, run_wid]; simp only [List.length_replicate]; rfl
theorem r5 : run una3 (ofList (L4 a0 a1 a2 a3 TB XB b T)) = ofList (L5 a0 a1 a2 a3 TB XB b T) := by
  rw [L4, run_una3]; rfl
theorem r6 : run regs (ofList (L5 a0 a1 a2 a3 TB XB b T)) = ofList (L6 a0 a1 a2 a3 TB XB b T) := by
  rw [L5, run_regs]; simp only [List.length_replicate]; rfl
theorem r7 : run rep1 (ofList (L6 a0 a1 a2 a3 TB XB b T)) = ofList (L7 a0 a1 a2 a3 TB XB b T) := by
  rw [L6, run_rep1]; simp only [List.length_replicate]; rfl
theorem r8 : run zoP (ofList (L7 a0 a1 a2 a3 TB XB b T)) = ofList (L8 a0 a1 a2 a3 TB XB b T) := by
  rw [L7, run_zoP]; simp only [List.length_replicate]; rfl
theorem r9 : run sbP (ofList (L8 a0 a1 a2 a3 TB XB b T)) = ofList (L9 a0 a1 a2 a3 TB XB b T) := by
  rw [L8, run_sbP]; rfl
theorem r10 : run pads (ofList (L9 a0 a1 a2 a3 TB XB b T)) = ofList (L9 a0 a1 a2 a3 TB XB b T) := by
  rw [L9, run_pads]

theorem L9_eq : (ofList (L9 a0 a1 a2 a3 TB XB b T) : Tape.Store 31) =
    ofList (Gl (c0 a0 a1 a2 a3 TB XB b T) (m0 TB XB b T) [] []) := rfl

theorem exactTime_split (hb : bitsVal a1 = b) (hT : bitsVal a2 = T) :
    exactTime prog (ofList (l0 a0 a1 a2 a3 TB XB) : Tape.Store 31) =
      exactTime pre (ofList (l0 a0 a1 a2 a3 TB XB)) +
      (exactTime una1 (ofList (L1 a0 a1 a2 a3 TB XB)) +
      (exactTime una2 (ofList (L2 a0 a1 a2 a3 TB XB b)) +
      (exactTime wid (ofList (L3 a0 a1 a2 a3 TB XB b T)) +
      (exactTime una3 (ofList (L4 a0 a1 a2 a3 TB XB b T)) +
      (exactTime regs (ofList (L5 a0 a1 a2 a3 TB XB b T)) +
      (exactTime rep1 (ofList (L6 a0 a1 a2 a3 TB XB b T)) +
      (exactTime zoP (ofList (L7 a0 a1 a2 a3 TB XB b T)) +
      exactTime sbP (ofList (L8 a0 a1 a2 a3 TB XB b T))))))))) +
      (exactTime pads (ofList (L9 a0 a1 a2 a3 TB XB b T)) +
        exactTime steps (ofList (L9 a0 a1 a2 a3 TB XB b T))) +
      exactTime outP (run steps (ofList (L9 a0 a1 a2 a3 TB XB b T))) := by
  simp only [prog, main, setup, seqs, exactTime_seq, run_seq, r1, r2 _ _ _ _ hb,
    r3 _ _ _ _ hT, r4, r5, r6, r7, r8, r9, r10]

end Setup

theorem maxLen_LS {a0 a1 a2 a3 TB XB sb z acc c r ub zb ob tt nb uo zo cw iw p : List Bool}
    {M : ℕ} (h : ∀ x ∈ [a0, a1, a2, a3, TB, XB, sb, z, acc, c, r, ub, zb, ob, tt, nb, uo, zo,
      cw, iw, p], x.length ≤ M) :
    maxLen (ofList (LS a0 a1 a2 a3 TB XB sb z acc c r ub zb ob tt nb uo zo cw iw p) :
      Tape.Store 31) ≤ M := by
  refine maxLen_ofList_le fun x hx => ?_
  simp only [LS, List.mem_cons, List.not_mem_nil, or_false] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  rcases hx with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' |
    h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' <;> subst h' <;>
    first | omega | simp

/-! ### The phases -/

theorem et_f1 {p : Tape.Prog 31} (hf : F1 p) (hl : loopFreeB p = true) {M : ℕ} (hM : 1 ≤ M)
    {s : Tape.Store 31} (hs : maxLen s ≤ M) : exactTime p s ≤ cntU M p :=
  (exactTime_le_cnt p s (maxLe_of_f1 hM p hf s hs)).trans (cnt_le_cntU M p hl s)

section Phases

variable (a0 a1 a2 a3 TB XB : List Bool) (b T M : ℕ)

/-- The words of the setup are at most `M` long. -/
structure Fits : Prop where
  one : 1 ≤ M
  a0 : a0.length ≤ M
  a2 : a2.length ≤ M
  a3 : a3.length ≤ M
  tb : TB.length ≤ M
  xb : XB.length ≤ M
  a1b : a1.length + b ≤ M
  n : bitsVal (pw a1 b) ≤ M
  tb' : T * b + b ≤ M
  t : T ≤ M

variable {a0 a1 a2 a3 TB XB b T M}

theorem fits_b (h : Fits a0 a1 a2 a3 TB XB b T M) : b ≤ M := by have := h.a1b; omega
theorem fits_a1 (h : Fits a0 a1 a2 a3 TB XB b T M) : a1.length ≤ M := by have := h.a1b; omega

theorem ml0 (h : Fits a0 a1 a2 a3 TB XB b T M) :
    maxLen (ofList (l0 a0 a1 a2 a3 TB XB) : Tape.Store 31) ≤ M := by
  refine maxLen_ofList_le fun x hx => ?_
  have := h.a0; have := h.a2; have := h.a3; have := h.tb; have := h.xb; have := fits_a1 h
  simp only [l0, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' |
    h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' <;> subst h' <;>
    first | omega | simp

theorem mlLS (h : Fits a0 a1 a2 a3 TB XB b T M) {sb z acc c r ub zb ob tt nb uo zo cw iw p : List Bool}
    (h1 : sb.length ≤ b) (h2 : z.length ≤ b) (h3 : acc.length ≤ b) (h4 : c.length ≤ b)
    (h5 : r.length ≤ b) (h6 : ub.length ≤ b) (h7 : zb.length ≤ b) (h8 : ob.length ≤ b)
    (h9 : tt.length ≤ T) (h10 : nb.length ≤ bitsVal (pw a1 b)) (h11 : uo.length ≤ T * b + b)
    (h12 : zo.length ≤ T * b + b) (h13 : cw.length ≤ M) (h14 : iw.length ≤ M)
    (h15 : p.length ≤ a1.length + b) :
    maxLen (ofList (LS a0 a1 a2 a3 TB XB sb z acc c r ub zb ob tt nb uo zo cw iw p) :
      Tape.Store 31) ≤ M := by
  have := h.a0; have := h.a2; have := h.a3; have := h.tb; have := h.xb; have := fits_a1 h
  have := h.a1b; have := h.n; have := h.tb'; have := h.t
  refine maxLen_LS ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  omega

theorem p1 (h : Fits a0 a1 a2 a3 TB XB b T M) :
    exactTime pre (ofList (l0 a0 a1 a2 a3 TB XB)) ≤ 3 * (2 * M + 3) := by
  have := et_f1 (p := pre) rfl rfl h.one (ml0 h)
  have hc : cntU M pre ≤ 3 * (2 * M + 3) := by simp only [cntU, pre, seqs, Prim.pad]; omega
  omega

theorem p2 (h : Fits a0 a1 a2 a3 TB XB b T M) (hb : bitsVal a1 = b) :
    exactTime una1 (ofList (L1 a0 a1 a2 a3 TB XB)) ≤ 20 * (a1.length + b + 1) * (M + 1) := by
  have hs : maxLen (ofList (L1 a0 a1 a2 a3 TB XB) : Tape.Store 31) ≤ M :=
    mlLS h (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have := exactTime_unaryB_le (src := (1 : Fin 31)) (rem := 27) (cnt' := 28) (dst := 17)
    (tmp := 29) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (ofList (L1 a0 a1 a2 a3 TB XB)) rfl rfl rfl
    rfl hs (by show bitsVal a1 ≤ M; rw [hb]; exact fits_b h)
  change exactTime una1 _ ≤ 20 * (a1.length + bitsVal a1 + 1) * (M + 1) at this
  rwa [hb] at this

theorem p3 (h : Fits a0 a1 a2 a3 TB XB b T M) (hT : bitsVal a2 = T) :
    exactTime una2 (ofList (L2 a0 a1 a2 a3 TB XB b)) ≤ 20 * (a2.length + T + 1) * (M + 1) := by
  have hs : maxLen (ofList (L2 a0 a1 a2 a3 TB XB b) : Tape.Store 31) ≤ M :=
    mlLS h (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have := exactTime_unaryB_le (src := (2 : Fin 31)) (rem := 27) (cnt' := 28) (dst := 20)
    (tmp := 29) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (ofList (L2 a0 a1 a2 a3 TB XB b)) rfl rfl rfl
    rfl hs (by show bitsVal a2 ≤ M; rw [hT]; exact h.t)
  change exactTime una2 _ ≤ 20 * (a2.length + bitsVal a2 + 1) * (M + 1) at this
  rwa [hT] at this

theorem p4 (h : Fits a0 a1 a2 a3 TB XB b T M) :
    exactTime wid (ofList (L3 a0 a1 a2 a3 TB XB b T)) ≤ 2 * M + 5 + b * (4 * M + 9) := by
  have hs : maxLen (ofList (L3 a0 a1 a2 a3 TB XB b T) : Tape.Store 31) ≤ M :=
    mlLS h (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have hm : MaxLe M wid (ofList (L3 a0 a1 a2 a3 TB XB b T)) := by
    refine ⟨hs, ?_⟩
    show MaxLe M (fill 24 26 false)
      (Function.update (ofList (L3 a0 a1 a2 a3 TB XB b T)) 24 (U b))
    exact maxLe_fill (by decide) false _ _ hs (by simp; exact fits_b h)
      (by have := h.a1b; simp [L3, LS]; omega)
  refine (exactTime_le_cnt _ _ hm).trans ?_
  show 2 * (M + 0) + 3 + cnt M (fill 24 26 false)
    (Function.update (ofList (L3 a0 a1 a2 a3 TB XB b T)) 24 (U b)) ≤ _
  rw [cnt_fill]
  simp only [Function.update_self, List.length_replicate]
  split_ifs <;> omega

theorem p5 (h : Fits a0 a1 a2 a3 TB XB b T M) :
    exactTime una3 (ofList (L4 a0 a1 a2 a3 TB XB b T)) ≤
      20 * (a1.length + b + bitsVal (pw a1 b) + 1) * (M + 1) := by
  have hs : maxLen (ofList (L4 a0 a1 a2 a3 TB XB b T) : Tape.Store 31) ≤ M :=
    mlLS h (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have := exactTime_unaryB_le (src := (26 : Fin 31)) (rem := 27) (cnt' := 28) (dst := 21)
    (tmp := 29) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (ofList (L4 a0 a1 a2 a3 TB XB b T)) rfl rfl
    rfl rfl hs h.n
  change exactTime una3 _ ≤ 20 * ((pw a1 b).length + bitsVal (pw a1 b) + 1) * (M + 1) at this
  simpa using this

theorem p6 (h : Fits a0 a1 a2 a3 TB XB b T M) :
    exactTime regs (ofList (L5 a0 a1 a2 a3 TB XB b T)) ≤ 10 * (2 * M + 3) := by
  have hs : maxLen (ofList (L5 a0 a1 a2 a3 TB XB b T) : Tape.Store 31) ≤ M :=
    mlLS h (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have := et_f1 (p := regs) rfl rfl h.one hs
  have hc : cntU M regs ≤ 10 * (2 * M + 3) := by simp only [cntU, regs, seqs, Prim.pad]; omega
  omega

theorem p7 (h : Fits a0 a1 a2 a3 TB XB b T M) :
    exactTime rep1 (ofList (L6 a0 a1 a2 a3 TB XB b T)) ≤ 2 + (T + T * b) * (4 * M + 9) := by
  have hs : maxLen (ofList (L6 a0 a1 a2 a3 TB XB b T) : Tape.Store 31) ≤ M :=
    mlLS h (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp; exact h.t) (by simp) (by simp)
  have hm := maxLe_rep (A := (24 : Fin 31)) (B := 17) (C := 25) (D := 22) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) false (ofList (L6 a0 a1 a2 a3 TB XB b T)) rfl hs
    (by have := h.tb'; simp [L6, LS]; omega)
  refine (exactTime_le_cnt _ _ hm).trans ?_
  show cnt M (rep 24 17 25 22 false) _ ≤ _
  rw [cnt_rep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) false M
    _ rfl]
  have e24 : (ofList (L6 a0 a1 a2 a3 TB XB b T) : Tape.Store 31) 24 = U T := rfl
  have e17 : (ofList (L6 a0 a1 a2 a3 TB XB b T) : Tape.Store 31) 17 = U b := rfl
  rw [e24, e17]
  simp only [List.length_replicate]
  split_ifs <;> ring_nf <;> omega

theorem p8 (h : Fits a0 a1 a2 a3 TB XB b T M) :
    exactTime zoP (ofList (L7 a0 a1 a2 a3 TB XB b T)) ≤ 4 * M + 8 + b * (4 * M + 9) := by
  have hs : maxLen (ofList (L7 a0 a1 a2 a3 TB XB b T) : Tape.Store 31) ≤ M :=
    mlLS h (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  set X := Function.update (ofList (L7 a0 a1 a2 a3 TB XB b T) : Tape.Store 31) 23 (Z (T * b))
  have hX : maxLen X ≤ M := maxLen_update_le _ _ _ hs (by have := h.tb'; simp; omega)
  have hm : MaxLe M zoP (ofList (L7 a0 a1 a2 a3 TB XB b T)) := by
    refine ⟨hs, hX, ?_⟩
    show MaxLe M (fill 24 23 false) (Function.update X 24 (U b))
    exact maxLe_fill (by decide) false _ _ hX (by simp; exact fits_b h)
      (by have := h.tb'; simp [X]; omega)
  refine (exactTime_le_cnt _ _ hm).trans ?_
  show 2 * (M + 0) + 3 + (2 * (M + 0) + 3 + cnt M (fill 24 23 false)
    (Function.update X 24 (U b))) ≤ _
  rw [cnt_fill]
  simp only [Function.update_self, List.length_replicate]
  split_ifs <;> omega

theorem p9 (h : Fits a0 a1 a2 a3 TB XB b T M) :
    exactTime sbP (ofList (L8 a0 a1 a2 a3 TB XB b T)) ≤ 4 * M + 8 + a0.length * (10 * M + 20) := by
  have hs : maxLen (ofList (L8 a0 a1 a2 a3 TB XB b T) : Tape.Store 31) ≤ M :=
    mlLS h (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  refine (exactTime_le_cnt _ _ (maxLe_of_f1 h.one sbP rfl _ hs)).trans ?_
  set s := (ofList (L8 a0 a1 a2 a3 TB XB b T) : Tape.Store 31)
  set s2 := run (Pm (.copy 25 0)) (run (Pm (.copy 24 0)) s)
  have hl := cnt_loop_le M 24 sbBody s2 (R := cntU M sbBody) fun _ _ => cnt_le_cntU M sbBody rfl _
  have e : s2 24 = a0 := rfl
  rw [e] at hl
  have hu : cntU M sbBody ≤ 4 * M + 7 := by
    simp only [cntU, sbBody, push, sin, Prim.pad, max_self]; omega
  show 2 * (M + 0) + 3 + (2 * (M + 0) + 3 + cnt M (.loop 24 sbBody) s2) ≤ _
  nlinarith

theorem p10 (h : Fits a0 a1 a2 a3 TB XB b T M) :
    exactTime pads (ofList (L9 a0 a1 a2 a3 TB XB b T)) ≤ 6 * (2 * M + 5 + M * (4 * M + 7)) := by
  have hs : maxLen (ofList (L9 a0 a1 a2 a3 TB XB b T) : Tape.Store 31) ≤ M :=
    mlLS h (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  refine (exactTime_le_cnt _ _ (maxLe_of_f1 h.one pads rfl _ hs)).trans ?_
  set s := (ofList (L9 a0 a1 a2 a3 TB XB b T) : Tape.Store 31)
  have hp : ∀ X : Fin 31, run (padP 24 X 25) s = s := fun X => run_padP _ _ _ s rfl
  have hc : ∀ X : Fin 31, cnt M (padP 24 X 25) s ≤ 2 * M + 5 + M * (4 * M + 7) := fun X => by
    have := cnt_padP M 24 X 25 s
    have := (length_le_maxLen s X).trans hs
    nlinarith
  simp only [pads, seqs]
  rw [cnt_seq', hp, cnt_seq', hp, cnt_seq', hp, cnt_seq', hp, cnt_seq', hp]
  have := hc 0; have := hc 4; have := hc 5; have := hc 17; have := hc 20; have := hc 21
  omega

theorem p11 (h : Fits a0 a1 a2 a3 TB XB b T M) :
    exactTime steps (ofList (L9 a0 a1 a2 a3 TB XB b T)) ≤
      (2 * M + 3) + (2 + T * (2 * M + 4 + R M b (bitsVal (pw a1 b)))) := by
  have hs : maxLen (ofList (L9 a0 a1 a2 a3 TB XB b T) : Tape.Store 31) ≤ M :=
    mlLS h (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  refine (exactTime_le_cnt _ _ (maxLe_of_f1 h.one steps rfl _ hs)).trans ?_
  have := cnt_steps M (ofList (L9 a0 a1 a2 a3 TB XB b T)) (b := b) (N := bitsVal (pw a1 b))
    (by simp [L9, LS]) (by simp [L9, LS])
  have e : ((ofList (L9 a0 a1 a2 a3 TB XB b T) : Tape.Store 31) 20).length = T := by simp [L9, LS]
  rw [e] at this
  exact this

set_option maxHeartbeats 1000000 in
theorem cntU_outP (M : ℕ) : cntU M outP ≤ 33 * (2 * M + 3) := by
  simp only [cntU, outP, seqs, Prim.pad]
  omega

theorem p12 (h : Fits a0 a1 a2 a3 TB XB b T M) :
    exactTime outP (run steps (ofList (L9 a0 a1 a2 a3 TB XB b T))) ≤ 33 * (2 * M + 3) := by
  have hs : maxLen (ofList (L9 a0 a1 a2 a3 TB XB b T) : Tape.Store 31) ≤ M :=
    mlLS h (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have hs2 : maxLen (run steps (ofList (L9 a0 a1 a2 a3 TB XB b T))) ≤ M :=
    maxLen_run_f1 h.one steps rfl _ hs
  have := et_f1 (p := outP) (s := run steps (ofList (L9 a0 a1 a2 a3 TB XB b T))) rfl rfl h.one hs2
  have hc := cntU_outP M
  omega

end Phases

end BPRunTM

end AdvancedCryptography.ExpLUT.Red

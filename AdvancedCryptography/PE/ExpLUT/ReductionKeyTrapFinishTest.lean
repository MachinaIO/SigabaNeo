import PE.ExpLUT.ReductionKeyTrapRun

/-!
# Checking the candidate for one key query

The tail is tested once. The loop then tests the short part of every block, keeping
the conjunction in the one-bit buffer. The gadget digits are outside the short part.
-/

set_option maxRecDepth 100000
set_option linter.overlappingInstances false

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key.Trap

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib
open Arch Dim Arch.EncRun Oracle Samplers
open scoped Classical

variable {C : Consts} {A : Implementation} {kA : ℕ} {a : Algorithm} {s : Store}
    {env : String → ℕ} {F : String → List ℕ} {σ : Registers C.D}

def guardBit (P : Prop) : ℕ := if P then 1 else 0

def inRange (C : Consts) (f : ℕ → Rg C.D) (n o : ℕ) : Prop :=
  KGC2.BoxOK (N := C.D.N) (K := C.D.K)
    (2 ^ (boxBits C.S C.κ - 1) - 1 - 2 ^ shiftBits C.S C.κ) n o f

def passed (C : Consts) (f : ℕ → Rg C.D) (k : ℕ) : Prop :=
  inRange C f (tailLen C.D) (Key.kE C.D) ∧
  ∀ i < k, inRange C f C.D.mb (i * BC C.D)

private theorem passed_succ (f : ℕ → Rg C.D) (k : ℕ) :
    passed C f (k + 1) ↔ passed C f k ∧ inRange C f C.D.mb (k * BC C.D) := by
  simp only [passed, Nat.forall_lt_succ_right, and_assoc]

theorem passed_small (x : PI C.D → Rg C.D) (z : ZI C.D → Rg C.D) :
    passed C (keyF C.D (assemble x z)) (2 ^ C.D.b) ↔ x ∈ Small C.S C.κ :=
  (KGC2.boxOK_iff C.D x z _).trans
    (KGC2.mem_smallBox C.D (boxBits C.S C.κ) (shiftBits C.S C.κ) x).symm

/-- A deterministic call replacing the complete output buffer. -/
theorem replaceBuffer {op : Op} {ps : List Size} {ins : List Ref} {b : String} {ys : List ℕ}
    (hs : Safe (oimp C) kA (.call op ps ins [atZero b]) env) (hf : KFits C F)
    (hr : op.component.randAt (ps.map (·.eval kA env)) = 0)
    (hy : op.component.meaning (ps.map (·.eval kA env)) (rdIns kA env F op ps ins) [] = [ys])
    (hl : (F b).length = ys.length) :
    Node.run (rcircuit C A kA a) kA HB (.call op ps ins [atZero b]) env
        (Eg C F ++ s.prefixed ap) =
      pure (Eg C (Function.update F b ys) ++ s.prefixed ap) ∧
    KFits C (Function.update F b ys) := by
  have h := call_det C A kA a s hs hf [ys] hr hy
  have he : updR kA env F (atZero b) ys = Function.update F b ys := by
    rw [atZero, updR0', List.drop_eq_nil_of_le hl.le, List.append_nil]
  simpa only [List.zip_cons_cons, List.zip_nil_left, updAll, List.foldl_cons, List.foldl_nil, he]
    using h

private theorem readTest {ps : List Size} {ix : Index} {o n : ℕ}
    (hrep : KRep C F σ)
    (hp : ps.map (·.eval kA env) = [n, C.D.N, C.D.K, boxBits C.S C.κ, shiftBits C.S C.κ])
    (hi : ix.eval kA env = o * C.D.N) (hb : o + n ≤ KC C.D) :
    rdIns kA env F ⟨InBox, InBox.tm⟩ ps [⟨KB.key.name, ix⟩] =
      [rlist C.D.N C.D.K n (fun r ↦ σ .key (o + r))] := by
  simp only [rdIns, hp, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil,
    InBox, pt]
  exact congrArg (fun l ↦ [l]) (rd_kb (c := n) hrep .key hi hb)

private theorem testRun {sz : Size} {ix : Index} {o n : ℕ} {b : String}
    (hf : KFits C F) (hrep : KRep C F σ)
    (hs : Safe (oimp C) kA (test C sz ⟨KB.key.name, ix⟩ b) env)
    (hn : sz.eval kA env = n) (hi : ix.eval kA env = o * C.D.N) (hb : o + n ≤ KC C.D)
    (hl : (F b).length = 1) :
    let G := Function.update F b [guardBit (inRange C (σ .key) n o)]
    Node.run (rcircuit C A kA a) kA HB (test C sz ⟨KB.key.name, ix⟩ b) env
      (Eg C F ++ s.prefixed ap) = pure (Eg C G ++ s.prefixed ap) ∧ KFits C G := by
  let ps := [sz, oc C "N", oc C "K", oc C "bxB", oc C "shB"]
  have hp : ps.map (·.eval kA env) = [n, C.D.N, C.D.K, boxBits C.S C.κ, shiftBits C.S C.κ] := by
    simp only [ps, List.map_cons, List.map_nil, hn, oc, Size.eval, oe_N, oe_K, oe_bx, oe_sh]
  refine replaceBuffer (op := ⟨InBox, InBox.tm⟩) (ps := ps) (ins := [⟨KB.key.name, ix⟩])
    (b := b) hs hf rfl ?_ hl
  rw [readTest hrep hp hi hb, hp]
  change InBox.meaning _ _ [] = _
  rw [KGC2.meaning_InBox C.D.K_pos]
  exact congrArg (fun v ↦ [[v]]) (KGC2.toNat_decide_boxOK
    (2 ^ (boxBits C.S C.κ - 1) - 1 - 2 ^ shiftBits C.S C.κ) n o (σ .key))

private theorem andRun {P Q R : Prop} (hf : KFits C F)
    (hs : Safe (oimp C) kA (.select (atZero "r.bok") (atZero "r.tok")
      (atZero "r.bok") (atZero "r.tok")) env)
    (hp : F "r.bok" = [guardBit P]) (hq : F "r.tok" = [guardBit Q]) (hr : R ↔ P ∧ Q) :
    let G := Function.update F "r.bok" [guardBit R]
    Node.run (rcircuit C A kA a) kA HB (.select (atZero "r.bok") (atZero "r.tok")
      (atZero "r.bok") (atZero "r.tok")) env (Eg C F ++ s.prefixed ap) =
      pure (Eg C G ++ s.prefixed ap) ∧ KFits C G := by
  have h := select_own_eq C A kA a s hs hf
  have he : updR kA env F (atZero "r.bok") [guardBit R] =
      Function.update F "r.bok" [guardBit R] := by
    rw [atZero, updR0', hp]
    rfl
  let r := selR F kA env (atZero "r.tok") (atZero "r.bok") (atZero "r.tok")
  have hv : ((F r.buf).drop (r.idx.eval kA env)).take 1 = [guardBit R] := by
    by_cases q : Q <;> simp [r, selR, atZero, Index.eval, Size.eval, hp, hq, guardBit, hr, q]
  rw [hv, he] at h
  exact h

private def TestInv (C : Consts) (F : String → List ℕ) (σ : Registers C.D) (k : ℕ)
    (G : String → List ℕ) : Prop :=
  KFits C G ∧ (∀ y, y ≠ "r.bok" → y ≠ "r.tok" → G y = F y) ∧
  G "r.bok" = [guardBit (passed C (σ .key) k)]

theorem keepRegisters {G : String → List ℕ} (hr : KRep C F σ)
    (h : ∀ y, y ≠ "r.bok" → y ≠ "r.tok" → G y = F y) : KRep C G σ :=
  fun b ↦ (h _ (by cases b <;> decide) (by cases b <;> decide)).trans (hr b)

private theorem testStep {k : ℕ} {G : String → List ℕ}
    (hrep : KRep C F σ) (hk : k < 2 ^ C.D.b) (hi : TestInv C F σ k G)
    (hs : Safe (oimp C) kA (.seq (testBody C)) (bindVar env "i" k)) :
    ∃ H, Node.run (rcircuit C A kA a) kA HB (.seq (testBody C)) (bindVar env "i" k)
        (Eg C G ++ s.prefixed ap) = pure (Eg C H ++ s.prefixed ap) ∧
      TestInv C F σ (k + 1) H := by
  obtain ⟨hf, hu, hbit⟩ := hi
  change SafeAll _ _ (testBody C) _ at hs
  simp only [testBody, SafeAll] at hs
  have hl : k * BC C.D + C.D.mb ≤ KC C.D := by
    have h := le_blk (n := BC C.D) hk
    have hb : C.D.mb ≤ BC C.D := Nat.le_add_right _ _
    unfold KC Key.kL Key.kE
    omega
  let H := Function.update G "r.tok" [guardBit (inRange C (σ .key) C.D.mb (k * BC C.D))]
  obtain ⟨e1, hf1⟩ := testRun (A := A) (a := a) (s := s) hf (keepRegisters hrep hu) hs.1
    (by trap_sizes) (by trap_idx) hl (kf_len C hf (ob_tok C))
  have hb : H "r.bok" = [guardBit (passed C (σ .key) k)] :=
    (Function.update_of_ne (by decide : "r.bok" ≠ "r.tok") _ _).trans hbit
  have ht : H "r.tok" = [guardBit (inRange C (σ .key) C.D.mb (k * BC C.D))] :=
    Function.update_self ..
  obtain ⟨e2, hf2⟩ := andRun (A := A) (a := a) (s := s) hf1 hs.2.1 hb ht (passed_succ _ _)
  refine ⟨_, ?_, hf2, ?_, Function.update_self ..⟩
  · rw [Node.run_seq, testBody, Node.runAll_cons, e1, pure_bind, Node.runAll_cons,
      e2, pure_bind, Node.runAll_nil]
  · intro y hy hy'
    rw [Function.update_of_ne hy, Function.update_of_ne hy', hu _ hy hy']

/-- Test the entire short part. Only the two predicate bits are written. -/
theorem checkRun (A : Implementation) (kA : ℕ) (a : Algorithm) (s : Store) (env : String → ℕ)
    (hf : KFits C F) (hrep : KRep C F σ) :
    KEx C A kA a s ((finish C).take 2) env F fun G ↦
      KFits C G ∧ (∀ y, y ≠ "r.bok" → y ≠ "r.tok" → G y = F y) ∧
      G "r.bok" = [guardBit (passed C (σ .key) (2 ^ C.D.b))] := by
  have hs := safe_finish C kA env
  simp only [finish, SafeAll] at hs
  have hl : Key.kE C.D + tailLen C.D ≤ KC C.D := (Nat.add_assoc ..).symm.le
  obtain ⟨e, hf'⟩ := testRun (A := A) (a := a) (s := s) hf hrep hs.1 (by trap_sizes)
    (by trap_idx) hl (kf_len C hf (ob_bok C))
  have h0 : TestInv C F σ 0 (Function.update F "r.bok"
      [guardBit (inRange C (σ .key) (tailLen C.D) (Key.kE C.D))]) := by
    refine ⟨hf', fun _ hy _ ↦ Function.update_of_ne hy _ _, ?_⟩
    simp [passed]
  have hW : (oc C "W").eval kA env = 2 ^ C.D.b := by trap_sizes
  obtain ⟨H, eloop, hH⟩ := kx_loop (A := A) (a := a) (s := s) (i := "i")
    (body := .seq (testBody C)) (sz := oc C "W") (I := TestInv C F σ) (kA := kA)
    (env := env) h0 fun k hk G hi ↦
      testStep hrep (hW ▸ hk) hi (hs.2.1.2 k hk)
  rw [hW] at hH
  refine ⟨H, ?_, hH⟩
  simp only [finish, List.take_succ_cons, List.take_zero, Node.runAll_cons, Node.runAll_nil]
  rw [e, pure_bind, eloop, pure_bind]

end AdvancedCryptography.ExpLUT.Red.Key.Trap

end

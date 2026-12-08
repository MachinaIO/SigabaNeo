import PE.RingBTVW.LayerRowThreeCoins

namespace AdvancedEncryption.RingBTVW.LayerProgram.Hybrids.Three
open SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.XProg SigabaNeo.Lattices SigabaNeo.Lattices.Algo
open RingBTVW.Prog Family Fresh PE.BranchingProgram Matrix Cslib Cslib.Probability

set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

variable {N K k : ℕ} (c : Conf N K k)
local notation "D" => matEnc (N := N) (K := K) (Fin 1) (Fin c.d)
local notation "C" => matEnc (N := N) (K := K) (Fin 1) (Fresh.Col k)
local notation "E" => ringEnc N K

private theorem rowDiff {ι : Type} [Enum ι] {b : ℕ} (hb : (Enum.list (α := ι)).length = b)
    (x y : Matrix (Fin 1) ι (Rg N K)) :
    matSubW N K (1*b) ((matEnc (Fin 1) ι).enc x) ((matEnc (Fin 1) ι).enc y) =
      (matEnc (Fin 1) ι).enc (-(y)+x) := by
  rw [add_comm,← sub_eq_add_neg]
  have width : 1*b = (Enum.list (α := Fin 1)).length * (Enum.list (α := ι)).length := by rw [len_fin,hb]
  rw [width,matEnc_eq_matW,matEnc_eq_matW,matEnc_eq_matW,matSubW_enc]
  rfl

private theorem scalarDiff (x y : Rg N K) :
    matSubW N K 1 ((E).enc x) ((E).enc y) = (E).enc (-y+x) := by
  have h := rowDiff (len_fin 1) (Fresh.scalar x) (Fresh.scalar y)
  rw [matEnc_one_one,matEnc_one_one,matEnc_one_one,Nat.mul_one] at h
  exact h

/-- On the first twenty tapes the inputs are a,b,B,p,σ,e₀,ea,ez,ep at
indices 2 through 10. Compute the gadget difference and all four normal-form
components, retaining the public rows needed for the next hybrid. -/
def arithmetic : XProg 82 :=
  (frame ⟨vGad 11,by decide⟩ (gadB N K k)).seq <|
  (frame ⟨vAdd 12 11 3,by decide⟩ (subB (1*(2*k)) N K)).seq <|
  (frame ⟨vMm 13 6 4,by decide⟩ (mmB 1 1 c.d N K)).seq <|
  (frame ⟨vAdd 14 7 13,by decide⟩ (subB (1*c.d) N K)).seq <|
  (frame ⟨vMm 13 6 2,by decide⟩ (mmB 1 1 (2*k) N K)).seq <|
  (frame ⟨vAdd 15 8 13,by decide⟩ (subB (1*(2*k)) N K)).seq <|
  (frame ⟨vMm 13 6 12,by decide⟩ (mmB 1 1 (2*k) N K)).seq <|
  (frame ⟨vAdd 16 9 13,by decide⟩ (subB (1*(2*k)) N K)).seq <|
  (frame ⟨vMm 13 6 5,by decide⟩ (mmB 1 1 1 N K)).seq <|
  (frame ⟨vAdd 17 10 13,by decide⟩ (subB (1*1) N K))

/-- The four normal-form affine rows use the compiled matrix multiplication,
gadget and subtraction routines at the dimension chosen for each layer count. -/
theorem arithmetic_resources (S : ℕ) :
    RowBlock 20 (fun t => let m := parameterIndex S (t+1)
      arithmetic (config m (predicateBound S (t+1)))) := by
  have hn := (ring_upper S).succIndex
  have hk := (width_upper S).succIndex
  have hd := (digits_upper S).succIndex
  have hc : PolyCost (fun t => (config (parameterIndex S (t+1)) (predicateBound S (t+1))).d) 6 :=
    (columns_upper S).succIndex
  let one := PolyCost.const 1
  let digit := (PolyCost.const 2).mul hd
  let subD := RowBlock.subRows (one.mul hc) hn hk
  let subK := RowBlock.subRows (one.mul digit) hn hk
  let mulD := RowBlock.matMul one one hc hn hk
  let mulK := RowBlock.matMul one one digit hn hk
  unfold arithmetic
  apply RowBlock.seq (RowBlock.embed _ (by decide) (RowBlock.gadget hn hk hd))
  apply RowBlock.seq (RowBlock.embed _ (by decide) subK)
  apply RowBlock.seq (RowBlock.embed _ (by decide) mulD)
  apply RowBlock.seq (RowBlock.embed _ (by decide) subD)
  apply RowBlock.seq (RowBlock.embed _ (by decide) mulK)
  apply RowBlock.seq (RowBlock.embed _ (by decide) subK)
  apply RowBlock.seq (RowBlock.embed _ (by decide) mulK)
  apply RowBlock.seq (RowBlock.embed _ (by decide) subK)
  exact (RowBlock.embed _ (by decide) (RowBlock.matMul one one one hn hk)).seq
    (RowBlock.embed _ (by decide) (RowBlock.subRows (one.mul one) hn hk))

theorem arithmetic_wf : (arithmetic c).WF := by
  unfold arithmetic
  exact ⟨wf_gadB ..,wf_subB ..,wf_mmB ..,wf_subB ..,wf_mmB ..,wf_subB ..,
    wf_mmB ..,wf_subB ..,wf_mmB ..,wf_subB ..⟩

theorem arithmetic_law (hk : 2^K < 2^k) (s : Store 82) (clean : Blank20 s)
    (a b ea ez : Matrix (Fin 1) (Fresh.Col k) (Rg N K))
    (B e₀ : Matrix (Fin 1) (Fin c.d) (Rg N K)) (p σ ep : Rg N K)
    (ha : s 2 = (C).enc a) (hb : s 3 = (C).enc b) (hB : s 4 = (D).enc B)
    (hp : s 5 = (E).enc p) (hσ : s 6 = (E).enc σ) (h₀ : s 7 = (D).enc e₀)
    (hea : s 8 = (C).enc ea) (hez : s 9 = (C).enc ez) (hep : s 10 = (E).enc ep) :
    let z := (Sdw (N := N) hk).Γ₁.G-b
    ∃ o, (arithmetic c).law s = PMF.pure o ∧ o 1 = s 1 ∧ o 2 = s 2 ∧ o 4 = s 4 ∧
      o 5 = s 5 ∧ o 12 = (C).enc z ∧ o 14 = (D).enc (-(Fresh.scalar σ*B)+e₀) ∧
      o 15 = (C).enc (-(Fresh.scalar σ*a)+ea) ∧ o 16 = (C).enc (-(Fresh.scalar σ*z)+ez) ∧
      o 17 = (E).enc (-(σ*p)+ep) := by
  dsimp only
  let z := (Sdw (N := N) hk).Γ₁.G-b
  have gadget : matSubW N K (1*(2*k)) (gadW N K k) ((C).enc b) = (C).enc z := by
    rw [Algo.matEnc_row,Algo.matEnc_row,gadW_enc hk.le,rowW,rowW,matSubW_enc,rowW]
    rfl
  unfold arithmetic
  rw [law_seq,plc_gadB _ _ _ clean,PMF.pure_bind,
    law_seq,plc_subB' _ _ _ _ _ _ (by bl20) (by simp) (by simpa using hb) (length_gadW hk) (len_rowC b) gadget,PMF.pure_bind]
  rw [law_seq,plc_mmB' _ _ _ _ _ _ _ _ (by bl20) (by simpa using hσ) (by simpa using hB)
    (len_ring σ) (by rw [len_row]; ring) (mm_scalar c.d σ B),PMF.pure_bind,
    law_seq,plc_subB' _ _ _ _ _ _ (by bl20) (by simpa using h₀) (by simp) (len_row c.d _) (len_row c.d _)
      (rowDiff (len_fin c.d) e₀ (Fresh.scalar σ*B)),PMF.pure_bind]
  rw [law_seq,plc_mmB' _ _ _ _ _ _ _ _ (by bl20) (by simpa using hσ) (by simpa using ha)
    (len_ring σ) (by rw [len_rowC]; ring) (mm_scalarC σ a),PMF.pure_bind,
    law_seq,plc_subB' _ _ _ _ _ _ (by bl20) (by simpa using hea) (by simp) (len_rowC _) (len_rowC _)
      (rowDiff (len_col) ea (Fresh.scalar σ*a)),PMF.pure_bind]
  rw [law_seq,plc_mmB' _ _ _ _ _ _ _ _ (by bl20) (by simpa using hσ) (by simp)
    (len_ring σ) (by rw [len_rowC]; ring) (mm_scalarC σ z),PMF.pure_bind,
    law_seq,plc_subB' _ _ _ _ _ _ (by bl20) (by simpa using hez) (by simp) (len_rowC _) (len_rowC _)
      (rowDiff (len_col) ez (Fresh.scalar σ*z)),PMF.pure_bind]
  rw [law_seq,plc_mmB' _ _ _ _ _ _ _ _ (by bl20) (by simpa using hσ) (by simpa using hp)
    (len_ring σ) (len_ring _) (ring_mul_word σ p),PMF.pure_bind,
    plc_subB' _ _ _ _ _ _ (by bl20) (by simpa using hep) (by simp) (len_ring1 _) (len_ring1 _)
      (scalarDiff ep (σ*p))]
  exact ⟨_,rfl,by simp,by simp,by simp,by simp,by simp [z],by simp,by simp,by simp [z],by simp⟩

end AdvancedEncryption.RingBTVW.LayerProgram.Hybrids.Three

import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionFPSteps

/-!
# Register words of the binary64 filter in decision_first_kernel

Name the words that instructions 579 to 656 leave in registers, in the order
the kernel computes them, and collect the exact readings that make each
binary64 instruction deterministic.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst.FP
open Lachesis Lachesis.Float SigabaNeo.Lattices.GPU.Trapdoor
open SigabaNeo.Lattices.GPU.Trapdoor.Double SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- The lower and upper Taylor words after `n` of the five unrolled steps. -/
def horn (l h : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0x3ff0000000000000)
  | n+1 => hornerWords l h (5-n) (horn l h n)

/-- The two bounds after `n` directed squarings. -/
def sq (l h n : ℕ) : ℕ × ℕ := squareWords^[n] (horn l h 5)

theorem sq_last (l h : ℕ) : sq l h 14 = expWords l h := rfl

theorem sq_succ (l h n : ℕ) : sq l h (n+1) = squareWords (sq l h n) :=
  Function.iterate_succ_apply' _ _ _

theorem horn_lt (l h : ℕ) : ∀ n, (horn l h n).1 < 2^64 ∧ (horn l h n).2 < 2^64
  | 0 => ⟨by show (0:ℕ) < 2^64; decide,by show (0x3ff0000000000000:ℕ) < 2^64; decide⟩
  | _+1 => ⟨alu_lt _ _ _,alu_lt _ _ _⟩

theorem sq_lt (l h : ℕ) : ∀ n, (sq l h n).1 < 2^64 ∧ (sq l h n).2 < 2^64
  | 0 => horn_lt l h 5
  | n+1 => by
    rw [sq_succ]
    exact ⟨alu_lt _ _ _,alu_lt _ _ _⟩

/-- The scaled bound that is compared with the coin prefix. -/
def scaled (w : ℕ) : ℕ := (PTX.alu .mul .rn).apply [w,4724276009111650304]

/-- The directed products and their negations in the Taylor step with index `k`. -/
def mulUp (h k : ℕ) : ℕ := (PTX.alu .mul .rp).apply [h,coeffUp k]
def negUp (h k : ℕ) : ℕ := (PTX.alu .neg .rn).apply [mulUp h k]
def mulDown (l k : ℕ) : ℕ := (PTX.alu .mul .rm).apply [l,coeffDown k]
def negDown (l k : ℕ) : ℕ := (PTX.alu .neg .rn).apply [mulDown l k]

/-- Every binary64 result of instructions 579 to 656 is exact, hence determined. -/
structure Finite (l h : ℕ) : Prop where
  up : ∀ k, 1 ≤ k → k ≤ 5 → Exact (mulUp h k)
  upNeg : ∀ k, 1 ≤ k → k ≤ 5 → Exact (negUp h k)
  down : ∀ k, 1 ≤ k → k ≤ 5 → Exact (mulDown l k)
  downNeg : ∀ k, 1 ≤ k → k ≤ 5 → Exact (negDown l k)
  horner : ∀ n, n ≤ 5 → Exact (horn l h n).1 ∧ Exact (horn l h n).2
  squares : ∀ n, n ≤ 14 → Exact (sq l h n).1 ∧ Exact (sq l h n).2
  upper : Exact (scaled (sq l h 14).2)
  lower : Exact (scaled (sq l h 14).1)

/-- Endpoint words in the range of `Double.PTX.test_eq` give exact results. -/
theorem finite {l h : ℕ} {lo hi : ℝ} (inputs : Pair (l,h) (lo,hi)) (hl : Separated lo)
    (hh : Separated hi) (hle : lo ≤ hi) (hu : hi ≤ 64) : Finite l h := by
  have z : Pair (0,0x3ff0000000000000) (0,1) ∧ Band 0 (11/10) (0,1) :=
    ⟨⟨⟨0,-1074,by decide +kernel,by simp⟩,⟨2^52,-52,one,by norm_num⟩⟩,by norm_num [Band]⟩
  have a := hornerWords_eq inputs hl hh hle hu (k := 5) (by decide) (by decide) z
  have b := hornerWords_eq inputs hl hh hle hu (k := 4) (by decide) (by decide) a
  have c := hornerWords_eq inputs hl hh hle hu (k := 3) (by decide) (by decide) b
  have d := hornerWords_eq inputs hl hh hle hu (k := 2) (by decide) (by decide) c
  have e := hornerWords_eq inputs hl hh hle hu (k := 1) (by decide) (by decide) d
  have squares : ∀ n ≤ 14, Pair (sq l h n) (square^[n] (taylor lo hi)) := by
    intro n hn
    induction n with
    | zero => exact e.1
    | succ n ih =>
      have p := ih (by omega)
      have q := square_inputs hl hh hle hu hn
      rw [sq_succ,Function.iterate_succ_apply']
      exact ⟨(mul p.1 p.1 q.1).1,(mul p.2 p.2 q.2).2⟩
  have t := compare_range hl hh hle hu (show 0 < 16 by decide)
  have last := squares 14 le_rfl
  have s := scale last.1 (k := 26+0) (by decide) t.1
  have r := scale last.2 (k := 26+0) (by decide) t.2
  rw [scaleWord] at s r
  have coefUp (k : ℕ) (h1 : 1 ≤ k) (h5 : k ≤ 5) :
      Represents false (coeffUp k) (bits (coeffUp k)) := by
    apply coefficient <;> interval_cases k <;> decide
  have coefDown (k : ℕ) (h1 : 1 ≤ k) (h5 : k ≤ 5) :
      Represents false (coeffDown k) (bits (coeffDown k)) := by
    apply coefficient <;> interval_cases k <;> decide
  refine ⟨?_,?_,?_,?_,?_,fun n hn => ⟨⟨_,_,(squares n hn).1⟩,⟨_,_,(squares n hn).2⟩⟩,
    ⟨_,_,r⟩,⟨_,_,s⟩⟩
  · intro k h1 h5
    obtain ⟨_,bu,_,_⟩ := products_inRange hl hh hle hu h1 h5
    exact ⟨_,_,(mul inputs.2 (coefUp k h1 h5) bu).2⟩
  · intro k h1 h5
    obtain ⟨_,bu,_,ur⟩ := products_inRange hl hh hle hu h1 h5
    exact ⟨_,_,negate (mul inputs.2 (coefUp k h1 h5) bu).2 ur⟩
  · intro k h1 h5
    obtain ⟨bd,_,_,_⟩ := products_inRange hl hh hle hu h1 h5
    exact ⟨_,_,(mul inputs.1 (coefDown k h1 h5) bd).1⟩
  · intro k h1 h5
    obtain ⟨bd,_,dn,_⟩ := products_inRange hl hh hle hu h1 h5
    exact ⟨_,_,negate (mul inputs.1 (coefDown k h1 h5) bd).1 dn⟩
  · intro n hn
    interval_cases n
    · exact ⟨⟨_,_,z.1.1⟩,⟨_,_,z.1.2⟩⟩
    · exact ⟨⟨_,_,a.1.1⟩,⟨_,_,a.1.2⟩⟩
    · exact ⟨⟨_,_,b.1.1⟩,⟨_,_,b.1.2⟩⟩
    · exact ⟨⟨_,_,c.1.1⟩,⟨_,_,c.1.2⟩⟩
    · exact ⟨⟨_,_,d.1.1⟩,⟨_,_,d.1.2⟩⟩
    · exact ⟨⟨_,_,e.1.1⟩,⟨_,_,e.1.2⟩⟩

/-- The prefix plus one, as instruction 653 computes it. -/
def next (p : ℕ) : ℕ := (AluOp.add 32).apply [p,1]

/-- The value of register 495 that reports each filter outcome. -/
def code : Option Bool → ℕ
  | some false => 0
  | some true => 1
  | none => 2

/-- `Double.PTX.test` at bucket zero in the order of the kernel's branches. -/
theorem test_eq (l h : ℕ) (p : PrefixBits) :
    test l h 0 p =
      if ge64 l = 1 then some false
      else if lt64 h = 0 then if p.val = 0 then none else some false
      else if PTX.le (scaled (sq l h 14).2) (cvt 32 p.val) = 1 then some false
      else if PTX.gt (scaled (sq l h 14).1) (cvt 32 (next p.val)) = 1 then some true
      else none := by
  unfold test
  simp only [factor_eq (Nat.zero_le 16),scaleWord,show ((0:ℕ) = 16) = False by decide,false_or]
  rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst.FP

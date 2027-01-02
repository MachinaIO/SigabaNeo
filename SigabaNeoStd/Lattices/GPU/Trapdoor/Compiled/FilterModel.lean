import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.FilterRules

/-! # The common degree-five filter and fourteen interval squarings -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Screen

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Double SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX
open Lachesis.Float

set_option maxRecDepth 32000
set_option maxHeartbeats 6100000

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

def scaledAt (b w : ℕ) := (PTX.alu .mul .rn).apply [w,PTX.cvt 64 (factor b)]

/-- The directed products and their negations in the Taylor step with index `k`. -/
def mulUp (h k : ℕ) : ℕ := (PTX.alu .mul .rp).apply [h,coeffUp k]
def negUp (h k : ℕ) : ℕ := (PTX.alu .neg .rn).apply [mulUp h k]
def mulDown (l k : ℕ) : ℕ := (PTX.alu .mul .rm).apply [l,coeffDown k]
def negDown (l k : ℕ) : ℕ := (PTX.alu .neg .rn).apply [mulDown l k]

/-- All intermediate results in the Taylor recurrence are defined. -/
structure Defined (l h b : ℕ) : Prop where
  up : ∀ k, 1 ≤ k → k ≤ 5 → RealWord (mulUp h k)
  upNeg : ∀ k, 1 ≤ k → k ≤ 5 → RealWord (negUp h k)
  down : ∀ k, 1 ≤ k → k ≤ 5 → RealWord (mulDown l k)
  downNeg : ∀ k, 1 ≤ k → k ≤ 5 → RealWord (negDown l k)
  horner : ∀ n, n ≤ 5 → RealWord (horn l h n).1 ∧ RealWord (horn l h n).2
  squares : ∀ n, n ≤ 14 → RealWord (sq l h n).1 ∧ RealWord (sq l h n).2
  factor : (toDouble 64).unspec [factor b] = none
  upper : RealWord (scaledAt b (sq l h 14).2)
  lower : RealWord (scaledAt b (sq l h 14).1)

/-- Endpoint words in the range of `Double.PTX.test_eq` give exact results. -/
theorem defined {l h bkt : ℕ} {lo hi : ℝ} (inputs : Pair (l,h) (lo,hi)) (hl : Separated lo)
    (hh : Separated hi) (hle : lo ≤ 64) (hu : hi ≤ 64) (hb : bkt < 16) : Defined l h bkt := by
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
  have t := compare_range hl hh hle hu hb
  have last := squares 14 le_rfl
  have s := scale last.1 (k:=26+bkt) (by omega) t.1
  have r := scale last.2 (k:=26+bkt) (by omega) t.2
  rw [← factor_eq hb.le] at s r
  have hp : 2^(26+bkt) < 2^53 := Nat.pow_lt_pow_right (by decide) (by omega)
  have factorOK : (toDouble 64).unspec [factor bkt] = none := by
    rw [factor_eq hb.le]
    exact cvt_defined (cvt_eq (w:=64) (hp.trans (by decide)) hp)
  have coefUp (k : ℕ) (h1 : 1 ≤ k) (h5 : k ≤ 5) :
      Represents false (coeffUp k) (bits (coeffUp k)) := by
    apply coefficient <;> interval_cases k <;> decide
  have coefDown (k : ℕ) (h1 : 1 ≤ k) (h5 : k ≤ 5) :
      Represents false (coeffDown k) (bits (coeffDown k)) := by
    apply coefficient <;> interval_cases k <;> decide
  refine ⟨?_,?_,?_,?_,?_,fun n hn => ⟨⟨_,_,(squares n hn).1⟩,⟨_,_,(squares n hn).2⟩⟩,
    factorOK,⟨_,_,r⟩,⟨_,_,s⟩⟩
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


def next (p : ℕ) : ℕ := (AluOp.add 32).apply [p,1]

def code : Option Bool → ℕ
  | some false => 0
  | some true => 1
  | none => 2

def Endpoints (l h : ℕ) :=
  ∃ x y, Pair (l,h) (x,y) ∧ Separated x ∧ Separated y

theorem Endpoints.defined {l h b : ℕ} (u : Endpoints l h) (hb : b < 16)
    (hl : ge64 l ≠ 1) (hh : lt64 h ≠ 0) : Defined l h b := by
  obtain ⟨x,y,p,lx,hy⟩ := u
  exact Screen.defined p lx hy (le_of_not_gt fun a => hl ((guards p.1).1.mpr a.le))
    (le_of_not_gt fun a => hh ((guards p.2).2.mpr a.le)) hb

theorem eqTest {x k : ℕ} (hx : x < 2^32) (hk : k < 2^32) :
    (AluOp.setp .eq 32 true).apply [x,k] = if x = k then 1 else 0 := by
  rw [PtxSym.alu_setp_eq_32,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hk]

/-- The early branch joins the two rejecting conditions. -/
theorem orFlag (b l : ℕ) :
    (AluOp.or 1).apply [if b = 16 then 1 else 0,ge64 l] =
      if b = 16 ∨ ge64 l = 1 then 1 else 0 := by
  by_cases g : ge64 l = 1
  · rw [g]
    by_cases e : b = 16 <;> simp [e,AluOp.apply]
  · rw [show ge64 l = 0 from fsetp_bit _ _ _ g]
    by_cases e : b = 16 <;> simp [e,AluOp.apply]


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Screen

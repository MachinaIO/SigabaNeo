import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteFilterSquares
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteListing

/-!
# Instructions 54 to 155 of white_kernel

Register 50 holds the magnitude `d` of the candidate, register 38 its bucket `b` and
register 40 the 26-bit coin prefix. The block leaves the outcome of `Double.PTX.test`
on the endpoint words `Double.PTX.white d (22+sh)` in register 61: 0 to reject, 1 to accept
and 2 to request the exact comparison. Register 145 holds the predicate of the first
ballot, which is 1 exactly when the comparison is open, and register 146 its mask. For
`d < 2^64` and `b ≤ 16` the outcome is the filter of the white argument at distance `d`
and width `2^(22+sh)`. Registers outside 52 to 146 are kept.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Filter
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Lachesis.Float SigabaNeo.Lattices.GPU.Trapdoor
open SigabaNeo.Lattices.GPU.Trapdoor.Double SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst (Reach)
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst.FP

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {C : List PInstr} {ρ : SymRegs} {d b p l h : ℕ} {sh : ℕ}

/-- The scaled upper bound is at most the prefix: reject at instruction 131. -/
theorem below (hc : (P.env t).code = C) (K : Code sh C)
    (hρ : ∀ a ∈ ρ, a.1 < 52 ∨ 146 < a.1)
    (c : PTX.le (scaledAt b (sq l h 14).2) (cvt 32 p) = 1)
    (hs : Abs s 131
      ((125,u (PTX.le (scaledAt b (sq l h 14).2) (cvt 32 p)))::lowerRegs l h d b p ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 154 (voted 0 d b p ρ) := by
  rw [c] at hs
  have r : Reach P t R M N s 131 _ := ⟨s,Lane.nil s,hs⟩
  have r := r.next fun _ hy => Block.taken hy hc (dest := 154) (v := u 1) (K.get rfl) rfl
    (by decide)
  obtain ⟨z,k,hz⟩ := r
  exact ⟨z,k,trim hz [(61,u 0)] ⟨rfl,trivial⟩ (by white_keep) (low hρ)⟩

/-- Otherwise the lower bound accepts or leaves the comparison open. -/
theorem above (hc : (P.env t).code = C) (K : Code sh C) (hw : (P.env t).window = 0)
    (hp : p < 2^32) (hρ : ∀ a ∈ ρ, a.1 < 52 ∨ 146 < a.1) (f : Arith l h b)
    (c : PTX.le (scaledAt b (sq l h 14).2) (cvt 32 p) = 0)
    (hs : Abs s 131
      ((125,u (PTX.le (scaledAt b (sq l h 14).2) (cvt 32 p)))::lowerRegs l h d b p ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 154
      (voted (if PTX.gt (scaledAt b (sq l h 14).1) (cvt 32 (next p)) = 1 then 1 else 2)
        d b p ρ) := by
  rw [c] at hs
  have r : Reach P t R M N s 131 _ := ⟨s,Lane.nil s,hs⟩
  have r := r.next fun _ hy => Block.fall hy hc (dest := 154) (K.get rfl) rfl
  have r : Reach P t R M N s 132 (lowerRegs l h d b p ρ) := r.next fun y hy =>
    ⟨y,Lane.nil y,trim hy
      [(122,u (cvt 64 (factor b))),(100,u (horn l h 5).1),(61,u 0),(56,u l),(57,u h)]
      ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩ (by white_keep) (low hρ)⟩
  have r := r.next fun _ hy => lower hc K hw hρ hp f hy
  by_cases e : PTX.gt (scaledAt b (sq l h 14).1) (cvt 32 (next p)) = 1
  · rw [e] at r
    rw [ite_eq_left e]
    have r := r.next fun _ hy => step hy hc hw (dst := 61) (ws := [1,2,1]) (v := 1)
      (K.get rfl) rfl ⟨by decide,by decide,by decide,trivial⟩ rfl rfl rfl (by decide)
    have r := r.next fun _ hy => Block.branch hy hc (dest := 154) (g := none) (K.get rfl) rfl
    obtain ⟨z,k,hz⟩ := r
    exact ⟨z,k,trim hz [(61,u 1)] ⟨rfl,trivial⟩ (by white_keep) (low hρ)⟩
  · rw [show PTX.gt (scaledAt b (sq l h 14).1) (cvt 32 (next p)) = 0 from
      fsetp_bit _ _ _ e] at r
    rw [ite_eq_right e]
    have r := r.next fun _ hy => step hy hc hw (dst := 61) (ws := [1,2,0]) (v := 2)
      (K.get rfl) rfl ⟨by decide,by decide,by decide,trivial⟩ rfl rfl rfl (by decide)
    have r := r.next fun _ hy => Block.branch hy hc (dest := 154) (g := none) (K.get rfl) rfl
    obtain ⟨z,k,hz⟩ := r
    exact ⟨z,k,trim hz [(61,u 2)] ⟨rfl,trivial⟩ (by white_keep) (low hρ)⟩

/-- Instructions 60 to 153 leave the outcome of `Double.PTX.test` in register 61: 0 for
`some false`, 1 for `some true` and 2 for `none`. The two guard paths hold for all
endpoint words. `Arith` is required only on the path that reaches the binary64
arithmetic, because a lane step cannot choose the bits of an unspecified NaN. -/
theorem test_run (hc : (P.env t).code = C) (K : Code sh C) (hw : (P.env t).window = 0)
    (hl : l < 2^64) (hh : h < 2^64) (hb : b < 2^32) (q : PrefixBits)
    (hρ : ∀ a ∈ ρ, a.1 < 52 ∨ 146 < a.1)
    (f : ¬(b = 16 ∨ ge64 l = 1) → lt64 h ≠ 0 → Arith l h b)
    (hs : Abs s 60 (loaded l h d b q.val ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 154 (voted (code (test l h b q)) d b q.val ρ) := by
  have hp : q.val < 2^32 := q.isLt.trans (by decide)
  rw [test_eq]
  by_cases g : b = 16 ∨ ge64 l = 1
  · rw [ite_eq_left g]
    exact reject hc K hw hl hb hρ g hs
  rw [ite_eq_right g]
  have r : Reach P t R M N s 60 _ := ⟨s,Lane.nil s,hs⟩
  have r := r.next fun _ hy => enter hc K hw hl hb hρ g hy
  by_cases w : lt64 h = 0
  · rw [ite_eq_left w,show code (if q.val = 0 then none else some false) =
      if q.val = 0 then 2 else 0 by split <;> rfl]
    exact r.next fun _ hy => wide hc K hw hh hp hρ w hy
  rw [ite_eq_right w]
  have w1 : lt64 h = 1 := by
    by_contra k
    exact w (fsetp_bit _ _ _ k)
  have fin := f g w
  have r := r.next fun _ hy => narrow hc K hw hh hρ w1 hy
  have r := r.next fun _ hy => taylor hc K hw hl hh hρ fin.fin hy
  have r := r.next fun _ hy => upper hc K hw hρ hb hp fin hy
  by_cases c : PTX.le (scaledAt b (sq l h 14).2) (cvt 32 q.val) = 1
  · rw [ite_eq_left c]
    exact r.next fun _ hy => below hc K hρ c hy
  rw [ite_eq_right c,show code (if PTX.gt (scaledAt b (sq l h 14).1)
    (cvt 32 (next q.val)) = 1 then some true else none) =
      if PTX.gt (scaledAt b (sq l h 14).1) (cvt 32 (next q.val)) = 1 then 1 else 2 by
        split <;> rfl]
  exact r.next fun _ hy => above hc K hw hp hρ fin (fsetp_bit _ _ _ c) hy

theorem code_lt (o : Option Bool) : code o < 2^32 := by
  rcases o with _ | _ | _ <;> decide

/-- The predicate of the first ballot holds exactly when the comparison is open. -/
theorem code_open (o : Option Bool) :
    (if code o = 2 then 1 else 0) = if o = none then 1 else 0 := by
  rcases o with _ | _ | _ <;> rfl

/-- The finiteness of the arithmetic path for the endpoint words of a magnitude. -/
theorem arith_ends (hs : sh ≤ 30) (hd : d < 2^64) (hb : b ≤ 16)
    (g : ¬(b = 16 ∨ ge64 (ends sh d).1 = 1))
    (w : lt64 (ends sh d).2 ≠ 0) : Arith (ends sh d).1 (ends sh d).2 b := by
  obtain ⟨sl,su,hle⟩ := separated hs d
  have pr := pair hs hd
  exact arith pr sl su hle (le_of_not_ge fun k => w ((guards pr.2).2.mpr k))
    (by have := fun e => g (Or.inl e); omega)

/-- A lane runs instructions 54 to 155 without a store. From the magnitude `d < 2^64` in
register 50, the bucket `b ≤ 16` in register 38 and the coin prefix in register 40 it
reaches the first ballot at 156. Register 61 holds the outcome of `Double.PTX.test` on
`Double.PTX.white d (22+sh)`: 0 to reject, 1 to accept and 2 to request the exact comparison.
Register 145 holds 1 exactly when the outcome is 2 and register 146 the full mask.
Registers outside 52 to 146 are kept. The statement has no hypothesis on the binary64
words, because the endpoint readings are separated, ordered and in range. -/
theorem filter (hc : (P.env t).code = C) (K : Code sh C) (hw : (P.env t).window = 0)
    (hs' : sh ≤ 30) (hd : d < 2^64) (hb : b ≤ 16) (q : PrefixBits)
    (hρ : ∀ a ∈ ρ, a.1 < 52 ∨ 146 < a.1)
    (hs : Abs s 54 (inputs d b q.val ρ)) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z 156 (outcome (code (test (ends sh d).1 (ends sh d).2 b q)) d b q.val ρ) := by
  have r : Reach P t R M N s 54 _ := ⟨s,Lane.nil s,hs⟩
  have r := r.next fun _ hy => convert hc K hw hs' hd hρ hy
  have r := r.next fun _ hy => test_run hc K hw (ends_lt sh d).1 (ends_lt sh d).2
    (hb.trans_lt (by decide)) q hρ (arith_ends hs' hd hb) hy
  exact r.next fun _ hy => ballot hc K hw (code_lt _) hρ hy

/-- The same run with the outcome of the filter of the white argument at distance `d`
and width `2^(22+sh)`, the real-number model of the MP12 comparison. -/
theorem filter_white (hc : (P.env t).code = C) (K : Code sh C) (hw : (P.env t).window = 0)
    (hs' : sh ≤ 30) (hd : d < 2^64) (hb : b ≤ 16) (q : PrefixBits)
    (hρ : ∀ a ∈ ρ, a.1 < 52 ∨ 146 < a.1)
    (hs : Abs s 54 (inputs d b q.val ρ)) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z 156 (outcome (code ((arg sh d).data.test b q)) d b q.val ρ) := by
  rw [← test_white hs' hd hb q]
  exact filter hc K hw hs' hd hb q hρ hs

/-- The listing of every shift carries the filter at its scale. -/
theorem listing_code (sh w : ℕ) : Code sh (White.listing sh w) := rfl

/-- Instructions 54 to 155 of the compiled white_kernel. -/
theorem white_filter {d : ℕ} (hc : (P.env t).code = white_kernel.body)
    (hw : (P.env t).window = 0)
    (hd : d < 2^64) (hb : b ≤ 16) (q : PrefixBits) (hρ : ∀ a ∈ ρ, a.1 < 52 ∨ 146 < a.1)
    (hs : Abs s 54 (inputs d b q.val ρ)) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z 156 (outcome (code ((arg 0 d).data.test b q)) d b q.val ρ) :=
  filter_white hc white_code hw (by decide) hd hb q hρ hs

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Filter

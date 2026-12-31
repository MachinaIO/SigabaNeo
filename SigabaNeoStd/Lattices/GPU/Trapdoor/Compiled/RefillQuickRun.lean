import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillQuickSquares

/-!
# Instructions 1027 to 1116 of decision_refill_kernel

Register 846 receives 0, 1 or 2 when `Double.PTX.test` at bucket zero rejects,
accepts or requests the exact comparison. The two guard paths hold for all
endpoint words. The arithmetic path needs `Finite`, because a lane step cannot
choose the bits of an unspecified NaN. Every register below 832 is kept.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill.Quick
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Lachesis.Float SigabaNeo.Lattices.GPU.Trapdoor
open SigabaNeo.Lattices.GPU.Trapdoor.Double SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst (Reach)
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst.FP

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {σ : Shape} {radix width : ℕ} {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {ρ : SymRegs} {l h c : ℕ}

/-- The live inputs σ of the filter at instruction 1027: the two endpoint words, the coin
prefix and the first coin word. -/
def inputs (σ : Shape) (l h c : ℕ) (ρ : SymRegs) : SymRegs :=
  (σ.reg 836,u l)::(σ.reg 842,u h)::(σ.reg 844,u (c / 2^38))::(σ.reg 830,u c)::ρ

/-- Registers on arrival at instruction 1117. -/
def outcome (σ : Shape) (v c : ℕ) (ρ : SymRegs) : SymRegs := (σ.reg 846,u v)::(σ.reg 830,u c)::ρ

/-- A lower endpoint of at least 64 rejects at instruction 1029. -/
theorem reject (hc : (P.env t).code = (σ.kernel radix width).body)
    (hw : (P.env t).window = 0) (hl : l < 2^64) (hρ : ∀ a ∈ ρ, a.1 < (σ.reg 832))
    (g : ge64 l = 1) (hs : Abs s (σ.pc 1027) (inputs σ l h c ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (σ.pc 1117) (outcome σ 0 c ρ) := by
  shapes σ <;>
  · have r : Reach P t R M N s (σ.pc 1027) _ := ⟨s,Lane.nil s,hs⟩
    have r := r.next fun _ hy => step hy hc hw (dst := σ.reg 845) (ws := [l,0x4050000000000000])
      (v := 1) rfl rfl ⟨hl,by decide,trivial⟩ rfl rfl g (by decide)
    have r := r.next fun _ hy => step hy hc hw (dst := σ.reg 846) (ws := [0]) (v := 0)
      rfl rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
    have r := r.next fun _ hy => Block.taken hy hc (dest := σ.pc 1117) (v := u 1) rfl rfl
        (by decide)
    obtain ⟨z,k,hz⟩ := r
    exact ⟨z,k,trim hz [(σ.reg 846,u 0)] ⟨rfl,trivial⟩ (by quick_keep) (low hρ)⟩

/-- A smaller lower endpoint falls through to the test of the upper one. -/
theorem enter (hc : (P.env t).code = (σ.kernel radix width).body)
    (hw : (P.env t).window = 0) (hl : l < 2^64) (hρ : ∀ a ∈ ρ, a.1 < (σ.reg 832))
    (g : ge64 l = 0) (hs : Abs s (σ.pc 1027) (inputs σ l h c ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (σ.pc 1030) (base σ l h c ρ) := by
  shapes σ <;>
  · have r : Reach P t R M N s (σ.pc 1027) _ := ⟨s,Lane.nil s,hs⟩
    have r := r.next fun _ hy => step hy hc hw (dst := σ.reg 845) (ws := [l,0x4050000000000000])
      (v := 0) rfl rfl ⟨hl,by decide,trivial⟩ rfl rfl g (by decide)
    have r := r.next fun _ hy => step hy hc hw (dst := σ.reg 846) (ws := [0]) (v := 0)
      rfl rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
    have r := r.next fun _ hy => Block.fall hy hc (dest := σ.pc 1117) rfl rfl
    obtain ⟨z,k,hz⟩ := r
    exact ⟨z,k,trim hz [(σ.reg 846,u 0),(σ.reg 836,u l),(σ.reg 842,u h),(σ.reg 844,u (c / 2^38))]
      ⟨rfl,rfl,rfl,rfl,trivial⟩ (by quick_keep) (low hρ)⟩

/-- An upper endpoint of at least 64, or an unordered one, decides by the prefix alone. -/
theorem wide (hc : (P.env t).code = (σ.kernel radix width).body)
    (hw : (P.env t).window = 0) (hh : h < 2^64) (hp : c < 2^64)
    (hρ : ∀ a ∈ ρ, a.1 < (σ.reg 832)) (w : lt64 h = 0) (hs : Abs s (σ.pc 1030) (base σ l h c ρ)) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z (σ.pc 1117) (outcome σ (if c / 2^38 = 0 then 2 else 0) c ρ) := by
  shapes σ <;>
  · have pl := prefix_lt hp
    have r : Reach P t R M N s (σ.pc 1030) _ := ⟨s,Lane.nil s,hs⟩
    have r := r.next fun _ hy => step hy hc hw (dst := σ.reg 847) (ws := [h,0x4050000000000000])
      (v := 0) rfl rfl ⟨hh,by decide,trivial⟩ rfl rfl w (by decide)
    have r := r.next fun _ hy => Block.fall hy hc (dest := σ.pc 1033) rfl rfl
    have r := r.next fun _ hy => Block.branch hy hc (dest := σ.pc 1115) (g := none) rfl rfl
    have r := r.next fun _ hy => step hy hc hw (dst := σ.reg 927) (ws := [c / 2^38,0])
      (v := if c / 2^38 = 0 then 1 else 0) rfl rfl ⟨pl.trans (by decide),by decide,trivial⟩
      rfl rfl (zeroTest pl) (by split <;> decide)
    have r := r.next fun _ hy => step hy hc hw (dst := σ.reg 846)
      (ws := [2,0,if c / 2^38 = 0 then 1 else 0])
      (v := if c / 2^38 = 0 then 2 else 0) rfl rfl
      ⟨by decide,by decide,by split <;> decide,trivial⟩ rfl rfl (DecisionFirst.FP.pick _)
          (by split <;> decide)
    obtain ⟨z,k,hz⟩ := r
    exact ⟨z,k,trim hz [(σ.reg 846,u (if c / 2^38 = 0 then 2 else 0))] ⟨rfl,trivial⟩
      (by quick_keep) (low hρ)⟩

/-- An upper endpoint below 64 enters the Taylor steps. -/
theorem narrow (hc : (P.env t).code = (σ.kernel radix width).body)
    (hw : (P.env t).window = 0) (hh : h < 2^64)
    (hρ : ∀ a ∈ ρ, a.1 < (σ.reg 832)) (w : lt64 h = 1) (hs : Abs s (σ.pc 1030) (base σ l h c ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (σ.pc 1033) (base σ l h c ρ) := by
  shapes σ <;>
  · have r : Reach P t R M N s (σ.pc 1030) _ := ⟨s,Lane.nil s,hs⟩
    have r := r.next fun _ hy => step hy hc hw (dst := σ.reg 847) (ws := [h,0x4050000000000000])
      (v := 1) rfl rfl ⟨hh,by decide,trivial⟩ rfl rfl w (by decide)
    have r := r.next fun _ hy => Block.taken hy hc (dest := σ.pc 1033) (v := u 1) rfl rfl
        (by decide)
    obtain ⟨z,k,hz⟩ := r
    exact ⟨z,k,trim hz [(σ.reg 846,u 0),(σ.reg 836,u l),(σ.reg 842,u h),(σ.reg 844,u (c / 2^38))]
      ⟨rfl,rfl,rfl,rfl,trivial⟩ (by quick_keep) (low hρ)⟩

/-- The scaled upper bound is at most the prefix: reject at instruction 1092. -/
theorem below (hc : (P.env t).code = (σ.kernel radix width).body)
    (hρ : ∀ a ∈ ρ, a.1 < (σ.reg 832))
    (d : PTX.le (scaled (sq l h 14).2) (cvt 32 (c / 2^38)) = 1)
    (hs : Abs s (σ.pc 1092)
      ((σ.reg 906,u (PTX.le (scaled (sq l h 14).2) (cvt 32 (c / 2^38))))::lowerRegs σ l h c ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (σ.pc 1117) (outcome σ 0 c ρ) := by
  shapes σ <;>
  · rw [d] at hs
    have r : Reach P t R M N s (σ.pc 1092) _ := ⟨s,Lane.nil s,hs⟩
    have r := r.next fun _ hy => Block.taken hy hc (dest := σ.pc 1117) (v := u 1) rfl rfl
        (by decide)
    obtain ⟨z,k,hz⟩ := r
    exact ⟨z,k,trim hz [(σ.reg 846,u 0)] ⟨rfl,trivial⟩ (by quick_keep) (low hρ)⟩

/-- Otherwise the lower bound accepts or leaves the comparison open. -/
theorem above (hc : (P.env t).code = (σ.kernel radix width).body)
    (hw : (P.env t).window = 0) (hp : c < 2^64)
    (hρ : ∀ a ∈ ρ, a.1 < (σ.reg 832)) (f : Finite l h)
    (d : PTX.le (scaled (sq l h 14).2) (cvt 32 (c / 2^38)) = 0)
    (hs : Abs s (σ.pc 1092)
      ((σ.reg 906,u (PTX.le (scaled (sq l h 14).2) (cvt 32 (c / 2^38))))::lowerRegs σ l h c ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (σ.pc 1117)
      (outcome σ (if PTX.gt (scaled (sq l h 14).1) (cvt 32 (next (c / 2^38))) = 1 then 1 else 2)
        c ρ) := by
  shapes σ <;>
  · rw [d] at hs
    have r : Reach P t R M N s (σ.pc 1092) _ := ⟨s,Lane.nil s,hs⟩
    have r := r.next fun _ hy => Block.fall hy hc (dest := σ.pc 1117) rfl rfl
    have r : Reach P t R M N s (σ.pc 1093) (lowerRegs σ l h c ρ) := r.next fun y hy =>
      ⟨y,Lane.nil y,trim hy
        [(σ.reg 885,u (horn l h 5).1),(σ.reg 846,u 0),(σ.reg 836,u l),(σ.reg 842,u h),(σ.reg 844,u
            (c / 2^38))]
        ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩ (by quick_keep) (low hρ)⟩
    have r := r.next fun _ hy => lower hc hw hρ hp f hy
    by_cases e : PTX.gt (scaled (sq l h 14).1) (cvt 32 (next (c / 2^38))) = 1
    · rw [e] at r
      rw [ite_eq_left e]
      have r := r.next fun _ hy => step hy hc hw (dst := σ.reg 846) (ws := [1,2,1]) (v := 1)
        rfl rfl ⟨by decide,by decide,by decide,trivial⟩ rfl rfl rfl (by decide)
      have r := r.next fun _ hy => Block.branch hy hc (dest := σ.pc 1117) (g := none) rfl rfl
      obtain ⟨z,k,hz⟩ := r
      exact ⟨z,k,trim hz [(σ.reg 846,u 1)] ⟨rfl,trivial⟩ (by quick_keep) (low hρ)⟩
    · rw [show PTX.gt (scaled (sq l h 14).1) (cvt 32 (next (c / 2^38))) = 0 from
        fsetp_bit _ _ _ e] at r
      rw [ite_eq_right e]
      have r := r.next fun _ hy => step hy hc hw (dst := σ.reg 846) (ws := [1,2,0]) (v := 2)
        rfl rfl ⟨by decide,by decide,by decide,trivial⟩ rfl rfl rfl (by decide)
      have r := r.next fun _ hy => Block.branch hy hc (dest := σ.pc 1117) (g := none) rfl rfl
      obtain ⟨z,k,hz⟩ := r
      exact ⟨z,k,trim hz [(σ.reg 846,u 2)] ⟨rfl,trivial⟩ (by quick_keep) (low hρ)⟩

/-- Instructions 1027 to 1116 leave the outcome σ of `Double.PTX.test` in register 846:
0 for `some false`, 1 for `some true` and 2 for `none`. Registers below 832 are kept.
`Finite` is required only on the path that reaches the binary64 arithmetic. -/
theorem run (hc : (P.env t).code = (σ.kernel radix width).body)
    (hw : (P.env t).window = 0) (hl : l < 2^64) (hh : h < 2^64) (hp : c < 2^64)
    (q : PrefixBits) (hq : c / 2^38 = q.val)
    (hρ : ∀ a ∈ ρ, a.1 < (σ.reg 832)) (f : ge64 l ≠ 1 → lt64 h ≠ 0 → Finite l h)
    (hs : Abs s (σ.pc 1027) (inputs σ l h c ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (σ.pc 1117) (outcome σ (code (test l h 0 q)) c ρ) := by
  rw [DecisionFirst.FP.test_eq,← hq]
  by_cases g : ge64 l = 1
  · rw [ite_eq_left g]
    exact reject hc hw hl hρ g hs
  rw [ite_eq_right g]
  have r : Reach P t R M N s (σ.pc 1027) _ := ⟨s,Lane.nil s,hs⟩
  have r := r.next fun _ hy => enter hc hw hl hρ (fsetp_bit _ _ _ g) hy
  by_cases w : lt64 h = 0
  · rw [ite_eq_left w,show code (if c / 2^38 = 0 then none else some false) =
      if c / 2^38 = 0 then 2 else 0 by split <;> rfl]
    exact r.next fun _ hy => wide hc hw hh hp hρ w hy
  rw [ite_eq_right w]
  have w1 : lt64 h = 1 := by
    by_contra k
    exact w (fsetp_bit _ _ _ k)
  have fin := f g w
  have r := r.next fun _ hy => narrow hc hw hh hρ w1 hy
  have r := r.next fun _ hy => taylor hc hw hl hh hρ fin hy
  have r := r.next fun _ hy => upper hc hw hρ hp fin hy
  by_cases d : PTX.le (scaled (sq l h 14).2) (cvt 32 (c / 2^38)) = 1
  · rw [ite_eq_left d]
    exact r.next fun _ hy => below hc hρ d hy
  rw [ite_eq_right d,show code (if PTX.gt (scaled (sq l h 14).1) (cvt 32 (next (c / 2^38))) = 1
    then some true else none) =
      if PTX.gt (scaled (sq l h 14).1) (cvt 32 (next (c / 2^38))) = 1 then 1 else 2 by
        split <;> rfl]
  exact r.next fun _ hy => above hc hw hp hρ fin (fsetp_bit _ _ _ d) hy

/-- The same statement for endpoint words with exact readings in the range of
`Double.PTX.test_eq`: both readings are zero or at least `2^-195`, and ordered. -/
theorem run_of_pair {lo hi : ℝ} (hc : (P.env t).code = (σ.kernel radix width).body)
    (hw : (P.env t).window = 0) (hl : l < 2^64) (hh : h < 2^64) (hp : c < 2^64)
    (q : PrefixBits) (hq : c / 2^38 = q.val)
    (hρ : ∀ a ∈ ρ, a.1 < (σ.reg 832)) (words : Pair (l,h) (lo,hi)) (sl : Separated lo)
    (sh : Separated hi) (hle : lo ≤ hi) (hs : Abs s (σ.pc 1027) (inputs σ l h c ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (σ.pc 1117) (outcome σ (code (test l h 0 q)) c ρ) :=
  run hc hw hl hh hp q hq hρ (fun _ w => finite words sl sh hle
    (le_of_not_ge fun k => w ((guards words.2).2.mpr k))) hs

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill.Quick

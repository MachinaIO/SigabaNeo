import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionFPSquares

/-!
# Instructions 876 to 963 of decision_first_kernel

Register 769 receives 0, 1 or 2 when `Double.PTX.test` at bucket zero rejects,
accepts or requests the exact comparison. The two guard paths hold for all
endpoint words. The arithmetic path needs `Finite`, because a lane step cannot
choose the bits of an unspecified NaN.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst.FP
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Lachesis.Float SigabaNeo.Lattices.GPU.Trapdoor
open SigabaNeo.Lattices.GPU.Trapdoor.Double SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {radix width : ℕ}
variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {ρ : SymRegs} {l h p : ℕ}

/-- The live inputs of the filter at instruction 876. -/
def inputs (l h p : ℕ) (ρ : SymRegs) : SymRegs := (758,u l)::(764,u h)::(767,u p)::ρ

/-- A lower endpoint of at least 64 rejects at instruction 878. -/
theorem reject (hc : (P.env t).code = (kernel radix width).body)
    (hw : (P.env t).window = 0) (hl : l < 2^64) (hρ : ∀ a ∈ ρ, a.1 < 758)
    (g : ge64 l = 1) (hs : Abs s 876 (inputs l h p ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 964 ((769,u 0)::ρ) := by
  have r : Reach P t R M N s 876 _ := ⟨s,Lane.nil s,hs⟩
  have r := r.next fun _ hy => step hy hc hw (dst := 768) (ws := [l,0x4050000000000000])
    (v := 1) rfl rfl ⟨hl,by decide,trivial⟩ rfl rfl g (by decide)
  have r := r.next fun _ hy => step hy hc hw (dst := 769) (ws := [0]) (v := 0)
    rfl rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => Block.taken hy hc (dest := 964) (v := u 1) rfl rfl (by decide)
  obtain ⟨z,k,hz⟩ := r
  exact ⟨z,k,prune hz [(769,u 0)] ⟨rfl,trivial⟩ (by fp_frame) hρ⟩

/-- A smaller lower endpoint falls through to the test of the upper one. -/
theorem enter (hc : (P.env t).code = (kernel radix width).body)
    (hw : (P.env t).window = 0) (hl : l < 2^64) (hρ : ∀ a ∈ ρ, a.1 < 758)
    (g : ge64 l = 0) (hs : Abs s 876 (inputs l h p ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 879 (base l h p ρ) := by
  have r : Reach P t R M N s 876 _ := ⟨s,Lane.nil s,hs⟩
  have r := r.next fun _ hy => step hy hc hw (dst := 768) (ws := [l,0x4050000000000000])
    (v := 0) rfl rfl ⟨hl,by decide,trivial⟩ rfl rfl g (by decide)
  have r := r.next fun _ hy => step hy hc hw (dst := 769) (ws := [0]) (v := 0)
    rfl rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => Block.fall hy hc (dest := 964) rfl rfl
  obtain ⟨z,k,hz⟩ := r
  exact ⟨z,k,prune hz [(769,u 0),(758,u l),(764,u h),(767,u p)]
    ⟨rfl,rfl,rfl,rfl,trivial⟩ (by fp_frame) hρ⟩

theorem zeroTest (hp : p < 2^32) :
    (AluOp.setp .eq 32 true).apply [p,0] = if p = 0 then 1 else 0 := by
  rw [alu_setp_eq_32,Nat.mod_eq_of_lt hp]
  rfl

theorem pick (p : ℕ) :
    AluOp.selp.apply [2,0,if p = 0 then 1 else 0] = if p = 0 then 2 else 0 := by
  by_cases e : p = 0 <;> simp [e,AluOp.apply]

/-- An upper endpoint of at least 64, or an unordered one, decides by the prefix alone. -/
theorem wide (hc : (P.env t).code = (kernel radix width).body)
    (hw : (P.env t).window = 0) (hh : h < 2^64) (hp : p < 2^32)
    (hρ : ∀ a ∈ ρ, a.1 < 758) (w : lt64 h = 0) (hs : Abs s 879 (base l h p ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 964 ((769,u (if p = 0 then 2 else 0))::ρ) := by
  have r : Reach P t R M N s 879 _ := ⟨s,Lane.nil s,hs⟩
  have r := r.next fun _ hy => step hy hc hw (dst := 770) (ws := [h,0x4050000000000000])
    (v := 0) rfl rfl ⟨hh,by decide,trivial⟩ rfl rfl w (by decide)
  have r := r.next fun _ hy => Block.fall hy hc (dest := 882) rfl rfl
  have r := r.next fun _ hy => Block.branch hy hc (dest := 962) (g := none) rfl rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 848) (ws := [p,0])
    (v := if p = 0 then 1 else 0) rfl rfl ⟨hp.trans (by decide),by decide,trivial⟩ rfl rfl
    (zeroTest hp) (by split <;> decide)
  have r := r.next fun _ hy => step hy hc hw (dst := 769) (ws := [2,0,if p = 0 then 1 else 0])
    (v := if p = 0 then 2 else 0) rfl rfl ⟨by decide,by decide,by split <;> decide,trivial⟩
    rfl rfl (pick p) (by split <;> decide)
  obtain ⟨z,k,hz⟩ := r
  exact ⟨z,k,prune hz [(769,u (if p = 0 then 2 else 0))] ⟨rfl,trivial⟩ (by fp_frame) hρ⟩

/-- An upper endpoint below 64 enters the Taylor steps. -/
theorem narrow (hc : (P.env t).code = (kernel radix width).body)
    (hw : (P.env t).window = 0) (hh : h < 2^64)
    (hρ : ∀ a ∈ ρ, a.1 < 758) (w : lt64 h = 1) (hs : Abs s 879 (base l h p ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 882 (base l h p ρ) := by
  have r : Reach P t R M N s 879 _ := ⟨s,Lane.nil s,hs⟩
  have r := r.next fun _ hy => step hy hc hw (dst := 770) (ws := [h,0x4050000000000000])
    (v := 1) rfl rfl ⟨hh,by decide,trivial⟩ rfl rfl w (by decide)
  have r := r.next fun _ hy => Block.taken hy hc (dest := 882) (v := u 1) rfl rfl (by decide)
  obtain ⟨z,k,hz⟩ := r
  exact ⟨z,k,prune hz [(769,u 0),(758,u l),(764,u h),(767,u p)]
    ⟨rfl,rfl,rfl,rfl,trivial⟩ (by fp_frame) hρ⟩

/-- The scaled upper bound is at most the prefix: reject at instruction 941. -/
theorem below (hc : (P.env t).code = (kernel radix width).body)
    (hρ : ∀ a ∈ ρ, a.1 < 758) (c : PTX.le (scaled (sq l h 14).2) (cvt 32 p) = 1)
    (hs : Abs s 941 ((829,u (PTX.le (scaled (sq l h 14).2) (cvt 32 p)))::lowerRegs l h p ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 964 ((769,u 0)::ρ) := by
  rw [c] at hs
  have r : Reach P t R M N s 941 _ := ⟨s,Lane.nil s,hs⟩
  have r := r.next fun _ hy => Block.taken hy hc (dest := 964) (v := u 1) rfl rfl (by decide)
  obtain ⟨z,k,hz⟩ := r
  exact ⟨z,k,prune hz [(769,u 0)] ⟨rfl,trivial⟩ (by fp_frame) hρ⟩

/-- Otherwise the lower bound accepts or leaves the comparison open. -/
theorem above (hc : (P.env t).code = (kernel radix width).body)
    (hw : (P.env t).window = 0) (hp : p < 2^32)
    (hρ : ∀ a ∈ ρ, a.1 < 758) (f : Finite l h)
    (c : PTX.le (scaled (sq l h 14).2) (cvt 32 p) = 0)
    (hs : Abs s 941 ((829,u (PTX.le (scaled (sq l h 14).2) (cvt 32 p)))::lowerRegs l h p ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 964
      ((769,u (if PTX.gt (scaled (sq l h 14).1) (cvt 32 (next p)) = 1 then 1 else 2))::ρ) := by
  rw [c] at hs
  have r : Reach P t R M N s 941 _ := ⟨s,Lane.nil s,hs⟩
  have r := r.next fun _ hy => Block.fall hy hc (dest := 964) rfl rfl
  have r : Reach P t R M N s 942 (lowerRegs l h p ρ) := r.next fun y hy =>
    ⟨y,Lane.nil y,prune hy [(808,u (horn l h 5).1),(769,u 0),(758,u l),(764,u h),(767,u p)]
      ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩ (by fp_frame) hρ⟩
  have r := r.next fun _ hy => lower hc hw hρ hp f hy
  by_cases d : PTX.gt (scaled (sq l h 14).1) (cvt 32 (next p)) = 1
  · rw [d] at r
    rw [ite_eq_left d]
    have r := r.next fun _ hy => step hy hc hw (dst := 769) (ws := [1,2,1]) (v := 1)
      rfl rfl ⟨by decide,by decide,by decide,trivial⟩ rfl rfl rfl (by decide)
    have r := r.next fun _ hy => Block.branch hy hc (dest := 964) (g := none) rfl rfl
    obtain ⟨z,k,hz⟩ := r
    exact ⟨z,k,prune hz [(769,u 1)] ⟨rfl,trivial⟩ (by fp_frame) hρ⟩
  · rw [show PTX.gt (scaled (sq l h 14).1) (cvt 32 (next p)) = 0 from fsetp_bit _ _ _ d] at r
    rw [ite_eq_right d]
    have r := r.next fun _ hy => step hy hc hw (dst := 769) (ws := [1,2,0]) (v := 2)
      rfl rfl ⟨by decide,by decide,by decide,trivial⟩ rfl rfl rfl (by decide)
    have r := r.next fun _ hy => Block.branch hy hc (dest := 964) (g := none) rfl rfl
    obtain ⟨z,k,hz⟩ := r
    exact ⟨z,k,prune hz [(769,u 2)] ⟨rfl,trivial⟩ (by fp_frame) hρ⟩

/-- Instructions 876 to 963 leave the outcome of `Double.PTX.test` in register 769:
0 for `some false`, 1 for `some true` and 2 for `none`. Registers below 758 are kept.
`Finite` is required only on the path that reaches the binary64 arithmetic. -/
theorem run (hc : (P.env t).code = (kernel radix width).body)
    (hw : (P.env t).window = 0) (hl : l < 2^64) (hh : h < 2^64) (q : PrefixBits)
    (hρ : ∀ a ∈ ρ, a.1 < 758) (f : ge64 l ≠ 1 → lt64 h ≠ 0 → Finite l h)
    (hs : Abs s 876 (inputs l h q.val ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 964 ((769,u (code (test l h 0 q)))::ρ) := by
  have hp : q.val < 2^32 := q.isLt.trans (by decide)
  rw [test_eq]
  by_cases g : ge64 l = 1
  · rw [ite_eq_left g]
    exact reject hc hw hl hρ g hs
  rw [ite_eq_right g]
  have r : Reach P t R M N s 876 _ := ⟨s,Lane.nil s,hs⟩
  have r := r.next fun _ hy => enter hc hw hl hρ (fsetp_bit _ _ _ g) hy
  by_cases w : lt64 h = 0
  · rw [ite_eq_left w,show code (if q.val = 0 then none else some false) =
      if q.val = 0 then 2 else 0 by split <;> rfl]
    exact r.next fun _ hy => wide hc hw hh hp hρ w hy
  rw [ite_eq_right w]
  have w1 : lt64 h = 1 := by
    by_contra k
    exact w (fsetp_bit _ _ _ k)
  have fin := f g w
  have r := r.next fun _ hy => narrow hc hw hh hρ w1 hy
  have r := r.next fun _ hy => taylor hc hw hl hh hρ fin hy
  have r := r.next fun _ hy => upper hc hw hρ hp fin hy
  by_cases c : PTX.le (scaled (sq l h 14).2) (cvt 32 q.val) = 1
  · rw [ite_eq_left c]
    exact r.next fun _ hy => below hc hρ c hy
  rw [ite_eq_right c,show code (if PTX.gt (scaled (sq l h 14).1) (cvt 32 (next q.val)) = 1
    then some true else none) =
      if PTX.gt (scaled (sq l h 14).1) (cvt 32 (next q.val)) = 1 then 1 else 2 by split <;> rfl]
  exact r.next fun _ hy => above hc hw hp hρ fin (fsetp_bit _ _ _ c) hy

/-- The same statement for endpoint words with exact readings in the range of
`Double.PTX.test_eq`: both readings are zero or at least `2^-195`, and ordered. -/
theorem run_of_pair {lo hi : ℝ} (hc : (P.env t).code = (kernel radix width).body)
    (hw : (P.env t).window = 0) (hl : l < 2^64) (hh : h < 2^64) (q : PrefixBits)
    (hρ : ∀ a ∈ ρ, a.1 < 758) (words : Pair (l,h) (lo,hi)) (sl : Separated lo)
    (sh : Separated hi) (hle : lo ≤ hi) (hs : Abs s 876 (inputs l h q.val ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 964 ((769,u (code (test l h 0 q)))::ρ) :=
  run hc hw hl hh q hρ (fun _ w => finite words sl sh hle
    (le_of_not_ge fun k => w ((guards words.2).2.mpr k))) hs

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst.FP

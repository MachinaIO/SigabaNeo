import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WideLoop
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RootSeed

/-!
# Computing both Shoup constants in the roots kernel
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Roots
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open WideDivision

theorem valid_seed (aux : Bool) : valid (2*modulus aux) (seed aux) := by
  cases aux
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩

def site (scale : Bool) : Site := if scale then .scale else .power

def touched (scale : Bool) (r : ℕ) : Bool :=
  (site scale).uses r || (if scale then 533 ≤ r && r ≤ 535 else 312 ≤ r && r ≤ 314)

def beforeDivision (scale : Bool) (d k w : UInt64) : SymRegs :=
  if scale then [(316,0),(80,0),(182,d),(325,w),(326,0),(393,k)]
  else [(63,0),(77,w),(78,0),(79,d),(80,0),(171,k)]

def afterDivision (scale : Bool) (d z : UInt64) : SymRegs :=
  if scale then [(535,z)] else [(314,z),(79,d),(80,0),(182,d)]

theorem initDivision (scale : Bool) (d k w : ℕ) :
    Segment roots_kernel.body (touched scale) (if scale then 515 else 198) (site scale).start
      (beforeDivision scale (u d) (u k) (u w))
      ((site scale).initial (WideDivision.window d k 0 0 0 0) 0 0 (u w)) := by
  cases scale <;> exact ⟨rfl,by live,rfl⟩

theorem packDivision (scale : Bool) (d k a b c : ℕ) :
    Segment roots_kernel.body (touched scale) ((site scale).finish+1) (if scale then 735 else 419)
      ((site scale).leave (WideDivision.window d k 96 a 0 0) (u b) 0 (u c))
      (afterDivision scale (u d) (insert64 (low32 (u a)) (low32 (u b)) 32 32)) := by
  cases scale <;> exact ⟨rfl,by live,rfl⟩

theorem join {a b : ℕ} (ha : a < 2^32) (hb : b < 2^32) :
    insert64 (low32 (u a)) (low32 (u b)) 32 32 = u (a*2^32+b) := by
  rw [drop_word ha,drop_word hb]
  change u (joinBits 32 (u a).toNat (u b).toNat % 2^64) = _
  rw [word_val ha,word_val hb,joinBits,Nat.mod_eq_of_lt hb,Nat.mul_comm _ a,
    Nat.mod_eq_of_lt (by omega : a*2^32+b < 2^64)]

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {ρ : SymRegs} {z : Thread} {w : ℕ}

theorem quotient (code : (P.env t).code = roots_kernel.body) (win : (P.env t).window = 0)
    (scale aux : Bool) (keep : ∀ r ∈ ρ, touched scale r.1 = false)
    (hw : w < modulus aux)
    (h : Abs z (if scale then 515 else 198)
      (beforeDivision scale (u (2*modulus aux)) (u (seed aux)) (u (2*w)) ++ ρ)) :
    ∃ y, Lane P t R M N z y blank ∧ Abs y (if scale then 735 else 419)
      (afterDivision scale (u (2*modulus aux)) (u (Transform.shoup64 w (modulus aux))) ++ ρ) := by
  let d := 2*modulus aux
  have hv := valid_seed aux
  have hd := valid_lt hv
  have hp : modulus aux < 2^31 := by cases aux <;> decide
  have hz : 0 < 2^32 := by decide
  have fit : 2*w < 2^32 := by omega
  have frame : ∀ r ∈ ρ, (site scale).uses r.1 = false := by
    intro r hr
    exact (Bool.or_eq_false_iff.mp (keep r hr)).1
  have eq : (P.env t).code = (site scale).code := by cases scale <;> exact code
  obtain ⟨m,l,hm⟩ := (initDivision scale d (seed aux) (2*w)).run
    (R := R) (M := M) (N := N) code win keep h
  obtain ⟨m',l',hm'⟩ := four (R := R) (M := M) (N := N) eq win frame hv hz fit hz hz hm
  let r := rest d 0 (2*w)
  let r' := rest d r 0
  have r0 : rest d 0 0 = 0 := by simp [rest]
  change Abs m' _ ((site scale).leave
    (WideDivision.window d (seed aux) 96 (part d (rest d (rest d 0 0) (2*w)) 0) 0 0)
    _ _ _ ++ ρ) at hm'
  simp only [r0] at hm'
  obtain ⟨y,ly,hy⟩ := (packDivision scale d (seed aux) (part d r 0)
    (part d r' 0) (rest d r' 0)).run (R := R) (M := M) (N := N) code win keep hm'
  have hr := rest_lt (positive hv) 0 (2*w)
  have hr' := rest_lt (positive hv) r 0
  have high : part d r 0 < 2^32 := part_lt hr hz
  have low : part d r' 0 < 2^32 := part_lt hr' hz
  have e : part d r 0 * 2^32 + part d r' 0 = Transform.shoup64 w (modulus aux) := shoup hw hp
  rw [join high low,e] at hy
  exact ⟨y,l.before (l'.before ly),hy⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Roots

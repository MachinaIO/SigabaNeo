import SigabaNeoStd.GPU.PTX.Block.MaximumGrid
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeUniform
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.UniformWords

/-!
# Short-circuit rejection in a compiled lane

A window skips the remaining loads at the first acceptable word. With
no acceptable word it branches to its own out-of-line failure block.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Maximum SigabaNeo.Lattices.Trapdoor.MP12.Stream

variable {T : Type} {P : Machine T} {t : T} {R W : WriteSet} {M N : Mem}
  {s z : Thread} {ρ σ τ : SymRegs} {pc yes no next pc' n k q r p : ℕ}
  {C : List PInstr} {w : Word} {H : Thread → Prop}

/-- The word before reciprocal multiplication. -/
def accepted (q : ℕ) : (k : ℕ) → Words64 k → Option Coin
  | 0, _ => none
  | k+1, v =>
    if (v 0).val < (2^64-1)/q*q then some (v 0) else accepted q k (Fin.tail v)

theorem accepted_eq (q : ℕ) [NeZero q] (k : ℕ) (v : Words64 k) :
    (accepted q k v).map (fun x => Fin.ofNat q x.val) = Layout.uniform q k v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [accepted,Layout.uniform]
    split
    · rfl
    · exact ih _

def Jump (P : Machine T) (t : T) (R : WriteSet) (M N : Mem) (pc : ℕ)
    (ρ : SymRegs) (next : ℕ) (σ : SymRegs) :=
  ∀ s, Abs s pc ρ → ∃ z, Lane P t R M N s z blank ∧ Abs z next σ

theorem Jump.skip (hc : (P.env t).code = C) (eq : C[pc]? = some (none,.bra next)) :
    Jump P t R M N pc ρ next ρ :=
  fun _ hs => branch hs hc eq rfl

theorem Jump.same : Jump P t R M N pc ρ pc ρ := fun s h => ⟨s,.nil _,h⟩

theorem Jump.thenPath (head : Jump P t R M N pc ρ next σ)
    (tail : ∀ z, Abs z next σ → Path P t w R M N H z W n)
    (hs : Abs s pc ρ) : Path P t w R M N H s W n := by
  obtain ⟨z,h,hz⟩ := head s hs
  exact .before h (tail z hz)

def Probe (P : Machine T) (t : T) (R : WriteSet) (M N : Mem)
    (ρ : SymRegs) (pc yes no r q : ℕ) (x : Coin) :=
  if x.val < (2^64-1)/q*q then Jump P t R M N pc ρ yes ((r,coin x)::ρ)
  else Jump P t R M N pc ρ no ρ

def flag (q : ℕ) (x : Coin) (invert : Bool) : UInt64 :=
  if x.val < (2^64-1)/q*q then if invert then 0 else 1 else if invert then 1 else 0

theorem Probe.checked (hc : (P.env t).code = C) (hw : (P.env t).window = 0)
    (p : ℕ) (inv : Bool) (x : Coin)
    (len : ((C.drop pc).take 2).length = 2)
    (ok : check (P.env t) R M N ((C.drop pc).take 2) ρ [coin x] []
      (fun σ => Live σ ((p,flag q x inv)::(r,coin x)::ρ)))
    (br : C[pc+2]? = some (some (p,true),.bra (if inv then no else yes)))
    (fallthru : pc+3 = (if inv then yes else no))
    (rel : Live ((p,1)::(r,coin x)::ρ) ((r,coin x)::ρ))
    (rel' : Live ((p,0)::(r,coin x)::ρ) ((r,coin x)::ρ))
    (old : Live ((r,coin x)::ρ) ρ) :
    Probe P t R M N ρ pc yes no r q x := by
  have prep := fun s (hs : Abs s pc ρ) => straight hs hc hw 2 [coin x]
    ((p,flag q x inv)::(r,coin x)::ρ) len ok
  unfold Probe
  split <;> rename_i h <;> intro s hs <;> obtain ⟨u,h₁,hu⟩ := prep s hs <;>
    cases inv <;> simp only [flag,h,↓reduceIte,Bool.false_eq_true] at hu br fallthru
  · obtain ⟨z,h₂,hz⟩ := taken (R := R) (M := M) (N := N) hu hc br
      (v := 1) (by simp [look]) (by decide)
    exact ⟨z,h₁.before h₂,hz.sub rel.sub⟩
  · obtain ⟨z,h₂,hz⟩ := fall (R := R) (M := M) (N := N) hu hc br (by simp [look])
    rw [← fallthru]
    exact ⟨z,h₁.before h₂,hz.sub rel'.sub⟩
  · obtain ⟨z,h₂,hz⟩ := fall (R := R) (M := M) (N := N) hu hc br (by simp [look])
    rw [← fallthru]
    exact ⟨z,h₁.before h₂,(hz.sub rel'.sub).sub old.sub⟩
  · obtain ⟨z,h₂,hz⟩ := taken (R := R) (M := M) (N := N) hu hc br
      (v := 1) (by simp [look]) (by decide)
    exact ⟨z,h₁.before h₂,(hz.sub rel.sub).sub old.sub⟩

def Scan (P : Machine T) (t : T) (R : WriteSet) (M N : Mem)
    (ρ : SymRegs) (pc yes no r q : ℕ) {k : ℕ} (v : Words64 k) :=
  match accepted q k v with
  | some x => Jump P t R M N pc ρ yes ((r,coin x)::ρ)
  | none => Jump P t R M N pc ρ no ρ

theorem Scan.cons {v : Words64 (k+1)}
    (head : Probe P t R M N ρ pc yes next r q (v 0))
    (tail : Scan P t R M N ρ next yes no r q (Fin.tail v)) :
    Scan P t R M N ρ pc yes no r q v := by
  unfold Scan at *
  unfold Probe at head
  rw [accepted]
  by_cases h : (v 0).val < (2^64-1)/q*q
  · rw [ite_eq_left h] at head ⊢
    exact head
  · rw [ite_eq_right h] at head ⊢
    cases ha : accepted q k (Fin.tail v) <;> rw [ha] at tail <;>
      intro s hs <;> obtain ⟨u,h₁,hu⟩ := head s hs <;>
      obtain ⟨z,h₂,hz⟩ := tail u hu <;> exact ⟨z,h₁.before h₂,hz⟩

theorem Scan.nil {v : Words64 0} (jump : Jump P t R M N pc ρ no ρ) :
    Scan P t R M N ρ pc yes no r q v := jump

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform

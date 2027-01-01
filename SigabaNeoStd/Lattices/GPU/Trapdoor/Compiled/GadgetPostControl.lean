import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetPostRow

/-!
# Row indexing and common bound check for the two output loops
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Post
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

open Entry (Params Id machine launch coeff rows Active Bounded)
open WorkLayout (pitch)
open LiftFix (lo)

variable {p : Params} {t : Id p} {s z : Thread} {ρ : SymRegs} {R W : WriteSet}
    {M N : Mem} {i x : ℕ} {d : ℤ}

/-- Bytes touched by the first k iterations of a row loop. -/
def prefixRows (row : ℕ → WriteSet) (k : ℕ) : WriteSet := fun l => ∃ i < k, row i l

theorem prefix_zero {row : ℕ → WriteSet} : (blank : WriteSet) = prefixRows row 0 :=
  funext fun _ => propext ⟨False.elim,fun ⟨_,h,_⟩ => absurd h (Nat.not_lt_zero _)⟩

theorem prefix_succ {row : ℕ → WriteSet} {k : ℕ} : (fun l => prefixRows row k l ∨ row k l) = prefixRows row (k+1) := by
  funext l
  refine propext ⟨?_,?_⟩
  · rintro (⟨i,hi,h⟩ | h)
    · exact ⟨i,by omega,h⟩
    · exact ⟨k,by omega,h⟩
  · rintro ⟨i,hi,h⟩
    by_cases e : i = k
    · subst e
      exact .inr h
    · exact .inl ⟨i,by omega,h⟩

/-- Both loops advance by a row of 1024 coefficients. -/
theorem advance_word (h : i < p.width) (hw : p.width ≤ 60) :
    low32 (u (1024*i)+u 1024) = u (1024*(i+1)) := by
  rw [Read.sumWord (by omega),Nat.mul_succ]

theorem compare (h : i < p.width) (hw : p.width ≤ 60) :
    (if (low32 (u i+u 1)).toNat % 2^32 < (u p.width).toNat % 2^32
      then (1 : UInt64) else 0) = if i+1 < p.width then 1 else 0 := by
  rw [Read.sumWord (by omega),toNat_ofNat_lt (by omega),toNat_ofNat_lt (by omega),
    Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

theorem repeatIf {pc r dest : ℕ}
    (free : ∀ a ∈ ρ, a.1 ≠ r)
    (jump : (kernel p.base p.width).body[pc]? = some (some (r,true),.bra dest))
    (hs : Abs s pc ((r,if i < p.width then 1 else 0)::ρ)) :
    ∃ z, Lane (machine p) t blank M N s z blank ∧
      Abs z (if i < p.width then dest else pc+1) ρ := by
  have sub (v : UInt64) : ∀ a b, look ρ a = some b → look ((r,v)::ρ) a = some b := by
    intro a b e
    obtain ⟨x,hx,eq⟩ := Sum.DecisionFirst.FP.look_mem e
    have ne : Nat.beq r a = false := by
      cases hb : Nat.beq r a
      · rfl
      · exact (free x hx (eq.trans (Nat.eq_of_beq_eq_true hb).symm)).elim
    rw [look,ne]
    exact e
  by_cases more : i < p.width
  · rw [ite_eq_left more] at hs ⊢
    obtain ⟨z,l,hz⟩ := taken (R := blank) (M := M) (N := N) (v := 1) hs
      (Entry.code t) jump (by rw [look,Nat.beq_refl]; rfl) (by decide)
    exact ⟨z,l,hz.sub (sub _)⟩
  · rw [ite_eq_right more] at hs ⊢
    obtain ⟨z,l,hz⟩ := fall (R := blank) (M := M) (N := N) hs
      (Entry.code t) jump (by rw [look,Nat.beq_refl]; rfl)
    exact ⟨z,l,hz.sub (sub _)⟩

theorem advance (a : Data t M N) (h : i < p.width) (hs : Abs s 127 (pointers t i)) :
    ∃ z, Lane (machine p) t blank M N s z blank ∧
      Abs z (if i+1 < p.width then 82 else 132) (pointers t (i+1)) := by
  have hw := a.width
  have act := a.act
  have step : low32 (u (Row.word t i)+u 1024) = u (Row.word t (i+1)) := by
    unfold Active Entry.degree at act
    unfold Row.word rows
    rw [Read.sumWord (by omega)]
    congr 1
  obtain ⟨y,l,hy⟩ := straight (R := blank) (M := M) (N := N) hs (Entry.code t)
    (Entry.window t) 4 [] ((112,if i+1 < p.width then 1 else 0)::pointers t (i+1)) rfl
    ⟨congrArg some (compare h hw),congrArg some step,congrArg some (advance_word h hw),
      congrArg some (Read.nextWord (by omega)),by live⟩
  obtain ⟨z,m,hz⟩ := repeatIf (t := t) (M := M) (N := N) (r := 112) (pc := 131)
    (dest := 82) (ρ := pointers t (i+1)) (i := i+1) (by simp [pointers,bases]) rfl hy
  exact ⟨z,l.before m,hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Post

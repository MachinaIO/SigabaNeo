import SigabaNeoStd.Lattices.GPU.Run.Automorphism.Device

namespace SigabaNeo.Lattices.GPU.Automorphism
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

/-! nvcc checks the high halves of both operands before choosing
the narrow or wide remainder. This branch pair occurs twice. -/

def test (a b : UInt64) : UInt64 :=
  if ((a ||| b) &&& 18446744069414584320) = 0 then 1 else 0

def pc (later : Bool) := if later then 51 else 24
def dest (later : Bool) := if later then 44 else 26
def num (later : Bool) := if later then 40 else 13
def den (later : Bool) := if later then 39 else 7

def beginRem (b : Bool) (p : Param) (L : Layout) (k : UInt64) (i : ℕ)
    (a v : UInt64) : SymRegs :=
  (dest b-1,test a v)::(num b,a)::(den b,v)::carry b p L k i

def endRem (b : Bool) (p : Param) (L : Layout) (k : UInt64) (i : ℕ) (r : UInt64) :=
  (dest b,r)::carry b p L k i

variable {p : Param} {P : Machine (GridId p)} {t : GridId p} {L : Layout}
    {k x : ByteArray} {s : Thread} {i j : ℕ} {M N : Mem}

theorem remainder (D : Device p P L k x) {b : Bool} {scalar a v : UInt64}
    (h : Abs s (pc b) (beginRem b p L scalar i a v))
    (ha : b = false → a = u i) (hv : b = false → v = u p.degree)
    (pos : 0 < v.toNat) :
    ∃ z, Lane P t (ro 1) M N s z blank ∧
      Abs z (pc b+7) (endRem b p L scalar i (a%v)) := by
  have inst : code[pc b]? = some (some (dest b-1,true),.bra (pc b+3)) := by cases b <;> rfl
  by_cases small : ((a ||| v) &&& 18446744069414584320) = 0
  · obtain ⟨h1,h2⟩ := (Grid.Index.high_mask _ _).mp small
    obtain ⟨u₁,r₁,s₁⟩ := taken (R := ro 1) (M := M) (N := N)
      h (D.codeEq t) (v := 1) inst (by
        simp only [beginRem,test,small,↓reduceIte];cases b <;> rfl) (by decide)
    obtain ⟨u₂,r₂,s₂⟩ := straight (R := ro 1) (M := M) (N := N)
      s₁ (D.codeEq t) (D.window t) 2 []
      ((dest b+2,a)::(dest b+1,v)::carry b p L scalar i)
      (by cases b <;> rfl)
      (by cases b <;> exact ⟨congrArg some ((low_iff _).mpr h1),
        congrArg some ((low_iff _).mpr h2),by
          try rw [ha rfl,hv rfl]
          live⟩)
    obtain ⟨u₃,r₃,s₃⟩ := unsigned (R := ro 1) (M := M) (N := N) s₂ (D.codeEq t)
      false 32 (dest b+3) (dest b+2) (dest b+1) a v
      (by cases b <;> rfl) (by cases b <;> rfl) (by cases b <;> rfl) h1 h2 pos
    obtain ⟨z,r₄,s₄⟩ := straight (R := ro 1) (M := M) (N := N) s₃ (D.codeEq t)
      (D.window t) 1 [] (endRem b p L scalar i (a%v)) (by cases b <;> rfl)
      (by cases b <;> exact ⟨congrArg some (low_rem _ _ pos h2),by live⟩)
    exact ⟨z,r₁.before (r₂.before (r₃.before r₄)),s₄⟩
  · obtain ⟨u₁,r₁,s₁⟩ := fall (R := ro 1) (M := M) (N := N) h (D.codeEq t) inst
      (by simp only [beginRem,test,small,↓reduceIte];cases b <;> rfl)
    obtain ⟨u₂,r₂,s₂⟩ := unsigned (R := ro 1) (M := M) (N := N) s₁ (D.codeEq t)
      false 64 (dest b) (num b) (den b) a v (by cases b <;> rfl)
      (by cases b <;> rfl) (by cases b <;> rfl) a.toNat_lt v.toNat_lt pos
    obtain ⟨z,r₃,s₃⟩ := branch (R := ro 1) (M := M) (N := N) s₂ (D.codeEq t)
      (g := none) (dest := pc b+7) (by cases b <;> rfl) rfl
    refine ⟨z,r₁.before (r₂.before r₃),s₃.sub (Live.sub ?_)⟩
    cases b
    · rw [ha rfl,hv rfl];live
    · live

end SigabaNeo.Lattices.GPU.Automorphism

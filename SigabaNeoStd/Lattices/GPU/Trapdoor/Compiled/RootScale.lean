import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RootTable

/-!
# The two extra stores performed by thread zero of each root table
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Roots
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Transform

def scaling (ptr : ℕ) (t : Id) (r : ℕ) : SymRegs :=
  [(316,0),(317,u (scale t)),(321,u (base ptr t)),(322,u (base ptr t + 16384))] ++
    rejoin ptr t r

theorem pickScale (a : Bool) :
    (if (if a then (0 : UInt64) else 1) = 0 then (1810169857 : UInt64) else 2011299841) =
      u (inverse a) := by cases a <;> rfl

theorem tableAddress (ptr : ℕ) (a b : Bool) :
    u ptr + (if a then (1 : UInt64) else 0) * 32800 +
      (if b then (1 : UInt64) else 0) * 16400 = u (ptr + 32800*a.toNat + 16400*b.toNat) := by
  unfold u
  rw [UInt64.ofNat_add,UInt64.ofNat_add]
  cases a <;> cases b <;> rfl

variable {key : Buffer} {heap : List Alloc} {t : Id} {z : Thread} {r : ℕ}

theorem scaleBegin (fit : key.Fits heap 65600)
    (admit : (launch key.addr heap).Admits roots_kernel) (hi : index t = 0)
    (h : Abs z 421 ((315,testIndex t)::rejoin key.addr t r)) :
    let P := machine key.addr heap
    ∃ y, Lane P t Sum.argsOnly P.init (image key) z y (scaleField key t) ∧
      Abs y 434 (nextInputs (aux t) ++ saved (aux t) r ++
        [(322,u (base key.addr t + 16384)),(325,u (2*scale t)),(326,0)]) := by
  intro P
  have hc : (P.env t).code = roots_kernel.body := rfl
  have hw : (P.env t).window = 0 := window (args := [key.addr]) (heap := heap) roots_kernel t
  have hs : scale t < 2^31 := (inverse_lt (aux t)).trans (modulus_lt _)
  have haddr := in_table fit admit t
  obtain ⟨a,l₀,h₀⟩ := fall (R := Sum.argsOnly) (M := P.init) (N := image key)
    (p := 315) (dest := 736) h hc rfl (by simp only [testIndex,hi,↓reduceIte]; rfl)
  obtain ⟨b,l₁,h₁⟩ := straight (R := Sum.argsOnly) (M := P.init) (N := image key)
    h₀ hc hw 7 [] (scaling key.addr t r) rfl
    ⟨rfl,congrArg some (pickScale (aux t)),congrArg some (tableAddress key.addr (aux t) (inv t)),
      congrArg some (by
        exact (congrArg (· + UInt64.ofNat 16384) (tableAddress key.addr (aux t) (inv t))).trans
          (by rw [← UInt64.ofNat_add]; rfl)),by live⟩
  have put : Store (P.env t) (image key) (.sp .global) 8
      (off (u (base key.addr t)) 16384).toNat (u (scale t)).toNat (scaleField key t) := by
    rw [off_eq,← UInt64.ofNat_add,toNat_ofNat_lt (by omega),toNat_ofNat_lt (by omega)]
    exact scale_store fit admit t
  have wr : written [scaleField key t] = scaleField key t := by
    funext l; simp [written,blank]
  obtain ⟨_,l₂,h₂⟩ := block (R := Sum.argsOnly) (M := P.init) (N := image key)
    h₁ hc hw 3 [] [scaleField key t] ((323,u (scale t))::(324,97)::scaling key.addr t r) rfl
    (by rw [wr]; exact fun _ a => writes_heap (key := key) (t := t) (.inr (.inr ⟨hi,.inl a⟩)))
    ⟨put,congrArg some (low32_ofNat (by omega)),by live⟩
  obtain ⟨_,l₃,h₃⟩ := alu3 (R := Sum.argsOnly) (M := P.init) (N := image key)
    h₂ hc (a := 316) (b := 323) (c := 324) rfl rfl rfl rfl rfl rfl
    (u (2*scale t)) (shiftHigh hs)
  obtain ⟨y,l₄,hy⟩ := alu3 (R := Sum.argsOnly) (M := P.init) (N := image key)
    h₃ hc (a := 323) (b := 316) (c := 324) rfl rfl rfl rfl rfl rfl 0 (shiftLow hs)
  rw [wr] at l₂
  have free : ∀ l, scaleField key t l → ¬Sum.argsOnly l :=
    fun _ a => writes_heap (key := key) (t := t) (.inr (.inr ⟨hi,.inl a⟩))
  exact ⟨y,l₀.before (l₁.before (l₂.after (l₃.before l₄) free)),
    hy.sub (Live.sub (by live))⟩

theorem lastStore (fit : key.Fits heap 65600)
    (admit : (launch key.addr heap).Admits roots_kernel) (hi : index t = 0)
    (hr : r = mid (aux t) - 1 ∨ r = mid (aux t) ∨ r = mid (aux t) + 1)
    (h : Abs z 434 (nextInputs (aux t) ++ saved (aux t) r ++
      [(322,u (base key.addr t + 16384)),(325,u (2*scale t)),(326,0)])) :
    let P := machine key.addr heap
    ∃ y, Lane P t Sum.argsOnly P.init (image key) z y (scaleShoupField key t) ∧
      Abs y 736 [] := by
  intro P
  have hc : (P.env t).code = roots_kernel.body := rfl
  have hw : (P.env t).window = 0 := window (args := [key.addr]) (heap := heap) roots_kernel t
  obtain ⟨_,l₀,h₀⟩ := nextSeed
    (ρ := [(322,u (base key.addr t + 16384)),(325,u (2*scale t)),(326,0)])
    (R := Sum.argsOnly) (M := P.init) (N := image key) hc hw (aux t) r hr (by simp) h
  have sc : scale t < modulus (aux t) := inverse_lt (aux t)
  obtain ⟨_,l₁,h₁⟩ := quotient (ρ := [(322,u (base key.addr t + 16384))])
    (R := Sum.argsOnly) (M := P.init) (N := image key) hc hw true (aux t)
    (by simp only [List.forall_mem_singleton]; rfl) sc (h₀.sub (Live.sub (by live)))
  have haddr := in_table fit admit t
  have put : Store (P.env t) (image key) (.sp .global) 8
      (off (u (base key.addr t + 16384)) 8).toNat
      (u (shoup64 (scale t) (modulus (aux t)))).toNat (scaleShoupField key t) := by
    rw [off_eq,← UInt64.ofNat_add,toNat_ofNat_lt (by omega),toNat_ofNat_lt (shoup64_lt _ _)]
    exact scaleShoup_store fit admit t
  have wr : written [scaleShoupField key t] = scaleShoupField key t := by
    funext l; simp [written,blank]
  obtain ⟨y,l₂,hy⟩ := block (R := Sum.argsOnly) (M := P.init) (N := image key)
    h₁ hc hw 1 [] [scaleShoupField key t] [] rfl
    (by rw [wr]; exact fun _ a => writes_heap (key := key) (t := t) (.inr (.inr ⟨hi,.inr a⟩)))
    ⟨put,by live⟩
  rw [wr] at l₂
  exact ⟨y,l₀.before (l₁.before l₂),hy⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Roots

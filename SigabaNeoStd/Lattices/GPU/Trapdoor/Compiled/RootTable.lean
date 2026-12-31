import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RootQuotient
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RootImage
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ReciprocalPath

/-!
# The two stores performed by every thread of the four root tables
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Roots
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Transform

def coords (ptr : ℕ) (t : Id) : SymRegs :=
  [(6,u ptr),(10,u (index t)),(17,if aux t then 0 else 1),
   (65,if inv t then 1 else 0),(66,if aux t then 1 else 0),(72,u (base ptr t + 8*index t))]

/-- Only the thread at index zero will reuse the saved estimate. -/
def across (ptr : ℕ) (t : Id) (r : ℕ) :=
  coords ptr t ++ saved (aux t) r

def rejoin (ptr : ℕ) (t : Id) (r : ℕ) :=
  [(79,u (2*modulus (aux t))),(80,0),(182,u (2*modulus (aux t)))] ++ across ptr t r

def testIndex (t : Id) : UInt64 := if index t = 0 then 0 else 1

variable {key : Buffer} {heap : List Alloc} {t : Id} {z : Thread} {r : ℕ}

theorem room (fit : key.Fits heap 65600) (admit : (launch key.addr heap).Admits roots_kernel) :
    key.addr + 65600 ≤ 2^64 := by
  obtain ⟨_,c,hc,e,h⟩ := fit
  have bound := admit.2.2.2.2.1 c (List.mem_of_getElem? hc)
  omega

theorem in_table (fit : key.Fits heap 65600) (admit : (launch key.addr heap).Admits roots_kernel)
    (t : Id) : base key.addr t + 16400 ≤ 2^64 := by
  have bound := room fit admit
  have ha := Bool.toNat_le (aux t)
  have hb := Bool.toNat_le (inv t)
  unfold base
  omega

theorem indexTest (t : Id) :
    (if (u (index t)).toNat % 2^32 = (0:UInt64).toNat % 2^32 then (0:UInt64) else 1) =
      testIndex t := by
  have hi := index_lt t
  rw [toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega : index t < 2^32)]
  rfl

theorem tableQuotient (fit : key.Fits heap 65600)
    (admit : (launch key.addr heap).Admits roots_kernel)
    (hr : r = mid (aux t) - 1 ∨ r = mid (aux t) ∨ r = mid (aux t) + 1)
    (h : Abs z 101 ((87,u r)::live key.addr (index t) («entry» t) (aux t) (inv t))) :
    let P := machine key.addr heap
    ∃ y, Lane P t Sum.argsOnly P.init (image key) z y (shoupField key t) ∧
      Abs y 421 ((315,testIndex t)::rejoin key.addr t r) := by
  intro P
  have hc : (P.env t).code = roots_kernel.body := rfl
  have hw : (P.env t).window = 0 := window (args := [key.addr]) (heap := heap) roots_kernel t
  let remain : SymRegs := [(79,u (2*modulus (aux t))),(77,u (2*«entry» t)),(78,0)] ++
    coords key.addr t
  obtain ⟨a,l,ha⟩ := firstSeed (ρ := remain) (R := Sum.argsOnly) (M := P.init)
    (N := image key) hc hw (aux t) r hr (by simp [remain,coords])
    (h.sub (Live.sub (by live)))
  have keep : ∀ x ∈ across key.addr t r, touched false x.1 = false := by
    simp only [across,coords,saved,List.cons_append,List.nil_append,List.forall_mem_cons,
      List.not_mem_nil,false_implies,implies_true,and_true]
    repeat' constructor
  obtain ⟨b,l',hb⟩ := quotient (R := Sum.argsOnly) (M := P.init) (N := image key)
    hc hw false (aux t) keep (entry_lt t) (ha.sub (Live.sub (by live)))
  have addr : base key.addr t + 8*index t + 8192 < 2^64 := by
    have := in_table fit admit t
    have := index_lt t
    omega
  have put : Store (P.env t) (image key) (.sp .global) 8
      (off (u (base key.addr t + 8*index t)) 8192).toNat
      (u (shoup64 («entry» t) (modulus (aux t)))).toNat (shoupField key t) := by
    rw [off_eq,← UInt64.ofNat_add,toNat_ofNat_lt addr,toNat_ofNat_lt (shoup64_lt _ _)]
    exact shoup_store fit admit t
  have wr : written [shoupField key t] = shoupField key t := by
    funext l; simp [written,blank]
  obtain ⟨y,ly,hy⟩ := block (R := Sum.argsOnly) (M := P.init) (N := image key)
    hb hc hw 2 [] [shoupField key t] ((315,testIndex t)::rejoin key.addr t r) rfl
    (by rw [wr]; exact fun _ a => writes_heap (key := key) (t := t) (.inr (.inl a)))
    ⟨put,congrArg some (indexTest t),by live⟩
  rw [wr] at ly
  exact ⟨y,l.before (l'.before ly),hy⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Roots

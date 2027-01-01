import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetPostAccess

/-!
# Pointers and row counters of the output loop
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

def arguments (t : Id p) : SymRegs :=
  (32,u p.width)::(8,u p.draw.addr)::Entry.initial t

def bases (t : Id p) : SymRegs :=
  [(60,addPtr p.out.addr (8*coeff t)),(68,u p.work.addr),(32,u p.width),(8,u p.draw.addr)]

def pointers (t : Id p) (i : ℕ) : SymRegs :=
  (66,u (Row.word t i))::(69,u (1024*i))::(70,u i)::bases t

theorem nonempty (h : Bounded p) :
    (if (u p.width).toNat % 2^32 = (u 0).toNat % 2^32 then (1 : UInt64) else 0) = 0 := by
  have := h.width
  rw [toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  exact ite_eq_right (by change ¬p.width = 0; omega)

/-- Rebuild the thread index, read the pointers and enter row zero. -/
theorem setup (h : Bounded p) (work : p.work.addr < 2^64) (ro : ∀ n i, R (.byte n none i))
    (hs : Abs s 61 (arguments t)) :
    ∃ z, Lane (machine p) t R (machine p).init N s z blank ∧ Abs z 82 (pointers t 0) := by
  let γ := (60,addPtr p.out.addr (8*coeff t))::arguments t
  obtain ⟨a,l,ha⟩ := straight (R := R) (M := (machine p).init) (N := N) hs
    (Entry.code t) (Entry.window t) 10 [u p.out.addr] ((58,0)::γ) rfl
    ⟨Entry.readOut h ro t,congrArg some (nonempty h),congrArg some (by
        rw [Entry.threadWord h t,Entry.coeffWord h t,Entry.strideWord h t (by decide)]
        rfl),by live⟩
  obtain ⟨b,m,hb⟩ := fall (R := R) (M := (machine p).init) (N := N)
    (p := 58) (dest := 132) ha (Entry.code t) rfl rfl
  obtain ⟨z,n,hz⟩ := straight (R := R) (M := (machine p).init) (N := N) hb
    (Entry.code t) (Entry.window t) 10 [u p.work.addr] (pointers t 0) rfl
    ⟨Entry.readWork work ro t,congrArg some (by
        rw [Entry.threadWord h t,Entry.coeffWord h t,Entry.rowWord h t]
        rfl),by live⟩
  exact ⟨z,l.before (m.before n),hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Post

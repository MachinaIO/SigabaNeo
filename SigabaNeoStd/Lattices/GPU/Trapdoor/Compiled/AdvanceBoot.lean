import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.AdvanceInput

/-!
# The first two reconstructed digits of the carry loop
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Recovery

namespace Advance

def atLoop (work : Buffer) (f : Products) (i j : ℕ) : SymRegs :=
  [(4,u work.addr),(12,u (address i j)),(56,word64 (Planes.acc (f.coeff i) (j+1))),
   (57,part (f.coeff i) (j+1)),(58,u (j+2))]

def atStore (work : Buffer) (f : Products) (i j : ℕ) : SymRegs :=
  [(4,u work.addr),(12,u (address i j)),(56,word64 (Planes.acc (f.coeff i) (j+2))),
   (57,part (f.coeff i) (j+1)),(58,u (j+2))]

def src (work : Buffer) (r : UInt64) := u work.addr + 2793472 + wide r 4

variable {work : Buffer} {heap : List Alloc} {f : Products} {j : ℕ}

private theorem firstLoads (h : Input work heap f) (t : Id) (hj : j < 11) {r : UInt64}
    (hr : r = u (address (index t) j)) :
    loadsAt (machine work heap) t work f j (src work r) (src work r + 1396736) := by
  have hi := address_lt (index_bound (by decide) t) hj
  have swap (x y z : UInt64) : x + y + z = x + z + y := by
    rw [UInt64.add_assoc,UInt64.add_comm y z,← UInt64.add_assoc]
  rw [hr]
  apply loads h t hj
  · rw [offset hi,ptr,src,swap (u work.addr) (wide _ _)]
    rfl
  · rw [offset hi,ptr,src,swap (u work.addr) 2793472,UInt64.add_assoc
      (u work.addr + wide _ _)]
    rfl

private theorem beginLoop (h : Input work heap f) (t : Id) (M : Mem) :
    let P := machine work heap
    ∃ z, Lane P t (reads work) P.init M (P.env t).start z blank ∧
      Abs z 31 [(4,u work.addr),(12,u (address (index t) 0)),
        (14,u work.addr + 2793472),(33,word64 (f.coeff (index t) 0))] := by
  intro P
  let i := index t
  have hi : i < 31744 := index_bound (by decide) t
  have arg : Param 124 1 advance_kernel [work.addr] heap t (reads work) 262144 work.addr :=
    arg0 (a := work) (n₁ := "_ZN6sigaba4mp1214advance_kernelEPNS0_4WorkE_param_0")
      (rest := []) t (h.fits.ptr h.admit (by decide))
      (fun _ _ => .inl (fun _ nh => by cases nh)) rfl rfl
  have hs : Abs (P.env t).start 0 (Compiled.entry t true false) :=
    start (d := advance_kernel) (args := [work.addr]) (heap := heap) t (by decide) (by decide) rfl
  have hc : (P.env t).code = advance_kernel.body := rfl
  have hw : (P.env t).window = 0 := window (args := [work.addr]) (heap := heap) advance_kernel t
  have addr := align hi
  unfold i at addr
  rw [← mad t (by omega)] at addr
  obtain ⟨a,first,ha⟩ := straight (P := P) (t := t) (R := reads work) (M := P.init) (N := M) hs hc hw 10
    [u work.addr] [(4,u work.addr),(12,u (address i 0))] rfl ⟨arg,rfl,congrArg some addr,trivial⟩
  obtain ⟨x,y⟩ := firstLoads (r := u (address i 0)) h t (by decide : 0 < 11) rfl
  obtain ⟨b,second,hb⟩ := straight (P := P) (t := t) (R := reads work) (M := P.init) (N := M) ha hc hw 21
    [u (f.main i 0).val,u (f.aux i 0).val] [(4,u work.addr),(12,u (address i 0)),
      (14,u work.addr + 2793472),(33,signed (combine (u (f.main i 0).val) (u (f.aux i 0).val)))]
    rfl ⟨x,y,rfl,rfl,rfl,rfl,trivial⟩
  rw [signed_coeff f i 0] at hb
  exact ⟨b,first.before second,hb⟩

theorem boot (h : Input work heap f) (t : Id) (M : Mem) :
    let P := machine work heap
    ∃ z, Lane P t (reads work) P.init M (P.env t).start z blank ∧
      Abs z 56 (atLoop work f (index t) 0) := by
  intro P
  let i := index t
  have hi : i < 31744 := index_bound (by decide) t
  have hc : (P.env t).code = advance_kernel.body := rfl
  have hw : (P.env t).window = 0 := window (args := [work.addr]) (heap := heap) advance_kernel t
  obtain ⟨b,run,hb⟩ := beginLoop h t M
  obtain ⟨c,carry,hc'⟩ := shift (P := P) (t := t) (R := reads work) (M := P.init) (N := M)
    (src := 33) (dst := 34) hb hc rfl (f.coeff (index t) 0) rfl
      ((recover_range (a := (f.main (index t) 0).val) (ZMod.val_lt _)
      (f.aux (index t) 0).val).2.trans (by decide))
  obtain ⟨u₁,u₂⟩ := firstLoads h t (by decide : 1 < 11) (slot_eq hi (by decide))
  let total := signed (combine (u (f.main i 1).val) (u (f.aux i 1).val)) +
    word64 (f.coeff i 0 / 2^24)
  obtain ⟨z,third,hz⟩ := straight (P := P) (t := t) (R := reads work) (M := P.init) (N := M)
    hc' hc hw 24 [u (f.main i 1).val,u (f.aux i 1).val]
    [(4,u work.addr),(12,u (address i 0)),(56,total),(57,low32 total),(58,2)]
    rfl ⟨u₁,u₂,rfl,rfl,rfl,rfl,rfl,trivial⟩
  have eq : total = word64 (Planes.acc (f.coeff i) 1) := by
    unfold total
    rw [signed_coeff f i 1,word_add]
    change _ = word64 (Planes.acc (f.coeff i) (0+1))
    rw [Planes.acc,Planes.acc,Planes.input,Planes.input,ite_eq_left (by decide),ite_eq_left (by decide)]
  rw [eq] at hz
  exact ⟨z,run.before (carry.before third),hz⟩

end Advance

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits

import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Status

/-!
# Completing the signed sample and clearing failed replies

On success the last 31 polynomials have already been written by the gadget
sampler. On failure the whole array is overwritten. The status is read in
every lane and is never part of the write set.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Finish
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 750000

open Recovery

variable {draw work out : Buffer} {heap : List Alloc} {f : Data}

private theorem finishLane (h : Input draw work out heap f) (t : Id) :
    Done (machine draw work out heap) t (reads out) (writes out f) (out.image 8 f.value) := by
  let P := machine draw work out heap
  let M := out.image 8 f.value
  have hc : (P.env t).code = finish_kernel.body := rfl
  have hw : (P.env t).window = 0 :=
    window (args := [draw.addr,work.addr,out.addr]) (heap := heap) finish_kernel t
  have hi : index t < 171008 := index_bound (by decide) t
  have write := Buffer.store (i := index t) h.target h.admit rfl (.inr rfl)
    (by omega) t f.value
  have single : ∀ l, written [out.field 8 (index t)] l → ¬reads out l := by
    exact fun l e => e.elim (free t l) (fun e => e.elim)
  obtain ⟨a,run,ha⟩ := boot h t M
  by_cases hs : f.status = 0
  · have pos : look (after draw work out f t) 12 = some 1 :=
      congrArg some (show test f.status = 1 from ite_eq_left hs)
    obtain ⟨b,go,hb⟩ := taken (R := reads out) (M := P.init) (N := M)
      ha hc (dest := 17) rfl pos (by decide)
    let flag : UInt64 := if 139263 < index t then 1 else 0
    have flagEq : (if 139263 < (u (index t)).toNat % 2^32 then (1:UInt64) else 0) = flag := by
      rw [toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega : index t < 2^32)]
    obtain ⟨c,check,hc'⟩ := straight (R := reads out) (M := P.init) (N := M)
      hb hc hw 1 [] ((17,flag)::after draw work out f t) rfl
        ⟨congrArg some flagEq,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    by_cases hu : index t < 139264
    · obtain ⟨d,fall',hd⟩ := fall (R := reads out) (M := P.init) (N := M) hc' hc
        (p := 17) (dest := 33) rfl (congrArg some (show flag = 0 from ite_eq_right (by omega)))
      obtain ⟨ha',hb'⟩ := loads h hs hu t
      rw [Data.value,ite_eq_left hs,← plus] at write
      let px : UInt64 := u ((f.proposal (index t) % 2^64).toNat)
      let ux : UInt64 := u (f.upper (index t)).val
      have st : Store (P.env t) M (.sp .global) 8 (addPtr out.addr (8*index t)).toNat
          (px + center ux).toNat (out.field 8 (index t)) := write
      obtain ⟨e,store,he⟩ := block (R := reads out) (M := P.init) (N := M)
        hd hc hw 14 [ux,px]
        [out.field 8 (index t)] [] rfl single ⟨ha',hb',st,trivial⟩
      have eq : written [out.field 8 (index t)] = writes out f t := by
        funext l; simp [written,blank,writes,hu]
      rw [eq] at store
      exact done (run.before (go.before (check.before (fall'.before store)))) he hc rfl
        (fun _ => Or.inl)
    · obtain ⟨d,jump,hd⟩ := taken (R := reads out) (M := P.init) (N := M) hc' hc
        (p := 17) (dest := 33) (v := 1) rfl
        (congrArg some (show flag = 1 from ite_eq_left (by omega))) (by decide)
      have eq : writes out f t = blank := by funext l; simp [writes,blank,hu,hs]
      apply done (F := reads out) _ hd hc rfl (fun _ => Or.inl)
      rw [eq]
      exact run.before (go.before (check.before jump))
  · have neg : look (after draw work out f t) 12 = some 0 :=
      congrArg some (show test f.status = 0 from ite_eq_right hs)
    obtain ⟨b,go,hb⟩ := fall (R := reads out) (M := P.init) (N := M)
      ha hc (dest := 17) rfl neg
    rw [Data.value,ite_eq_right hs] at write
    obtain ⟨c,clear,hc'⟩ := block (R := reads out) (M := P.init) (N := M) hb hc hw 2 []
      [out.field 8 (index t)] [] rfl single ⟨write,trivial⟩
    obtain ⟨d,jump,hd⟩ := branch (R := reads out) (M := P.init) (N := M) hc' hc
      (dest := 33) (g := none) rfl rfl
    have eq : written [out.field 8 (index t)] = writes out f t := by
      funext l; simp [written,blank,writes,hs]
    rw [eq] at clear
    exact done (run.before (go.before (clear.after jump (fun l e => free t l e.2)))) hd hc rfl (fun _ => Or.inl)

theorem execute (h : Input draw work out heap f) :
    Completed (machine draw work out heap) (writes out f) (out.image 8 f.value) := by
  apply complete (C := finish_kernel.body) (fun _ => rfl) (by decide)
    (fun t l e => free t l e.2) _ (finishLane h)
  intro u v _ hu hv
  have := row_bound (by decide) u
  have := row_bound (by decide) v
  exact lane_unique (Buffer.unique hu.2 hv.2) (by omega)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Finish

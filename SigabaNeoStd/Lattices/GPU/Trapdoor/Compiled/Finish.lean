import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Status

/-!
# Completing the signed sample and clearing failed replies

On success the last `w` polynomials have already been written by the
gadget sampler. On failure the whole array is overwritten. The status is
read in every lane and is never part of the write set. The correction is
recovered from one centered residue or from two residues, as selected by
`corrections` in the profile.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Finish
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Recovery WorkLayout

variable {two : Bool} {base w : ℕ} {draw work out : Buffer} {heap : List Alloc} {f : Data}

private theorem alone (t : Id w) (l : Loc) (e : written [out.field 8 (index t)] l) :
    ¬reads w out l :=
  e.elim (free t l) (fun e => e.elim)

private theorem stores (h : Feed (variant two base w) base w draw work out heap f) (t : Id w) :
    let P := run two base w draw work out heap
    Store (P.env t) (out.image 8 (f.value base w)) (.sp .global) 8
      (addPtr out.addr (8*index t)).toNat (f.value base w (index t)) (out.field 8 (index t)) := by
  have hi := index_lt t
  cases two
  all_goals exact Buffer.store (i := index t) h.target h.admit rfl (.inr rfl) (by omega) t _

/-- A failed reply clears the word of the lane. The exit is at `last`. -/
private theorem clear (h : Feed (variant two base w) base w draw work out heap f) (t : Id w)
    (hs : f.status ≠ 0) :
    Done (run two base w draw work out heap) t (reads w out) (writes out f)
      (out.image 8 (f.value base w)) := by
  let P := run two base w draw work out heap
  let M := out.image 8 (f.value base w)
  have hc : (P.env t).code = (variant two base w).body := rfl
  have hw : (P.env t).window = 0 :=
    window (args := [draw.addr,work.addr,out.addr]) (heap := heap) (variant two base w) t
  have write := stores h t
  obtain ⟨a,run,ha⟩ := boot h t M
  have neg : look (after draw work out f t) 12 = some 0 :=
    congrArg some (show test f.status = 0 from ite_eq_right hs)
  rw [Data.value,ite_eq_right hs] at write
  have eq : written [out.field 8 (index t)] = writes out f t := by
    funext l; simp [written,blank,writes,hs]
  cases two
  · obtain ⟨b,go,hb⟩ := fall (R := reads w out) (M := P.init) (N := M)
      ha hc (dest := 17) rfl neg
    obtain ⟨c,clear,hc'⟩ := block (R := reads w out) (M := P.init) (N := M) hb hc hw 2 []
      [out.field 8 (index t)] [] rfl (alone t) ⟨write,trivial⟩
    obtain ⟨d,jump,hd⟩ := branch (R := reads w out) (M := P.init) (N := M) hc' hc
      (dest := 33) (g := none) rfl rfl
    rw [eq] at clear
    exact done (run.before (go.before (clear.after jump (fun l e => free t l e.2)))) hd hc rfl
      (fun _ => Or.inl)
  · obtain ⟨b,go,hb⟩ := fall (R := reads w out) (M := P.init) (N := M)
      ha hc (dest := 17) rfl neg
    obtain ⟨c,clear,hc'⟩ := block (R := reads w out) (M := P.init) (N := M) hb hc hw 2 []
      [out.field 8 (index t)] [] rfl (alone t) ⟨write,trivial⟩
    obtain ⟨d,jump,hd⟩ := branch (R := reads w out) (M := P.init) (N := M) hc' hc
      (dest := 46) (g := none) rfl rfl
    rw [eq] at clear
    exact done (run.before (go.before (clear.after jump (fun l e => free t l e.2)))) hd hc rfl
      (fun _ => Or.inl)

/-- An accepted reply leaves the rows of the gadget sampler untouched. -/
private theorem skip (h : Feed (variant two base w) base w draw work out heap f) (t : Id w)
    (hs : f.status = 0) (hu : ¬index t < 139264) :
    Done (run two base w draw work out heap) t (reads w out) (writes out f)
      (out.image 8 (f.value base w)) := by
  let P := run two base w draw work out heap
  let M := out.image 8 (f.value base w)
  have hc : (P.env t).code = (variant two base w).body := rfl
  have hw : (P.env t).window = 0 :=
    window (args := [draw.addr,work.addr,out.addr]) (heap := heap) (variant two base w) t
  have wid := h.width
  have hi := index_lt t
  obtain ⟨a,run,ha⟩ := boot h t M
  have pos : look (after draw work out f t) 12 = some 1 :=
    congrArg some (show test f.status = 1 from ite_eq_left hs)
  let flag : UInt64 := if 139263 < index t then 1 else 0
  have flagEq : (if 139263 < (u (index t)).toNat % 2^32 then (1:UInt64) else 0) = flag := by
    rw [toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega : index t < 2^32)]
  have eq : writes out f t = blank := by funext l; simp [writes,blank,hu,hs]
  cases two
  · obtain ⟨b,go,hb⟩ := taken (R := reads w out) (M := P.init) (N := M)
      ha hc (dest := 17) rfl pos (by decide)
    obtain ⟨c,check,hc'⟩ := straight (R := reads w out) (M := P.init) (N := M)
      hb hc hw 1 [] ((17,flag)::after draw work out f t) rfl
        ⟨congrArg some flagEq,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    obtain ⟨d,jump,hd⟩ := taken (R := reads w out) (M := P.init) (N := M) hc' hc
      (p := 17) (dest := 33) (v := 1) rfl
      (congrArg some (show flag = 1 from ite_eq_left (by omega))) (by decide)
    apply done (F := reads w out) _ hd hc rfl (fun _ => Or.inl)
    rw [eq]
    exact run.before (go.before (check.before jump))
  · obtain ⟨b,go,hb⟩ := taken (R := reads w out) (M := P.init) (N := M)
      ha hc (dest := 17) rfl pos (by decide)
    obtain ⟨c,check,hc'⟩ := straight (R := reads w out) (M := P.init) (N := M)
      hb hc hw 1 [] ((17,flag)::after draw work out f t) rfl
        ⟨congrArg some flagEq,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    obtain ⟨d,jump,hd⟩ := taken (R := reads w out) (M := P.init) (N := M) hc' hc
      (p := 17) (dest := 46) (v := 1) rfl
      (congrArg some (show flag = 1 from ite_eq_left (by omega))) (by decide)
    apply done (F := reads w out) _ hd hc rfl (fun _ => Or.inl)
    rw [eq]
    exact run.before (go.before (check.before jump))

/-- One centered residue is added to the proposal. -/
private theorem center (h : Feed (variant false base w) base w draw work out heap f) (t : Id w)
    (one : corrections base w = 1) (hs : f.status = 0) (hu : index t < 139264) :
    Done (run false base w draw work out heap) t (reads w out) (writes out f)
      (out.image 8 (f.value base w)) := by
  let P := run false base w draw work out heap
  let M := out.image 8 (f.value base w)
  have hc : (P.env t).code = (variant false base w).body := rfl
  have hw : (P.env t).window = 0 :=
    window (args := [draw.addr,work.addr,out.addr]) (heap := heap) (variant false base w) t
  have wid := h.width
  have hi := index_lt t
  have write := stores h t
  obtain ⟨a,run,ha⟩ := boot h t M
  have pos : look (after draw work out f t) 12 = some 1 :=
    congrArg some (show test f.status = 1 from ite_eq_left hs)
  obtain ⟨b,go,hb⟩ := taken (R := reads w out) (M := P.init) (N := M)
    ha hc (dest := 17) rfl pos (by decide)
  let flag : UInt64 := if 139263 < index t then 1 else 0
  have flagEq : (if 139263 < (u (index t)).toNat % 2^32 then (1:UInt64) else 0) = flag := by
    rw [toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega : index t < 2^32)]
  obtain ⟨c,check,hc'⟩ := straight (R := reads w out) (M := P.init) (N := M)
    hb hc hw 1 [] ((17,flag)::after draw work out f t) rfl
      ⟨congrArg some flagEq,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  obtain ⟨d,fall',hd⟩ := fall (R := reads w out) (M := P.init) (N := M) hc' hc
    (p := 17) (dest := 33) rfl (congrArg some (show flag = 0 from ite_eq_right (by omega)))
  obtain ⟨ha',hb'⟩ := loads h hs hu t
  rw [Data.value,ite_eq_left hs,finish,ite_eq_left one,← plus] at write
  let px : UInt64 := u ((f.proposal (index t) % 2^64).toNat)
  let ux : UInt64 := u (f.upper (index t)).val
  have st : Store (P.env t) M (.sp .global) 8 (addPtr out.addr (8*index t)).toNat
      (px + Compiled.center ux).toNat (out.field 8 (index t)) := write
  obtain ⟨e,store,he⟩ := block (R := reads w out) (M := P.init) (N := M)
    hd hc hw 14 [ux,px]
    [out.field 8 (index t)] [] rfl (alone t) ⟨ha',hb',st,trivial⟩
  have eq : written [out.field 8 (index t)] = writes out f t := by
    funext l; simp [written,blank,writes,hu]
  rw [eq] at store
  exact done (run.before (go.before (check.before (fall'.before store)))) he hc rfl
    (fun _ => Or.inl)

/-- Two residues are recombined before the signed sum. -/
private theorem recombine (h : Feed (variant true base w) base w draw work out heap f)
    (t : Id w) (both : corrections base w ≠ 1) (hs : f.status = 0) (hu : index t < 139264) :
    Done (run true base w draw work out heap) t (reads w out) (writes out f)
      (out.image 8 (f.value base w)) := by
  let P := run true base w draw work out heap
  let M := out.image 8 (f.value base w)
  have hc : (P.env t).code = (variant true base w).body := rfl
  have hw : (P.env t).window = 0 :=
    window (args := [draw.addr,work.addr,out.addr]) (heap := heap) (variant true base w) t
  have wid := h.width
  have hi := index_lt t
  have write := stores h t
  obtain ⟨a,run,ha⟩ := boot h t M
  have pos : look (after draw work out f t) 12 = some 1 :=
    congrArg some (show test f.status = 1 from ite_eq_left hs)
  obtain ⟨b,go,hb⟩ := taken (R := reads w out) (M := P.init) (N := M)
    ha hc (dest := 17) rfl pos (by decide)
  let flag : UInt64 := if 139263 < index t then 1 else 0
  have flagEq : (if 139263 < (u (index t)).toNat % 2^32 then (1:UInt64) else 0) = flag := by
    rw [toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega : index t < 2^32)]
  obtain ⟨c,check,hc'⟩ := straight (R := reads w out) (M := P.init) (N := M)
    hb hc hw 1 [] ((17,flag)::after draw work out f t) rfl
      ⟨congrArg some flagEq,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  obtain ⟨d,fall',hd⟩ := fall (R := reads w out) (M := P.init) (N := M) hc' hc
    (p := 17) (dest := 46) rfl (congrArg some (show flag = 0 from ite_eq_right (by omega)))
  obtain ⟨ha',hb'⟩ := loads h hs hu t
  have hx := loadAux h both hs hu t
  rw [Data.value,ite_eq_left hs,finish,ite_eq_right both,← plusBoth] at write
  let px : UInt64 := u ((f.proposal (index t) % 2^64).toNat)
  let x : UInt64 := u (f.upper (index t)).val
  let y : UInt64 := u (f.aux (index t)).val
  have st : Store (P.env t) M (.sp .global) 8 (addPtr out.addr (8*index t)).toNat
      (Digits.Advance.signed (Digits.Advance.combine x y) + px).toNat
      (out.field 8 (index t)) := write
  obtain ⟨e,store,he⟩ := block (R := reads w out) (M := P.init) (N := M)
    hd hc hw 27 [x,y,px]
    [out.field 8 (index t)] [] rfl (alone t) ⟨ha',hx,hb',st,trivial⟩
  have eq : written [out.field 8 (index t)] = writes out f t := by
    funext l; simp [written,blank,writes,hu]
  rw [eq] at store
  exact done (run.before (go.before (check.before (fall'.before store)))) he hc rfl
    (fun _ => Or.inl)

private theorem lane (e : two = split base w)
    (h : Feed (variant two base w) base w draw work out heap f) (t : Id w) :
    Done (run two base w draw work out heap) t (reads w out) (writes out f)
      (out.image 8 (f.value base w)) := by
  by_cases hs : f.status = 0
  · by_cases hu : index t < 139264
    · cases two
      · exact center h t (not_not.mp (of_decide_eq_false e.symm)) hs hu
      · exact recombine h t (of_decide_eq_true e.symm) hs hu
    · exact skip h t hs hu
  · exact clear h t hs

private theorem both (e : two = split base w)
    (h : Feed (variant two base w) base w draw work out heap f) :
    Completed (run two base w draw work out heap) (writes out f)
      (out.image 8 (f.value base w)) := by
  have pos : 0 < 4*(136+w) := by omega
  apply complete (C := (variant two base w).body) (fun _ => rfl) (by cases two <;> rfl)
    (fun t l e => free t l e.2) _ (lane e h)
  intro u v _ hu hv
  have := row_bound pos u
  have := row_bound pos v
  exact lane_unique (Buffer.unique hu.2 hv.2) (by omega)

theorem execute (h : Input base w draw work out heap f) :
    Completed (machine base w draw work out heap) (writes out f)
      (out.image 8 (f.value base w)) :=
  both rfl h

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Finish

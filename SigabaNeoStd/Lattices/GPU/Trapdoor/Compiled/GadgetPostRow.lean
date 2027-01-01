import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetPostSite

/-!
# The optional auxiliary reduction and the in-place output store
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

open Distance.Trace (enter)
open Recovery (corrections)

private theorem secondary (hd : -2^63 ≤ d ∧ d < 2^63)
    (r : Distance.Trace (machine p) t blank M N (fun v => decide (96 ≤ v)) s 109 [(76,lo d)]) :
    Distance.Trace (machine p) t blank M N (fun v => decide (96 ≤ v)) s 124
      [(110,(d % 1811939329).toNat)] := by
  let u := (AluOp.add 64).apply [Residue.remainder true true (lo d),Roots.modulus true]
  have initial : ∀ x, LiftFix.Yields (Distance.Trace.block 109 8) [(76,x)]
      [(103,(AluOp.add 64).apply [Residue.remainder true true x,Roots.modulus true])] :=
    fun _ => ⟨_,rfl,rfl,trivial⟩
  have finish : ∀ x, LiftFix.Yields (Distance.Trace.block 117 7) [(103,x)]
      [(110,Residue.remainder true false x)] := fun _ => ⟨_,rfl,rfl,trivial⟩
  have a := r.more (Entry.code t) 8 rfl (initial (lo d))
  have b := a.more (Entry.code t) 7 rfl (finish u)
  have e : Residue.remainder true false u = (d % 1811939329).toNat := Residue.residue_eq true hd
  rw [← e]
  exact b

private theorem aux (a : Data t M N) (h : i < p.width) (two : corrections p.base p.width = 2)
    (hd : -2^63 ≤ d ∧ d < 2^63) (res : Reduced p (coeff t) N i d) (hs : Abs s 109 (planes t i d x)) :
    ∃ z, Lane (machine p) t blank M N s z (p.work.field 4 (residue t i 1)) ∧
      Abs z 125 (loaded t i d x) := by
  let q := (d % 1811939329).toNat
  have mem : p.work.initialized N 4 (residue t i 1) q := res 1 (by omega)
  have small : q < 2^64 := lt_trans mem.1 (by decide)
  have r := enter (P := machine p) (t := t) (R := blank) (M := M) (N := N)
    (fun n => decide (96 ≤ n)) hs (ρ := [(76,lo d)]) ⟨Hint.lo_lt _,trivial⟩ (by live)
  obtain ⟨y,l,hy⟩ := (secondary hd r).leave ⟨small,trivial⟩ hs
    (by simp [planes,loaded,pointers,bases])
  have addr : off (workBase t i+u (8*pitch p.base p.width)) (4*pitch p.base p.width) =
      addPtr p.work.addr (4*residue t i 1) := by
    rw [off_eq,workBase,addPtr,addPtr,← UInt64.ofNat_add,← UInt64.ofNat_add,
      ← UInt64.ofNat_add,← UInt64.ofNat_add]
    congr 1
    unfold residue index
    omega
  obtain ⟨z,n,hz⟩ := store (t := t) (R := blank) (M := M) (N := N)
    (pc := 124) (a := .disp 93 64 (.ofNat (4*pitch p.base p.width))) (b := 110)
    rfl (by exact congrArg some addr) rfl small
    (write a.work a.admit (.inl rfl) (fits a.act h (by decide)) t mem) hy
  exact ⟨z,l.before n,hz.sub (Live.sub (by live))⟩

private theorem residues (a : Data t M N) (h : i < p.width)
    (hd : -2^63 ≤ d ∧ d < 2^63) (res : Reduced p (coeff t) N i d) (hs : Abs s 88 (loaded t i d x)) :
    ∃ z, Lane (machine p) t blank M N s z (cells t i) ∧ Abs z 125 (loaded t i d x) := by
  obtain ⟨y,l,hy⟩ := first a h hd res hs
  let W := fun n => decide (94 ≤ n)
  have r := enter (P := machine p) (t := t) (R := blank) (M := M) (N := N)
    W hy (ρ := []) trivial trivial
  have e : (AluOp.setp .ne 32 true).apply [corrections p.base p.width,2] =
      if corrections p.base p.width = 1 then 1 else 0 := by
    rcases count p.base p.width with e|e <;> rw [e] <;> rfl
  have b := r.segment (Entry.code t) 2 rfl
    (σ := [(95,if corrections p.base p.width = 1 then 1 else 0)])
    ⟨_,rfl,congrArg some e,trivial⟩
  have keep : ∀ v ∈ planes t i d x, W v.1 = false := by
    simp [planes,loaded,pointers,bases,W]
  rcases count p.base p.width with one|two
  · have skip := b.jump (Entry.code t) (p := 95) (dest := 125) rfl
      (congrArg some (ite_eq_left one))
    obtain ⟨z,m,hz⟩ := (skip.keep (σ := []) trivial).leave trivial hy keep
    have eq : cells t i = p.work.field 4 (residue t i 0) := by
      funext v
      simp [cells,one]
    rw [eq]
    exact ⟨z,l.after m (fun _ _ h => h),hz.sub (Live.sub (by live))⟩
  · have take := b.fall (Entry.code t) (p := 95) (dest := 125) rfl
      (congrArg some (ite_eq_right (by omega)))
    obtain ⟨u,m,hu⟩ := (take.keep (σ := []) trivial).leave trivial hy keep
    obtain ⟨z,n,hz⟩ := aux a h two hd res hu
    have eq : cells t i = fun l => p.work.field 4 (residue t i 0) l ∨
        p.work.field 4 (residue t i 1) l := by
      funext v
      refine propext ⟨?_,fun h => h.elim (fun x => ⟨0,by omega,x⟩) (fun x => ⟨1,by omega,x⟩)⟩
      rintro ⟨j,hj,e⟩
      rw [two] at hj
      interval_cases j
      · exact .inl e
      · exact .inr e
    rw [eq]
    exact ⟨z,l.append (m.before n) (fun _ _ f => f),hz⟩

private theorem add (a : Data t M N) (h : i < p.width) (hx : x < 2^64)
    (sum : p.out.initialized N 8 (Row.word t i) ((lo d+x)%2^64))
    (hs : Abs s 125 (loaded t i d x)) :
    ∃ z, Lane (machine p) t blank M N s z (p.out.field 8 (Row.word t i)) ∧
      Abs z 127 (pointers t i) := by
  obtain ⟨y,l,hy⟩ := straight (R := blank) (M := M) (N := N) hs (Entry.code t)
    (Entry.window t) 1 [] ((111,u ((lo d+x)%2^64))::loaded t i d x) rfl
    ⟨congrArg some (by rw [sum_word hx (Hint.lo_lt d),Nat.add_comm]),by live⟩
  obtain ⟨z,m,hz⟩ := DigitStore.put (t := t) (R := blank) (M := M) (N := N)
    (pc := 126) (a := .disp 72 64 1114112) (b := 111) a.out a.admit
    (Row.word_fits a.act h le_rfl) rfl (by exact congrArg some (out_address t i)) rfl sum hy
  exact ⟨z,l.before m,hz.sub (Live.sub (by live))⟩

theorem row (a : Data t M N) (h : i < p.width) (hs : Abs s 82 (pointers t i)) :
    ∃ z, Lane (machine p) t (reads t i) M N s z (writes t i) ∧ Abs z 127 (pointers t i) := by
  obtain ⟨d,x,hd,digit,noise,res,sum⟩ := a.rows i h
  obtain ⟨y,l,hy⟩ := fetch a h digit noise hs
  obtain ⟨u,m,hu⟩ := residues a h hd res hy
  obtain ⟨z,n,hz⟩ := add a h noise.1 sum hu
  exact ⟨z,l.publish (m.append n (fun _ _ f => f)),hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Post

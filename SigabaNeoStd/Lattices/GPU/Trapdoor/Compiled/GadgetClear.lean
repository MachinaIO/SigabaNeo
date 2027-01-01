import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetPostControl

/-!
# Clearing all gadget rows after a failed column

A leader with a failed draw or a rejected input resets every row
before executing the same output loop as a successful leader.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Clear
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

open Entry (Params Id machine launch coeff rows Active Bounded)
open WorkLayout (pitch)
open LiftFix (lo)

variable {p : Params} {t : Id p} {s z : Thread} {ρ : SymRegs} {R W : WriteSet}
    {M N : Mem} {i x : ℕ} {d : ℤ}

open Post (prefixRows prefix_succ prefix_zero)
open Row (word)

def cleared (t : Id p) : WriteSet := fun l => ∃ i < p.width, p.out.field 8 (word t i) l

def frame (t : Id p) : SymRegs := (32,u p.width)::Context.destination t

private def counters (t : Id p) (i : ℕ) : SymRegs :=
  (45,u (1024*i))::(46,u i)::frame t

private theorem start (h : Bounded p) (hs : Abs s 49 (frame t)) :
    ∃ z, Lane (machine p) t blank M N s z blank ∧ Abs z 53 (counters t 0) := by
  obtain ⟨y,l,hy⟩ := straight (R := blank) (M := M) (N := N) hs (Entry.code t)
    (Entry.window t) 1 [] ((44,0)::frame t) rfl ⟨congrArg some (Post.nonempty h),by live⟩
  obtain ⟨a,m,ha⟩ := fall (R := blank) (M := M) (N := N) hy (Entry.code t)
    (p := 44) (dest := 132) rfl rfl
  obtain ⟨z,n,hz⟩ := straight (R := blank) (M := M) (N := N) ha (Entry.code t)
    (Entry.window t) 2 [] (counters t 0) rfl (by live)
  exact ⟨z,l.before (m.before n),hz⟩

private theorem one (fit : p.out.Fits p.heap (Row.span p.width))
    (admit : (launch p).Admits (kernel p.base p.width)) (a : Active t)
    (h : i < p.width) (hw : p.width ≤ 60)
    (zero : p.out.initialized N 8 (word t i) 0)
    (hs : Abs s 53 (counters t i)) :
    ∃ z, Lane (machine p) t blank M N s z (p.out.field 8 (word t i)) ∧
      Abs z (if i+1 < p.width then 53 else 61) (counters t (i+1)) := by
  have addr : addPtr p.out.addr (8*(rows+coeff t))+wide (u (1024*i)) (u 8) =
      addPtr p.out.addr (8*word t i) := by
    rw [stride (by omega) (by decide),Nat.mul_comm 1024 i,DigitStore.rowAddress]
  obtain ⟨y,l,hy⟩ := straight (R := blank) (M := M) (N := N) hs (Entry.code t)
    (Entry.window t) 3 [] ((49,0)::(48,addPtr p.out.addr (8*word t i))::counters t i)
    rfl ⟨rfl,congrArg some addr,by live⟩
  obtain ⟨b,m,hb⟩ := DigitStore.put (t := t) (R := blank) (M := M) (N := N)
    (pc := 56) (a := .disp 48 64 0) (b := 49) fit admit (Row.word_fits a h le_rfl)
    rfl rfl rfl zero hy
  obtain ⟨c,n,hc⟩ := straight (R := blank) (M := M) (N := N) hb (Entry.code t)
    (Entry.window t) 3 [] ((50,if i+1 < p.width then 1 else 0)::counters t (i+1)) rfl
    ⟨congrArg some (Post.compare h hw),congrArg some (Post.advance_word h hw),
      congrArg some (Read.nextWord (by omega)),by live⟩
  obtain ⟨z,q,hz⟩ := Post.repeatIf (t := t) (M := M) (N := N) (pc := 60) (r := 50)
    (dest := 53) (ρ := counters t (i+1)) (i := i+1)
    (by simp [counters,frame,Context.destination,Entry.initial]) rfl hc
  exact ⟨z,l.before (m.after (n.before q) (fun _ _ f => f)),hz⟩

theorem run (h : Bounded p) (fit : p.out.Fits p.heap (Row.span p.width))
    (admit : (launch p).Admits (kernel p.base p.width)) (a : Active t)
    (zeros : ∀ i < p.width, p.out.initialized N 8 (word t i) 0)
    (hs : Abs s 49 (frame t)) :
    ∃ z, Lane (machine p) t R M N s z (cleared t) ∧ Abs z 61 (Post.arguments t) := by
  let row := fun i => p.out.field 8 (word t i)
  have loop (i : ℕ) (le : i ≤ p.width) :
      ∃ z, Lane (machine p) t blank M N s z (prefixRows row i) ∧
        Abs z (if i < p.width then 53 else 61) (counters t i) := by
    induction i with
    | zero =>
      rw [ite_eq_left (show 0 < p.width from h.width.1),← prefix_zero]
      exact start h hs
    | succ i ih =>
      have hi : i < p.width := le
      obtain ⟨y,l,hy⟩ := ih hi.le
      rw [ite_eq_left hi] at hy
      obtain ⟨z,m,hz⟩ := one (M := M) fit admit a hi h.width.2 (zeros i hi) hy
      rw [← prefix_succ]
      exact ⟨z,l.append m (fun _ _ f => f),hz⟩
  obtain ⟨z,l,hz⟩ := loop p.width le_rfl
  rw [ite_eq_right (lt_irrefl _)] at hz
  exact ⟨z,Spec.inputs l (fun _ f => f.elim),hz.sub (Live.sub (by live))⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Clear

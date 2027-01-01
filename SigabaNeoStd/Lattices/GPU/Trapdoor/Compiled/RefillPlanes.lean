import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillLoad
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillAdvance

/-!
# All eleven updates, with one reused shared array and a final barrier
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

open PtxSym.Block.Warp

open DecisionFirst (Request stable stable_field stable_ext args_stable)
variable {σ : Shape} {base w : ℕ} {key draw work : Buffer} {k : ℕ} {heap : List Alloc} {a : Request}
    {f : Data} {t : Id} {s : Thread} {M N : Mem} {R : WriteSet} {j x : ℕ}

set_option exponentiation.threshold 400

def Data.total (f : Data) (j : ℕ) :=
  Accumulator.addTerms f.sum (fun i => Reduction.block (f.parts i)) (fun i => 24*i) j

def Data.acc (f : Data) (j : ℕ) := (f.total j).toNat

theorem Shape.Input.total_eq (h : σ.Input base w key draw work k heap f a) (j : ℕ) :
    f.total j = (f.sum + ∑ i ∈ Finset.range j, Reduction.block (f.parts i)*2^(24*i) : ℤ) % 2^352 :=
  Accumulator.addTerms_eq _ _ _ (fun i _ => h.total i)

theorem Shape.Input.acc_zero (h : σ.Input base w key draw work k heap f a) : f.acc 0 = f.sum := by
  rw [Data.acc,h.total_eq]
  have := h.acc
  simp only [Finset.range_zero,Finset.sum_empty,add_zero]
  omega

theorem Shape.Input.acc_succ (h : σ.Input base w key draw work k heap f a) (j : ℕ) :
    f.acc (j+1) = update (f.acc j) (Reduction.block (f.parts j)) j := by
  have hn : 0 ≤ f.total j := by rw [h.total_eq];omega
  rw [update,show (f.acc j : ℤ) = f.total j from Int.toNat_of_nonneg hn]
  rfl

def scratch (f : Data) (j : ℕ) (m : Mem) := install (fun _ => f.parts j) m

theorem scratch_eq (f : Data) (j : ℕ) (m : Mem) (l : Loc) (h : stable l) :
    m l = scratch f j m l := DecisionFirst.outside (stable_ext _ h) _ _

def inputs (l : Loc) := stable l ∨ area 0 l

theorem Shape.Input.advance (h : σ.Input base w key draw work k heap f a) (hj : j < 11)
    {b : ℤ} (hb : t.2.val = 0 → b = Reduction.block (f.parts j))
    (hs : Abs s (σ.pc 232) (liveAt (result (.refill σ)) b (frame (u work.addr) j (f.acc j)) t.2.val)) :
    let P := σ.machine base w key draw work k heap
    ∃ z, Lane P t R M N s z blank ∧ Abs z (if j+1 < 11 then 43 else σ.pc 524)
      (list (frame (u work.addr) (j+1) (f.acc (j+1))) t.2.val) := by
  intro P
  have dev := σ.layout base w key draw work k heap
  obtain ⟨b,r,ha⟩ := add (R := R) (M := M) (N := N) (dev.code t) hj (h.total _) hb hs
  rw [← h.acc_succ] at ha
  obtain ⟨z,p,hz⟩ := advancePlane (R := R) (M := M) (N := N) (dev.code t) (dev.window t) hj ha
  exact ⟨z,r.before p,hz⟩

theorem Shape.Input.follow (h : σ.Input base w key draw work k heap f a) (hj : j+1 < 11)
    {g : Files (1*1*1)}
    (hs : ∀ t, blockOf zero t →
      Abs (g t) (σ.pc 162) (waiting (.refill σ) (u work.addr) j (f.acc j) t.2.val)) :
    let P := σ.machine base w key draw work k heap
    Source (.refill σ) P zero inputs g (scratch f j P.init) (u work.addr) (j+1) (f.acc (j+1))
      (f.parts (j+1)) := by
  have dev := σ.layout base w key draw work k heap
  intro P w
  let M := scratch f j P.init
  obtain ⟨y,r,hy⟩ := consume (σ := .refill σ) dev (installed (fun _ => f.parts j) P.init 0) hs w
  refine ⟨y,r.inputs (fun _ => Or.inr),?_⟩
  intro t ht
  obtain ⟨s,b,p,hb,eq⟩ := hy _ ht
  obtain ⟨z,q,hz⟩ := h.advance (t := t) (R := blank) (M := M) (N := M) (j := j)
    (by omega) eq hb
  rw [ite_eq_left hj] at hz
  obtain ⟨z',q',hz'⟩ := h.load hj (scratch_eq f j P.init) t hz
  have link : Lane P t stable M M (y t) z blank :=
    Block.Spec.inputs (p.before q) (fun _ e => e.elim)
  exact ⟨z',Block.Spec.inputs (link.before q') (fun _ => Or.inl),hz'⟩

theorem Shape.Input.reduce (h : σ.Input base w key draw work k heap f a) (hj : j < 11) :
    let P := σ.machine base w key draw work k heap
    ∃ g : Files (1*1*1), Block.Spec P (blockOf zero) 2 inputs (area 0) (initial P)
      ⟨g,scratch f j P.init⟩ ∧
      ∀ t, blockOf zero t →
        Abs (g t) (σ.pc 162) (waiting (.refill σ) (u work.addr) j (f.acc j) t.2.val) := by
  intro P
  have dev := σ.layout base w key draw work k heap
  induction j with
  | zero =>
    rw [h.acc_zero]
    have fresh : ∀ l, area 0 l → ¬stable l := by
      rintro l ⟨_,e⟩
      obtain ⟨_,_,rfl⟩ := owns e
      exact fun a => a
    obtain ⟨g,r,e⟩ := h.firstPlane.publish dev hj (fun _ => fresh)
      (installed (fun _ => f.parts 0) P.init 0)
    exact ⟨g,r.inputs (fun _ => Or.inl),e⟩
  | succ j ih =>
    obtain ⟨g,r,hg⟩ := ih (by omega)
    obtain ⟨y,p,hy⟩ := (h.follow hj hg).publish dev hj (fun e => by omega)
      (installed (fun _ => f.parts (j+1)) P.init 0)
    exact ⟨y,r.overwrite p (fun l e hn => scratch_eq f j P.init l (e.resolve_right hn)),hy⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill

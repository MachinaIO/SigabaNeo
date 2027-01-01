import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionAdvance

/-!
# Running the one or three planes and recovering the scaled norm
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 4400000

open PtxSym.Block.Warp
open Refill (list liveAt result Source waiting consume)

set_option exponentiation.threshold 400

variable {base w j : ℕ} {key draw work coins : Buffer} {heap : List Alloc} {f : Data}
    {t : Id} {s : Thread} {M N : Mem} {R : WriteSet}

def Data.prefix (f : Data) (base j : ℕ) :=
  Accumulator.addTerms 0 (fun i => Reduction.block (f.parts i))
    (fun i => 208-Decision.shift base+i*Decision.shift base) j

def Data.acc (f : Data) (base j : ℕ) := (f.prefix base j).toNat

theorem Input.prefix_eq (h : Input base w key draw work coins heap f) (hj : j ≤ count base) :
    f.prefix base j =
      ((∑ i ∈ Finset.range j, Reduction.block (f.parts i) * 2^(i*Decision.shift base)) *
        2^(208-Decision.shift base) : ℤ) % 2^352 := by
  rw [Data.prefix,Accumulator.addTerms_eq _ _ _ (fun i hi => h.small i (by omega)),zero_add,
    Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [pow_add]; ring

theorem Input.acc_succ (h : Input base w key draw work coins heap f) (hj : j < count base) :
    f.acc base (j+1) = update base (f.acc base j) (Reduction.block (f.parts j)) j := by
  have hn : 0 ≤ f.prefix base j := by rw [h.prefix_eq hj.le]; omega
  rw [update,show (f.acc base j : ℤ) = f.prefix base j from Int.toNat_of_nonneg hn]
  rfl

theorem Input.acc_eq (h : Input base w key draw work coins heap f)
    (hd : 0 ≤ f.total base) (hb : scaled base (f.total base) < 2^352) :
    f.acc base (count base) = scaled base (f.total base) := by
  have e : (scaled base (f.total base) : ℤ) = f.total base * 2^(208-Decision.shift base) := by
    simp [scaled,Int.toNat_of_nonneg hd]
  rw [Data.acc,h.prefix_eq le_rfl]
  change (f.total base * 2^(208-Decision.shift base) % 2^352).toNat = _
  rw [← e,Int.emod_eq_of_lt (by omega) (by omega),Int.toNat_natCast]

theorem planeMem_eq (f : Data) (j : ℕ) (m : Mem) (l : Loc) (h : stable l) :
    m l = planeMem f j m l := outside (stable_ext _ h) _ _

def inputs (l : Loc) := stable l ∨ area 0 l

theorem Input.advance (h : Input base w key draw work coins heap f) (hj : j < count base)
    {b : ℤ} (hb : t.2.val = 0 → b = Reduction.block (f.parts j))
    (hs : Abs s 233 (liveAt (result (pass base)) b (regs base w work j (f.acc base j)) t.2.val)) :
    let P := machine base w key draw work coins heap
    ∃ z, Lane P t R M N s z blank ∧ Abs z (if j+1 < count base then 46 else 559)
      (list (regs base w work (j+1) (f.acc base (j+1))) t.2.val) := by
  intro P
  have dev := layout base w key draw work coins heap
  obtain ⟨b,r,ha⟩ := addPlane (R := R) (M := M) (N := N) (dev.code t) (dev.window t) t.2.isLt
    (hj.trans_le (count_range base).2) (h.small j hj) hb hs
  rw [← h.acc_succ hj] at ha
  obtain ⟨z,p,hz⟩ := nextPlane (R := R) (M := M) (N := N) (dev.code t) (dev.window t) h.width hj ha
  exact ⟨z,r.before p,hz⟩

theorem Input.follow (h : Input base w key draw work coins heap f) (hj : j+1 < count base)
    {g : Files (1*1*1)}
    (hs : ∀ t, blockOf zero t →
      Abs (g t) 163 (waiting (pass base) (plane base w work j) j (f.acc base j) t.2.val)) :
    let P := machine base w key draw work coins heap
    Source (pass base) P zero inputs g (planeMem f j P.init) (plane base w work (j+1)) (j+1)
      (f.acc base (j+1)) (f.parts (j+1)) := by
  have dev := layout base w key draw work coins heap
  intro P q
  let M := planeMem f j P.init
  obtain ⟨y,r,hy⟩ := consume (σ := pass base) (base := base) (width := w) dev
    (installed (fun _ => f.parts j) P.init 0) hs q
  refine ⟨y,r.inputs (fun _ => Or.inr),?_⟩
  intro t ht
  obtain ⟨s,b,p,hb,eq⟩ := hy _ ht
  obtain ⟨z,v,hz⟩ := h.advance (t := t) (R := blank) (M := M) (N := M) (j := j)
    (by omega) eq hb
  rw [ite_eq_left hj] at hz
  obtain ⟨z',q',hz'⟩ := h.load hj (planeMem_eq f j P.init) t hz
  have link : Lane P t stable M M (y t) z blank :=
    Block.Spec.inputs (p.before v) (fun _ e => e.elim)
  exact ⟨z',Block.Spec.inputs (link.before q') (fun _ => Or.inl),hz'⟩

theorem Input.reduce (h : Input base w key draw work coins heap f) (ok : f.status = 0)
    (hj : j < count base) :
    let P := machine base w key draw work coins heap
    ∃ g : Files (1*1*1), Block.Spec P (blockOf zero) 2 inputs (area 0) (initial P)
      ⟨g,planeMem f j P.init⟩ ∧
      ∀ t, blockOf zero t →
        Abs (g t) 163 (waiting (pass base) (plane base w work j) j (f.acc base j) t.2.val) := by
  intro P
  have dev := layout base w key draw work coins heap
  have n := count_range base
  induction j with
  | zero =>
    have fresh : ∀ l, area 0 l → ¬stable l := by
      rintro l ⟨_,e⟩
      obtain ⟨_,_,rfl⟩ := owns e
      exact fun a => a
    obtain ⟨g,r,e⟩ := (h.firstPlane ok).publish (base := base) (width := w) dev
      (by decide) (fun _ => fresh) (installed (fun _ => f.parts 0) P.init 0)
    exact ⟨g,r.inputs (fun _ => Or.inl),e⟩
  | succ j ih =>
    obtain ⟨g,r,hg⟩ := ih (by omega)
    obtain ⟨y,p,hy⟩ := (h.follow hj hg).publish (base := base) (width := w) dev
      (by omega) (fun e => by omega) (installed (fun _ => f.parts (j+1)) P.init 0)
    exact ⟨y,r.overwrite p (fun l e hn => planeMem_eq f j P.init l (e.resolve_right hn)),hy⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst

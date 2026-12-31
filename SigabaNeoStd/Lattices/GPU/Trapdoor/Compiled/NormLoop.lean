import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormLoad
import SigabaNeoStd.GPU.PTX.Block.InPlace

/-!
# All 124 visits of each thread before the CTA reduction
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 420000

open Recovery

variable {key : Buffer} {heap : List Alloc} {f : Data} {j : ℕ}

def atStep (key : Buffer) (f : Data) (t : Id) (j : ℕ) (s : Thread) :=
  Abs s (if j < 124 then 12 else 30) (atLoop key f t j)

def keep (key : Buffer) : SymRegs := [(4,u key.addr)]

theorem add (f : Data) (t : Id) (j : ℕ) :
    u (accum f t.1.val t.2.val j) + sx32 (u (centered (sample f t j).val).natAbs) =
      u (accum f t.1.val t.2.val (j+1)) := by
  rw [extend (centered_lt _),← UInt64.ofNat_add,accum,accum,Finset.sum_range_succ]
  rfl

theorem branch (key : Buffer) (heap : List Alloc) (f : Data) (t : Id) {s : Thread} (i : ℕ)
    (hs : Abs s 29 ((26,counter i)::atLoop key f t i)) :
    let P := machine key heap
    ∃ z, Lane P t blank P.init (memory key f) s z blank ∧ atStep key f t i z := by
  intro P
  have hc : (P.env t).code = norm_kernel.body := rfl
  have ins : norm_kernel.body[29]? = some (some (26,true),.bra 12) := rfl
  have sub (v : UInt64) : Live ((26,v)::atLoop key f t i) (atLoop key f t i) :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  by_cases hi : i < 124
  · rw [counter,ite_eq_left hi] at hs
    obtain ⟨z,go,hz⟩ := taken (M := P.init) (N := memory key f) (R := blank) (v := 1)
      hs hc ins rfl (by decide)
    exact ⟨z,go,by rw [atStep,ite_eq_left hi];exact hz.sub (sub _).sub⟩
  · rw [counter,ite_eq_right hi] at hs
    obtain ⟨z,go,hz⟩ := fall (M := P.init) (N := memory key f) (R := blank) hs hc ins rfl
    exact ⟨z,go,by rw [atStep,ite_eq_right hi];exact hz.sub (sub _).sub⟩

theorem visit (h : Input key heap f) (t : Id) (hj : j < 124) (a : Thread)
    (ha : atStep key f t j a) :
    let P := machine key heap
    ∃ z, Lane P t (fields key t j) P.init (memory key f) a z (fields key t j) ∧
      atStep key f t (j+1) z := by
  intro P
  rw [atStep,ite_eq_left hj] at ha
  obtain ⟨b,pre,hb⟩ := front h t hj ha
  have hc : (P.env t).code = norm_kernel.body := rfl
  have hw : (P.env t).window = 0 := window (args := [key.addr]) (heap := heap) norm_kernel t
  obtain ⟨d,wr,hd⟩ := Block.block (P := P) (t := t) (M := P.init) (N := memory key f) (R := blank)
    hb hc hw 8 [] [fields key t j] ((26,counter (j+1))::atLoop key f t (j+1)) rfl
    (fun _ _ e => e.elim) ⟨replace h t hj,congrArg some (again t hj),congrArg some (bump t hj),
       congrArg some (add f t j),rfl,rfl,rfl,rfl,rfl,trivial⟩
  simp only [written,blank,or_false] at wr
  obtain ⟨z,go,hz⟩ := branch key heap f t (j+1) hd
  exact ⟨z,pre.publish (wr.after go (fun _ _ e => e.elim)),hz⟩

theorem beginBlock (h : Input key heap f) (c : Group) :
    Begin (n := 31*1*1) (machine key heap) ports c (keep key) (terms f c)
      argsOnly (payload key) (memory key f) := by
  intro t ht
  change Id at t
  change t.1 = c at ht
  subst c
  let P := machine key heap
  obtain ⟨s,go,hs⟩ := boot h t
  obtain ⟨z,run,hz⟩ := Lane.mapInPlace (P := P) (t := t) (M := P.init) (N := memory key f)
    (n := 124) (s := s) (atStep key f t) (fields key t) (fun _ hj => visit h t hj)
    (fun _ hj _ hk _ a b => (exclusive hj hk a b).2) hs
  refine ⟨z,?_,?_⟩
  · exact Lane.before (Block.Spec.inputs go (fun _ a => Or.inl a))
      (Block.Spec.inputs run (fun _ e => .inr e))
  · have lim : accum f t.1.val t.2.val 124 < 2^64 :=
      (acc_le _ _ _ _).trans_lt (by decide)
    have hlo : lo (terms f t.1.val t.2.val) = accum f t.1.val t.2.val 124 := by
      unfold terms lo
      omega
    have hhi : hi (terms f t.1.val t.2.val) = 0 := by
      unfold terms hi
      omega
    exact hz.sub (Live.sub (ρ := atLoop key f t 124)
      ⟨congrArg some (congrArg u hlo.symm),congrArg some (congrArg u hhi.symm),rfl,rfl,trivial⟩)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm

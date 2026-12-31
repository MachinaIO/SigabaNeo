import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormLoad
import SigabaNeoStd.GPU.PTX.Block.InPlace

/-!
# All (4*w) visits of each thread before the CTA reduction
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

open Recovery KeyLayout

variable {w : ℕ}

variable {key : Buffer} {heap : List Alloc} {f : Data} {j : ℕ}

def atStep (key : Buffer) (f : Data) (t : Id w) (j : ℕ) (s : Thread) :=
  Abs s (if j < (4*w) then 12 else 30) (atLoop key f t j)

def keep (key : Buffer) : SymRegs := [(4,u key.addr)]

theorem add (f : Data) (t : Id w) (j : ℕ) :
    u (accum w f t.1.val t.2.val j) + sx32 (u (centered (sample f t j).val).natAbs) =
      u (accum w f t.1.val t.2.val (j+1)) := by
  rw [extend (centered_lt _),← UInt64.ofNat_add,accum,accum,Finset.sum_range_succ]
  rfl

theorem branch (key : Buffer) (heap : List Alloc) (f : Data) (t : Id w) {s : Thread} (i : ℕ)
    (hs : Abs s 29 ((26,counter w i)::atLoop key f t i)) :
    let P := machine w key heap
    ∃ z, Lane P t blank P.init (memory w key f) s z blank ∧ atStep key f t i z := by
  intro P
  have hc : (P.env t).code = (kernel w).body := rfl
  have ins : (kernel w).body[29]? = some (some (26,true),.bra 12) := rfl
  have sub (v : UInt64) : Live ((26,v)::atLoop key f t i) (atLoop key f t i) :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  by_cases hi : i < (4*w)
  · rw [counter,ite_eq_left hi] at hs
    obtain ⟨z,go,hz⟩ := taken (M := P.init) (N := memory w key f) (R := blank) (v := 1)
      hs hc ins rfl (by decide)
    exact ⟨z,go,by rw [atStep,ite_eq_left hi];exact hz.sub (sub _).sub⟩
  · rw [counter,ite_eq_right hi] at hs
    obtain ⟨z,go,hz⟩ := fall (M := P.init) (N := memory w key f) (R := blank) hs hc ins rfl
    exact ⟨z,go,by rw [atStep,ite_eq_right hi];exact hz.sub (sub _).sub⟩

theorem visit (h : Input w key heap f) (t : Id w) (hj : j < (4*w)) (a : Thread)
    (ha : atStep key f t j a) :
    let P := machine w key heap
    ∃ z, Lane P t (fields key t j) P.init (memory w key f) a z (fields key t j) ∧
      atStep key f t (j+1) z := by
  intro P
  have small := h.width
  rw [atStep,ite_eq_left hj] at ha
  obtain ⟨b,pre,hb⟩ := front h t hj ha
  have hc : (P.env t).code = (kernel w).body := rfl
  have hw : (P.env t).window = 0 := window (args := [key.addr]) (heap := heap) (kernel w) t
  obtain ⟨d,wr,hd⟩ := Block.block (P := P) (t := t) (M := P.init) (N := memory w key f) (R := blank)
    hb hc hw 8 [] [fields key t j] ((26,counter w (j+1))::atLoop key f t (j+1)) rfl
    (fun _ _ e => e.elim) ⟨replace h t hj,by
      refine Immediate.alu rfl ?_
      refine Immediate.step (k := w*1024) (x := low32 (u (j*256+t.2.val)+256))
        (v := counter w (j+1)) (by omega) rfl ?_ ?_
      · change some (if (low32 (u (j*256+t.2.val)+256)).toNat%2^32 <
          (u (w*1024)).toNat%2^32 then (1:UInt64) else 0) = _
        rw [toNat_ofNat_lt (by omega : w*1024 < 2^64),Nat.mod_eq_of_lt (by omega : w*1024 < 2^32),
          again small t hj]
      · exact ⟨rfl,congrArg some (bump small t hj),congrArg some (add f t j),
          rfl,rfl,rfl,rfl,rfl,trivial⟩⟩
  simp only [written,blank,or_false] at wr
  obtain ⟨z,go,hz⟩ := branch key heap f t (j+1) hd
  exact ⟨z,pre.publish (wr.after go (fun _ _ e => e.elim)),hz⟩

theorem beginBlock (h : Input w key heap f) (c : Group w) :
    Begin (n := w*1*1) (machine w key heap) ports c (keep key) (terms w f c)
      argsOnly (payload (w := w) key) (memory w key f) := by
  intro t ht
  change Id w at t
  change t.1 = c at ht
  subst c
  let P := machine w key heap
  obtain ⟨s,go,hs⟩ := boot h t
  have h0 : atStep key f t 0 s := by
    rw [atStep,ite_eq_left (by have := h.positive; omega : 0 < 4*w)]
    exact hs
  obtain ⟨z,run,hz⟩ := Lane.mapInPlace (P := P) (t := t) (M := P.init) (N := memory w key f)
    (n := (4*w)) (s := s) (atStep key f t) (fields key t) (fun _ hj => visit h t hj)
    (fun _ hj _ hk _ a b => (exclusive hj hk a b).2) h0
  rw [atStep,ite_eq_right (lt_irrefl (4*w))] at hz
  refine ⟨z,?_,?_⟩
  · exact Lane.before (Block.Spec.inputs go (fun _ a => Or.inl a))
      (Block.Spec.inputs run (fun _ e => .inr e))
  · have lim : accum w f t.1.val t.2.val (4*w) < 2^64 :=
      (acc_le (w := w) _ _ _ _).trans_lt (by have := h.width; omega)
    have hlo : lo (terms w f t.1.val t.2.val) = accum w f t.1.val t.2.val (4*w) := by
      unfold terms lo
      omega
    have hhi : hi (terms w f t.1.val t.2.val) = 0 := by
      unfold terms hi
      omega
    exact hz.sub (Live.sub (ρ := atLoop key f t (4*w))
      ⟨congrArg some (congrArg u hlo.symm),congrArg some (congrArg u hhi.symm),rfl,rfl,trivial⟩)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm

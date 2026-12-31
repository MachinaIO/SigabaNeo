import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormStart

/-!
# The in-place Gram row loop, from its global load through the signed maximum
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

open Recovery KeyLayout

variable {w : ℕ}

variable {key : Buffer} {heap : List Alloc} {f : Data} {j : ℕ}

def sample (f : Data) (t : Id w) (j : ℕ) := f (pos w t.1.val t.2.val j)

def operands (key : Buffer) (f : Data) (t : Id w) (j : ℕ) :=
  let x := centered (sample f t j).val
  [(21,u (u32 (-x))),(19,u (u32 x)),(15,pointer key t j)] ++ atLoop key f t j

theorem read (h : Input w key heap f) (t : Id w) (hj : j < (4*w)) :
    let P := machine w key heap
    Load (P.env t) (fields key t j) P.init (.sp .global) 4
      (off (pointer key t j) (4*gramHi w)).toNat (u (sample f t j).val).toNat := by
  intro P
  rw [address h.width key t hj,toNat_ofNat_lt ((sample f t j).val_lt.trans (by decide))]
  have := sizes w
  have hi := pos_lt t hj
  exact Buffer.load h.target h.admit rfl (.inl rfl) (by omega) t
    (fun _ e => e) (h.data _ hi)

theorem replace (h : Input w key heap f) (t : Id w) (hj : j < (4*w)) :
    Store ((machine w key heap).env t) (memory w key f) (.sp .global) 4
      (off (pointer key t j) (4*gramHi w)).toNat
      (Lift.reduceWord (u (u32 (centered (sample f t j).val))) 1811939329).toNat (fields key t j) := by
  have := sizes w
  have hi := pos_lt t hj
  obtain ⟨ls,he,hl,hn,hw,hv⟩ := Buffer.store (i := gramHi w+pos w t.1.val t.2.val j)
    h.target h.admit rfl (.inl rfl) (by omega) t (values w f)
  rw [address h.width key t hj,encode (centered_lt _)]
  refine ⟨ls,he,hl,hn,hw,?_⟩
  intro k l e
  obtain ⟨_,_,rfl⟩ := (hw l).mpr (List.mem_of_getElem? e)
  have val := hv k _ e
  simp only [values,Nat.add_sub_cancel_left] at val
  exact val

theorem front (h : Input w key heap f) (t : Id w) (hj : j < (4*w)) {s : Thread}
    (hs : Abs s 12 (atLoop key f t j)) :
    let P := machine w key heap
    ∃ b, Lane P t (fields key t j) P.init (memory w key f) s b blank ∧
      Abs b 21 ((20,u (centered (sample f t j).val).natAbs)::operands key f t j) := by
  intro P
  have hc : (P.env t).code = (kernel w).body := rfl
  have hw : (P.env t).window = 0 := window (args := [key.addr]) (heap := heap) (kernel w) t
  let a := sample f t j
  have neg : low32 (0-center32 (u a.val)) = u (u32 (-centered a.val)) := by
    rw [center32_eq,negate]
  obtain ⟨b,pre,hb⟩ := straight (P := P) (t := t) (R := fields key t j) (M := P.init)
    (N := memory w key f) hs hc hw 8 [u a.val] (operands key f t j) rfl
    ⟨read h t hj,congrArg some neg,congrArg some (center32_eq a),rfl,
     rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  obtain ⟨z,go,hz⟩ := magnitudeStep (P := P) (t := t) (R := fields key t j) (M := P.init)
    (N := memory w key f) hb hc rfl rfl rfl (centered_lt a)
  exact ⟨z,pre.before go,hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm

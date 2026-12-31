import SigabaNeoStd.GPU.PTX.Block.Output

namespace PtxSym.Block
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-! Independent threads may leave part of the result untouched, as for
the zeroed gaps of a block-diagonal copy. Every such byte and the status
must already have the right value on entry. -/

def independent (C : List PInstr) : Bool := C.all fun i => match i.2 with
  | .bar _ _ _ | .barWarp _ | .shfl .. | .vote .. => false
  | _ => true

variable {T : Type} {P : Machine T} {O : ℕ} {W R U : Loc → Prop} {y : State T}
  {C : List PInstr} {sizes : Fin O → ℕ} {views : Fin O → ByteArray}

theorem independent.not_reached {e : Env Reg Loc} {s : Thread} {sc : Scope}
    (h : independent C) (hc : e.code = C) (hs : reached e s sc) : False := by
  unfold independent at h
  cases sc <;> simp only [reached,hc] at hs
  · have := List.all_eq_true.mp h _ (List.mem_of_getElem? hs);cases this
  · have := List.all_eq_true.mp h _ (List.mem_of_getElem? hs);cases this
  · split at hs <;> first
    | contradiction
    | rename_i eq;have := List.all_eq_true.mp h _ (List.mem_of_getElem? eq);cases this

theorem Spec.independent (run : Spec P (fun _ => True) 0 R W (initial P) y)
    (code : ∀ t, (P.env t).code = C) (h : Block.independent C) :
    Spec P (fun _ => True) 2 R W (initial P) y := by
  apply run.lift (by decide)
  intro t sc _ _ _ s hs u _
  exact (independent.not_reached h (code t) hs).elim

theorem Spec.frame (run : Spec P (fun _ => True) 2 R W (initial P) y)
    (before : ∀ l, U l → ¬ W l → y.mem l = P.init l) :
    Spec P (fun _ => True) 2 (fun _ => True) (fun l => W l ∨ U l) (initial P) y := by
  classical
  obtain ⟨k,hk⟩ := run
  refine ⟨k,fun v hv => ?_⟩
  let H (x : State T) := ∀ l, U l → ¬ W l → y.mem l = x.mem l
  have start : H v := fun l hl hw => (before _ hl hw).trans (hv.bytes _ trivial)
  have keep := (hk v (hv.restrict (fun _ => id) (fun _ _ => trivial))).protect
    (U := fun l => W l ∨ U l) (S := fun _ => True) start
    (fun _ _ => trivial) (fun _ => Or.inl)
    (fun _ _ h eq l hl hw => (eq l hl hw).trans (h.bytes l (.inl trivial)))
    (fun _ _ _ h eq l hl hw => (eq l hl hw).trans (h.1.bytes l hw))
  apply keep.map
  rintro u ⟨hu,z⟩
  exact ⟨hu.threads,fun l hl => if h : W l then hu.bytes l h else z l (hl.resolve_left h) h⟩

theorem Spec.readback (run : Spec P (fun _ => True) 0 R W (initial P) y)
    (code : ∀ t, (P.env t).code = C) (h : Block.independent C)
    (allowed : ∀ l, W l → writable P O l)
    (done : Ended P y)
    (zero : ∀ j < 4, P.init (.heap 5 j) = .num 0)
    (size : ∀ i, (views i).size = sizes i)
    (good : ∀ l, changed O sizes l → y.mem l = results P.init 0 views l)
    (unwritten : ∀ i j, j < sizes i → ¬ W (.heap (6+i.val) j) →
      P.init (.heap (6+i.val) j) = .num ((views i).data.getD j 0).toNat) :
    Executes P sizes 0 views := by
  have init : ∀ l, changed O sizes l → ¬ W l → y.mem l = P.init l := by
    intro l hl hw
    rw [good l hl]
    rcases hl with ⟨j,hj,rfl⟩ | ⟨i,j,hj,rfl⟩
    · rw [Nat.zero_add,zero j hj]
      simp [results,bits]
    · rw [Nat.zero_add,results_view]
      rw [Nat.zero_add] at hw
      exact (unwritten _ _ hj hw).symm
  exact ((run.independent code h).frame init).executes
    (fun l a => a.elim (allowed l) (fun e => e.writable)) done
    (fun _ a => results_ok (M := P.init) size (fun l hl =>
      (good l hl).symm.trans (a l (.inr hl))))

end PtxSym.Block

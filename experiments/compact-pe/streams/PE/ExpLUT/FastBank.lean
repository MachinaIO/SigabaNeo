import PE.ExpLUT.StableWords
import PE.ExpLUT.FastFlow

/-! # Reading and writing streams through the circuit store -/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Fast
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Stripes Stripes.Grid FlatTree
open Sweep (Bounds transfer transfer_run constant constant_run scanTo writes_before writes_frame)
open FlatPass (rows)
open RotatePlanes (Plane)

variable {D : Dims} {κ r R v j d : ℕ} {p : Plan} {e : Env} {s t : Bank D}
  {x y : Mem D} {g : Shape}


open StableRoute (vals flag)
variable {b : String} {F S : ℕ} {a : Store}
  {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]

theorem addr (room : Sweep.Room D p e F) (nz : 0 < F) (hb : b ∈ localNames) :
    FitsRef D κ p e (ptr b) F :=
  ⟨by change 0 + F ≤ cap D p b; rw [zero_add]; exact room.fits hb,nz⟩

theorem vals_lt (x : Mem D) (F : ℕ) :
    ∀ y ∈ vals x (List.range F), y < 2^D.K := by
  intro y hy
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
  exact word_bound _

theorem vals_all (x : Mem D) (F : ℕ) :
    (vals x (List.range F)).all (fun y => decide (y < 2^D.K)) = true := by
  simpa using vals_lt x F

theorem read (ha : Stored p s a) (h : FitsRef D κ p e (ptr b) F)
    (hx : Has (s b) 0 F x) :
    (readRef κ a e (ptr b) F : m (List ℕ)) = pure (vals x (List.range F)) := by
  rw [readRef_eq κ (ha.atRef h) (by rw [bytes_size]; exact h.1)]
  congr 1
  change ((bytes p s b).toList.drop 0).take F = _
  rw [List.drop_zero]
  have hc : F ≤ cap D p b := by simpa using (show 0 + F ≤ cap D p b from h.1)
  apply List.ext_getElem
  · simp [vals,hc]
  intro i hi _
  have lt : i < F := by simpa [hc] using hi
  have eq := hx i lt
  rw [zero_add] at eq
  rw [List.getElem_take]
  simp [bytes,vals,eq]

theorem write_values (x : Mem D) (h : F ≤ cap D p b) :
    wr (bytes p s b) 0 (vals x (List.range F)) = bytes p (Sweep.writes s b F x) b := by
  apply Array.ext'
  have len : (vals x (List.range F)).length = F := by simp [vals]
  simp only [wr,List.toList_toArray,len,List.take_zero,List.nil_append,zero_add]
  apply List.ext_getElem
  · simp only [List.length_append,len,List.length_drop,Array.length_toList,bytes_size]
    omega
  intro i _ _
  by_cases lt : i < F
  · rw [List.getElem_append_left (by omega)]
    simp [bytes,vals,Sweep.writes,lt]
  · rw [List.getElem_append_right (by omega),List.getElem_drop]
    simp [bytes,vals,Sweep.writes,lt,Nat.add_sub_of_le (show F ≤ i by omega)]

theorem write (x : Mem D) (buf : BuffersOK S) (ha : Stored p s a)
    (h : FitsRef D κ p e (ptr b) F) (hk : e "K" = D.K) :
    (writeRef (explutCircuit S) κ a e (ptr b) (vals x (List.range F)) : m Store) =
      pure (a.put b (bytes p (Sweep.writes s b F x) b)) := by
  have hc : F ≤ cap D p b := by simpa using (show 0 + F ≤ cap D p b from h.1)
  rw [writeRef_eq (explutCircuit S) κ (ha.atRef h) (buf _ h.name)
    (by rw [bytes_size,show (vals x (List.range F)).length = F by simp [vals]]; exact h.1)
    (by simpa only [Size.eval,hk] using vals_lt x F)]
  change pure (a.put b (wr (bytes p s b) 0 (vals x (List.range F)))) = _
  rw [write_values x hc]

theorem store_values (x : Mem D) (ha : Stored p s a) (h : FitsRef D κ p e (ptr b) F) :
    let t := Sweep.writes s b F x
    let a' := a.put b (bytes p t b)
    Stored p t a' ∧ Stripes.Frame a a' := by
  have hb : b ∈ scratchNames := h.name
  constructor
  · intro c hc
    by_cases he : c = b
    · subst c
      exact lookup_put_self' _ _ _ (by rw [ha _ hb]; rfl)
    · rw [lookup_put_ne' _ _ _ _ he,ha _ hc]
      simp only [bytes,Sweep.writes,Function.update_of_ne he]
  · intro c hc
    exact lookup_put_ne' _ _ _ _ (fun he => hc (he.symm ▸ hb))

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Fast

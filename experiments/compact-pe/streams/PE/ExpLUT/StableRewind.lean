import PE.ExpLUT.StableStream

/-! # The return sweep, tape cleanup, and exact length -/

namespace AdvancedCryptography.ExpLUT.Arch.StableRoute
open Cslib Turing SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.ComponentMachines
open FrameRead (Word Cmd changeTape readNext readEnd clearLast)
open PaddedFlood (idle right left erase overwrite)

variable (p r : Word)

def back (a b c d x : Word) : Config :=
  cfg p r (some .rewind) a b.reverse c.reverse d.reverse x.reverse
    (b.length-1 : ℤ) (b.length-1 : ℤ)

theorem erase_at {i : ℕ} (b : Word) (v : Bool) (eq : b.length = i) :
    changeTape ((v::b).reverse) (i : ℤ) erase.1 = tapeOfList b.reverse := by
  rw [List.reverse_cons,← eq,← show b.reverse.length = b.length from List.length_reverse]
  exact clearLast _ v

theorem rewind (a b c d x : Word) (ha : b.length ≤ a.length) (hc : c.length = b.length)
    (hd : d.length = b.length) (hx : x.length = b.length) :
    step^[b.length] (back p r a b c d x) = back p r a [] [] [] [] := by
  induction b generalizing c d x with
  | nil =>
    simp at hc hd hx
    subst c d x
    rfl
  | cons t b ih =>
    cases c with
    | nil => simp at hc
    | cons u c =>
      cases d with
      | nil => simp at hd
      | cons v d =>
        cases x with
        | nil => simp at hx
        | cons y x =>
          simp only [List.length_cons,Nat.succ.injEq] at ha hc hd hx
          have eq : step (back p r a (t::b) (u::c) (v::d) (y::x)) = back p r a b c d x := by
            simp only [back,List.length_cons,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
            have rd : tapeOfList a (b.length : ℤ) = some a[b.length] :=
              List.getElem?_eq_getElem ha
            exact transition p r (u := left) (v := erase) (w := erase)
              rd rfl rfl rfl rfl rfl rfl (erase_at b t rfl) (erase_at c u hc)
              (erase_at d v hd) (erase_at x y hx) rfl rfl rfl
          rw [List.length_cons,Function.iterate_succ_apply,eq]
          exact ih c d x (by omega) hc hd hx

def result (t : List Target) (s : List Source) : Word := scatter t (gather s)

theorem sweep (t : List Target) (s : List Source) (ht : t.length = s.length) :
    step^[3*t.length+1] (front p r none [] [] [] [] [] t s) =
      back p r (result t s) [] [] [] [] := by
  have f := advance p r t s none [] [] [] [] [] rfl rfl rfl
  simp only [Option.toList_none,List.nil_append] at f
  rw [show 3*t.length+1 = t.length + (t.length+s.length+1) by omega,
    Function.iterate_add_apply,f]
  have ret := rewind p r (result t s) (t.map Prod.snd).reverse (s.map Prod.fst).reverse
    (s.map (fun e => e.2.1)).reverse (s.map (fun e => e.2.2)).reverse
    (by simp [result,length_scatter]) (by simp [ht]) (by simp [ht]) (by simp [ht])
  simpa only [back,result,List.length_reverse,List.length_map,List.reverse_reverse,atEnd,
    length_scatter,ht] using ret

theorem run_exact (t : List Target) (s : List Source) (ht : t.length = s.length) :
    DetRun tm (ofList [p,r,t.map Prod.fst,t.map Prod.snd,s.map Prod.fst,
      s.map (fun e => e.2.1),s.map (fun e => e.2.2)]) (3*t.length+2)
      (ofList [p,r,result t s]) := by
  have ini : wordsCfg [] (some tm.q₀) (ofList [p,r,t.map Prod.fst,t.map Prod.snd,
      s.map Prod.fst,s.map (fun e => e.2.1),s.map (fun e => e.2.2)]) [] =
      front p r none [] [] [] [] [] t s := by
    refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext i <;> fin_cases i <;> rfl
  have fin : cfg p r none (result t s) [] [] [] [] 0 0 =
      wordsCfg [] none (ofList [p,r,result t s]) [] := by
    refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext i <;> fin_cases i <;> rfl
  have e := sweep p r t s ht
  have f : step^[3*t.length+2] (front p r none [] [] [] [] [] t s) =
      cfg p r none (result t s) [] [] [] [] 0 0 := by
    rw [Function.iterate_succ_apply',e]
    exact transition p r (u := right) (v := right) (w := right) (A := none)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  unfold DetRun
  rw [ini,← fin]
  refine ⟨⟨?_,fun i hi h => ?_⟩,f⟩
  · unfold MultiTapeTM.runFrom
    rw [f]
    rfl
  · have fixed (c : Config) (hc : c.Halted) : step c = c := by
      have hs := step_rel c
      change c.state = none at hc
      rwa [MultiTapeNTM.Step,hc] at hs
    unfold MultiTapeTM.runFrom at h
    have he := Function.iterate_fixed (fixed _ h) (3*t.length+1-i)
    change i < 3*t.length+2 at hi
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel (by omega),e] at he
    rw [← he] at h
    cases h

end AdvancedCryptography.ExpLUT.Arch.StableRoute

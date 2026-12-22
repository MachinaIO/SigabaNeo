import ExpLUT.HelperCode

/-! Conditional modulus reads and the carry of the last zero register. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace Helper
open Switch (Tower unroll Gives)

private theorem peek {s : S} {d x y : Nat} (ne : y ≠ d) :
    (s.set d x).regs y = s.regs y := by simp [TState.set,ne]
private theorem nextReg (s : S) (d : Nat) : s.adv.regs d = s.regs d := rfl
private theorem atReg (s : S) (d x : Nat) : (s.set d x).regs d = some x := by simp [TState.set]


def fetch (L ring : Nat) (q : Nat → Nat) (z : Int) :=
  if z < 0 then (List.range L).map (fun i => Access.read (.sp .global) 8 (ring+8*i) (q i)) else []

def Emitted (L d : Nat) (last : Bool) (z : Int) (q : Nat → Nat) (s t : S) :=
  (∀ i < d+50, t.regs i = s.regs i) ∧
  (∀ j < L, t.regs (d+modReg last j) = some (if z < 0 then q j else 0)) ∧
  (L = 7 → last = true → t.regs (d+57) = some 0)

private theorem emit4N {s : S} {e : E} {tail tr cut} {d pc ring : Nat} {q : Nat → Nat} {z : Int} {last : Bool}
    (_code : e.code.drop pc = emit 4 d pc last ++ tail)
    (big : 16 < d) (room : ring + 56 ≤ B) (ptr : s.regs 16 = some ring)
    (sgn : z < 0) (flag : s.regs (d+11) = some (if z < 0 then 1 else 0))
    (cont : ∀ t, Emitted 4 d last z q s t → Cert e cut t tail tr) :
    Cert e cut s (emit 4 d pc last ++ tail) (fetch 4 ring q z ++ tr) := by
  rw [ite_eq_left sgn] at flag
  have ev : fetch 4 ring q z = [.read (.sp .global) 8 (ring+8*0) (q 0),
      .read (.sp .global) 8 (ring+8*1) (q 1),
      .read (.sp .global) 8 (ring+8*2) (q 2),
      .read (.sp .global) 8 (ring+8*3) (q 3)] := by rw [fetch,ite_eq_left sgn]; rfl
  rw [ev]
  change Cert _ _ _ (emit 4 d pc last ++ tail) _
  simp only [emit,conditionalQ,ringReg,ite_true,List.cons_append,List.nil_append]
  unfold B at room
  iterate 3 lowerALU
  apply Cert.skip
  · simp (disch := omega) only [nextReg,peek,atReg]; rfl
  apply Cert.load
  · simp (disch := omega) only [TState.val,nextReg,peek,ptr]
    simp [ofInt]; omega
  apply Cert.skip
  · simp (disch := omega) only [nextReg,peek,atReg]; rfl
  apply Cert.load
  · simp (disch := omega) only [TState.val,nextReg,peek,ptr]
    simp [ofInt]; omega
  iterate 2 lowerALU
  apply Cert.skip
  · simp (disch := omega) only [nextReg,peek,atReg]; rfl
  apply Cert.load
  · simp (disch := omega) only [TState.val,nextReg,peek,ptr]
    simp [ofInt]; omega
  apply Cert.skip
  · simp (disch := omega) only [nextReg,peek,atReg]; rfl
  apply Cert.load
  · simp (disch := omega) only [TState.val,nextReg,peek,ptr]
    simp [ofInt]; omega
  apply cont
  refine ⟨?_,?_,?_⟩
  · intro i hi; simp (disch := omega) only [nextReg,peek]
  · intro j hj
    have js : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases js with rfl|rfl|rfl|rfl
    all_goals simp (disch := omega) only [modReg,nextReg,peek,atReg,ite_eq_left sgn]
  · intro h; contradiction

private theorem emit4P {s : S} {e : E} {tail tr cut} {d pc ring : Nat} {q : Nat → Nat} {z : Int} {last : Bool}
    (code : e.code.drop pc = emit 4 d pc last ++ tail)
    (_big : 16 < d) (_room : ring + 56 ≤ B) (_ptr : s.regs 16 = some ring)
    (sgn : ¬z < 0) (flag : s.regs (d+11) = some (if z < 0 then 1 else 0))
    (cont : ∀ t, Emitted 4 d last z q s t → Cert e cut t tail tr) :
    Cert e cut s (emit 4 d pc last ++ tail) (fetch 4 ring q z ++ tr) := by
  rw [ite_eq_right sgn] at flag
  have ev : fetch 4 ring q z = [] := by rw [fetch,ite_eq_right sgn]
  rw [ev]
  change Cert _ _ _ (emit 4 d pc last ++ tail) _
  simp only [emit,conditionalQ,ringReg,ite_true,List.cons_append,List.nil_append]
  iterate 3 lowerALU
  apply Cert.take
  · simp (disch := omega) only [nextReg,peek,atReg]; rfl
  rw [show e.code.drop (pc+5) = (emit 4 d pc last).drop 5 ++ tail by rw [← List.drop_drop,code]; rfl]
  simp only [emit,conditionalQ,ringReg,ite_true,List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
  apply Cert.take
  · simp (disch := omega) only [nextReg,peek,atReg]; rfl
  rw [show e.code.drop (pc+7) = (emit 4 d pc last).drop 7 ++ tail by rw [← List.drop_drop,code]; rfl]
  simp only [emit,conditionalQ,ringReg,ite_true,List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
  iterate 2 lowerALU
  apply Cert.take
  · simp (disch := omega) only [nextReg,peek,atReg]; rfl
  rw [show e.code.drop (pc+11) = (emit 4 d pc last).drop 11 ++ tail by rw [← List.drop_drop,code]; rfl]
  simp only [emit,conditionalQ,ringReg,ite_true,List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
  apply Cert.take
  · simp (disch := omega) only [nextReg,peek,atReg]; rfl
  rw [show e.code.drop (pc+13) = (emit 4 d pc last).drop 13 ++ tail by rw [← List.drop_drop,code]; rfl]
  simp only [emit,conditionalQ,ringReg,ite_true,List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
  apply cont
  refine ⟨?_,?_,?_⟩
  · intro i hi; simp (disch := omega) only [nextReg,peek]
  · intro j hj
    have js : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases js with rfl|rfl|rfl|rfl
    all_goals simp (disch := omega) only [modReg,nextReg,peek,atReg,ite_eq_right sgn]; rfl
  · intro h; contradiction

private theorem emit7AN {s : S} {e : E} {tail tr cut} {d pc ring : Nat} {q : Nat → Nat} {z : Int}
    (_code : e.code.drop pc = emit 7 d pc false ++ tail)
    (big : 16 < d) (room : ring + 56 ≤ B) (ptr : s.regs 15 = some ring)
    (sgn : z < 0) (flag : s.regs (d+11) = some (if z < 0 then 1 else 0))
    (cont : ∀ t, Emitted 7 d false z q s t → Cert e cut t tail tr) :
    Cert e cut s (emit 7 d pc false ++ tail) (fetch 7 ring q z ++ tr) := by
  rw [ite_eq_left sgn] at flag
  have ev : fetch 7 ring q z = [.read (.sp .global) 8 (ring+8*0) (q 0),
      .read (.sp .global) 8 (ring+8*1) (q 1),
      .read (.sp .global) 8 (ring+8*2) (q 2),
      .read (.sp .global) 8 (ring+8*3) (q 3),
      .read (.sp .global) 8 (ring+8*4) (q 4),
      .read (.sp .global) 8 (ring+8*5) (q 5),
      .read (.sp .global) 8 (ring+8*6) (q 6)] := by rw [fetch,ite_eq_left sgn]; rfl
  rw [ev]
  change Cert _ _ _ (emit 7 d pc false ++ tail) _
  simp only [emit,conditionalQ,ringReg,ite_false,show ¬(7:Nat) = 4 by decide,Bool.false_eq_true,List.cons_append,List.nil_append]
  unfold B at room
  iterate 3 lowerALU
  apply Cert.skip
  · simp (disch := omega) only [nextReg,peek,atReg]; rfl
  apply Cert.load
  · simp (disch := omega) only [TState.val,nextReg,peek,ptr]
    simp [ofInt]; omega
  apply Cert.skip
  · simp (disch := omega) only [nextReg,peek,atReg]; rfl
  apply Cert.load
  · simp (disch := omega) only [TState.val,nextReg,peek,ptr]
    simp [ofInt]; omega
  iterate 2 lowerALU
  apply Cert.skip
  · simp (disch := omega) only [nextReg,peek,atReg]; rfl
  apply Cert.load
  · simp (disch := omega) only [TState.val,nextReg,peek,ptr]
    simp [ofInt]; omega
  apply Cert.skip
  · simp (disch := omega) only [nextReg,peek,atReg]; rfl
  apply Cert.load
  · simp (disch := omega) only [TState.val,nextReg,peek,ptr]
    simp [ofInt]; omega
  iterate 2 lowerALU
  apply Cert.skip
  · simp (disch := omega) only [nextReg,peek,atReg]; rfl
  apply Cert.load
  · simp (disch := omega) only [TState.val,nextReg,peek,ptr]
    simp [ofInt]; omega
  apply Cert.skip
  · simp (disch := omega) only [nextReg,peek,atReg]; rfl
  apply Cert.load
  · simp (disch := omega) only [TState.val,nextReg,peek,ptr]
    simp [ofInt]; omega
  iterate 1 lowerALU
  apply Cert.skip
  · simp (disch := omega) only [nextReg,peek,atReg]; rfl
  apply Cert.load
  · simp (disch := omega) only [TState.val,nextReg,peek,ptr]
    simp [ofInt]; omega
  apply cont
  refine ⟨?_,?_,?_⟩
  · intro i hi; simp (disch := omega) only [nextReg,peek]
  · intro j hj
    have js : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
    rcases js with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp (disch := omega) only [modReg,ite_false,Bool.false_eq_true,nextReg,peek,atReg,ite_eq_left sgn]
  · intro _ h; contradiction

private theorem emit7AP {s : S} {e : E} {tail tr cut} {d pc ring : Nat} {q : Nat → Nat} {z : Int}
    (code : e.code.drop pc = emit 7 d pc false ++ tail)
    (_big : 16 < d) (_room : ring + 56 ≤ B) (_ptr : s.regs 15 = some ring)
    (sgn : ¬z < 0) (flag : s.regs (d+11) = some (if z < 0 then 1 else 0))
    (cont : ∀ t, Emitted 7 d false z q s t → Cert e cut t tail tr) :
    Cert e cut s (emit 7 d pc false ++ tail) (fetch 7 ring q z ++ tr) := by
  rw [ite_eq_right sgn] at flag
  have ev : fetch 7 ring q z = [] := by rw [fetch,ite_eq_right sgn]
  rw [ev]
  change Cert _ _ _ (emit 7 d pc false ++ tail) _
  simp only [emit,conditionalQ,ringReg,ite_false,show ¬(7:Nat) = 4 by decide,Bool.false_eq_true,List.cons_append,List.nil_append]
  iterate 3 lowerALU
  apply Cert.take
  · simp (disch := omega) only [nextReg,peek,atReg]; rfl
  rw [show e.code.drop (pc+5) = (emit 7 d pc false).drop 5 ++ tail by rw [← List.drop_drop,code]; rfl]
  simp only [emit,conditionalQ,ringReg,ite_false,show ¬(7:Nat) = 4 by decide,Bool.false_eq_true,List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
  apply Cert.take
  · simp (disch := omega) only [nextReg,peek,atReg]; rfl
  rw [show e.code.drop (pc+7) = (emit 7 d pc false).drop 7 ++ tail by rw [← List.drop_drop,code]; rfl]
  simp only [emit,conditionalQ,ringReg,ite_false,show ¬(7:Nat) = 4 by decide,Bool.false_eq_true,List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
  iterate 2 lowerALU
  apply Cert.take
  · simp (disch := omega) only [nextReg,peek,atReg]; rfl
  rw [show e.code.drop (pc+11) = (emit 7 d pc false).drop 11 ++ tail by rw [← List.drop_drop,code]; rfl]
  simp only [emit,conditionalQ,ringReg,ite_false,show ¬(7:Nat) = 4 by decide,Bool.false_eq_true,List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
  apply Cert.take
  · simp (disch := omega) only [nextReg,peek,atReg]; rfl
  rw [show e.code.drop (pc+13) = (emit 7 d pc false).drop 13 ++ tail by rw [← List.drop_drop,code]; rfl]
  simp only [emit,conditionalQ,ringReg,ite_false,show ¬(7:Nat) = 4 by decide,Bool.false_eq_true,List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
  iterate 2 lowerALU
  apply Cert.take
  · simp (disch := omega) only [nextReg,peek,atReg]; rfl
  rw [show e.code.drop (pc+17) = (emit 7 d pc false).drop 17 ++ tail by rw [← List.drop_drop,code]; rfl]
  simp only [emit,conditionalQ,ringReg,ite_false,show ¬(7:Nat) = 4 by decide,Bool.false_eq_true,List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
  apply Cert.take
  · simp (disch := omega) only [nextReg,peek,atReg]; rfl
  rw [show e.code.drop (pc+19) = (emit 7 d pc false).drop 19 ++ tail by rw [← List.drop_drop,code]; rfl]
  simp only [emit,conditionalQ,ringReg,ite_false,show ¬(7:Nat) = 4 by decide,Bool.false_eq_true,List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
  iterate 1 lowerALU
  apply Cert.take
  · simp (disch := omega) only [nextReg,peek,atReg]; rfl
  rw [show e.code.drop (pc+22) = (emit 7 d pc false).drop 22 ++ tail by rw [← List.drop_drop,code]; rfl]
  simp only [emit,conditionalQ,ringReg,ite_false,show ¬(7:Nat) = 4 by decide,Bool.false_eq_true,List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
  apply cont
  refine ⟨?_,?_,?_⟩
  · intro i hi; simp (disch := omega) only [nextReg,peek]
  · intro j hj
    have js : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
    rcases js with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp (disch := omega) only [modReg,ite_false,Bool.false_eq_true,nextReg,peek,atReg,ite_eq_right sgn]; rfl
  · intro _ h; contradiction

private theorem emit7ZN {s : S} {e : E} {tail tr cut} {d pc ring : Nat} {q : Nat → Nat} {z : Int}
    (_code : e.code.drop pc = emit 7 d pc true ++ tail)
    (big : 16 < d) (room : ring + 56 ≤ B) (ptr : s.regs 15 = some ring)
    (sgn : z < 0) (flag : s.regs (d+11) = some (if z < 0 then 1 else 0))
    (cont : ∀ t, Emitted 7 d true z q s t → Cert e cut t tail tr) :
    Cert e cut s (emit 7 d pc true ++ tail) (fetch 7 ring q z ++ tr) := by
  rw [ite_eq_left sgn] at flag
  have ev : fetch 7 ring q z = [.read (.sp .global) 8 (ring+8*0) (q 0),
      .read (.sp .global) 8 (ring+8*1) (q 1),
      .read (.sp .global) 8 (ring+8*2) (q 2),
      .read (.sp .global) 8 (ring+8*3) (q 3),
      .read (.sp .global) 8 (ring+8*4) (q 4),
      .read (.sp .global) 8 (ring+8*5) (q 5),
      .read (.sp .global) 8 (ring+8*6) (q 6)] := by rw [fetch,ite_eq_left sgn]; rfl
  rw [ev]
  change Cert _ _ _ (emit 7 d pc true ++ tail) _
  simp only [emit,conditionalQ,ringReg,ite_true,ite_false,show ¬(7:Nat) = 4 by decide,List.cons_append,List.nil_append]
  unfold B at room
  iterate 3 lowerALU
  apply Cert.skip
  · simp (disch := omega) only [nextReg,peek,atReg]; rfl
  apply Cert.load
  · simp (disch := omega) only [TState.val,nextReg,peek,ptr]
    simp [ofInt]; omega
  apply Cert.skip
  · simp (disch := omega) only [nextReg,peek,atReg]; rfl
  apply Cert.load
  · simp (disch := omega) only [TState.val,nextReg,peek,ptr]
    simp [ofInt]; omega
  iterate 2 lowerALU
  apply Cert.skip
  · simp (disch := omega) only [nextReg,peek,atReg]; rfl
  apply Cert.load
  · simp (disch := omega) only [TState.val,nextReg,peek,ptr]
    simp [ofInt]; omega
  apply Cert.skip
  · simp (disch := omega) only [nextReg,peek,atReg]; rfl
  apply Cert.load
  · simp (disch := omega) only [TState.val,nextReg,peek,ptr]
    simp [ofInt]; omega
  iterate 2 lowerALU
  apply Cert.skip
  · simp (disch := omega) only [nextReg,peek,atReg]; rfl
  apply Cert.load
  · simp (disch := omega) only [TState.val,nextReg,peek,ptr]
    simp [ofInt]; omega
  apply Cert.skip
  · simp (disch := omega) only [nextReg,peek,atReg]; rfl
  apply Cert.load
  · simp (disch := omega) only [TState.val,nextReg,peek,ptr]
    simp [ofInt]; omega
  iterate 2 lowerALU
  apply Cert.skip
  · simp (disch := omega) only [nextReg,peek,atReg]; rfl
  apply Cert.load
  · simp (disch := omega) only [TState.val,nextReg,peek,ptr]
    simp [ofInt]; omega
  apply cont
  refine ⟨?_,?_,?_⟩
  · intro i hi; simp (disch := omega) only [nextReg,peek]
  · intro j hj
    have js : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
    rcases js with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp (disch := omega) only [modReg,ite_true,nextReg,peek,atReg,ite_eq_left sgn]
  · intro _ _; simp (disch := omega) only [nextReg,peek,atReg]; rfl

private theorem emit7ZP {s : S} {e : E} {tail tr cut} {d pc ring : Nat} {q : Nat → Nat} {z : Int}
    (code : e.code.drop pc = emit 7 d pc true ++ tail)
    (_big : 16 < d) (_room : ring + 56 ≤ B) (_ptr : s.regs 15 = some ring)
    (sgn : ¬z < 0) (flag : s.regs (d+11) = some (if z < 0 then 1 else 0))
    (cont : ∀ t, Emitted 7 d true z q s t → Cert e cut t tail tr) :
    Cert e cut s (emit 7 d pc true ++ tail) (fetch 7 ring q z ++ tr) := by
  rw [ite_eq_right sgn] at flag
  have ev : fetch 7 ring q z = [] := by rw [fetch,ite_eq_right sgn]
  rw [ev]
  change Cert _ _ _ (emit 7 d pc true ++ tail) _
  simp only [emit,conditionalQ,ringReg,ite_true,ite_false,show ¬(7:Nat) = 4 by decide,List.cons_append,List.nil_append]
  iterate 3 lowerALU
  apply Cert.take
  · simp (disch := omega) only [nextReg,peek,atReg]; rfl
  rw [show e.code.drop (pc+5) = (emit 7 d pc true).drop 5 ++ tail by rw [← List.drop_drop,code]; rfl]
  simp only [emit,conditionalQ,ringReg,ite_true,ite_false,show ¬(7:Nat) = 4 by decide,List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
  apply Cert.take
  · simp (disch := omega) only [nextReg,peek,atReg]; rfl
  rw [show e.code.drop (pc+7) = (emit 7 d pc true).drop 7 ++ tail by rw [← List.drop_drop,code]; rfl]
  simp only [emit,conditionalQ,ringReg,ite_true,ite_false,show ¬(7:Nat) = 4 by decide,List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
  iterate 2 lowerALU
  apply Cert.take
  · simp (disch := omega) only [nextReg,peek,atReg]; rfl
  rw [show e.code.drop (pc+11) = (emit 7 d pc true).drop 11 ++ tail by rw [← List.drop_drop,code]; rfl]
  simp only [emit,conditionalQ,ringReg,ite_true,ite_false,show ¬(7:Nat) = 4 by decide,List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
  apply Cert.take
  · simp (disch := omega) only [nextReg,peek,atReg]; rfl
  rw [show e.code.drop (pc+13) = (emit 7 d pc true).drop 13 ++ tail by rw [← List.drop_drop,code]; rfl]
  simp only [emit,conditionalQ,ringReg,ite_true,ite_false,show ¬(7:Nat) = 4 by decide,List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
  iterate 2 lowerALU
  apply Cert.take
  · simp (disch := omega) only [nextReg,peek,atReg]; rfl
  rw [show e.code.drop (pc+17) = (emit 7 d pc true).drop 17 ++ tail by rw [← List.drop_drop,code]; rfl]
  simp only [emit,conditionalQ,ringReg,ite_true,ite_false,show ¬(7:Nat) = 4 by decide,List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
  apply Cert.take
  · simp (disch := omega) only [nextReg,peek,atReg]; rfl
  rw [show e.code.drop (pc+19) = (emit 7 d pc true).drop 19 ++ tail by rw [← List.drop_drop,code]; rfl]
  simp only [emit,conditionalQ,ringReg,ite_true,ite_false,show ¬(7:Nat) = 4 by decide,List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
  iterate 2 lowerALU
  apply Cert.take
  · simp (disch := omega) only [nextReg,peek,atReg]; rfl
  rw [show e.code.drop (pc+23) = (emit 7 d pc true).drop 23 ++ tail by rw [← List.drop_drop,code]; rfl]
  simp only [emit,conditionalQ,ringReg,ite_true,ite_false,show ¬(7:Nat) = 4 by decide,List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
  apply cont
  refine ⟨?_,?_,?_⟩
  · intro i hi; simp (disch := omega) only [nextReg,peek]
  · intro j hj
    have js : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
    rcases js with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp (disch := omega) only [modReg,ite_true,nextReg,peek,atReg,ite_eq_right sgn]; rfl
  · intro _ _; simp (disch := omega) only [nextReg,peek,atReg]; rfl

end Helper
open Helper

theorem helper_emit {s : S} {e : E} {tail tr cut} {L d pc ring : Nat} {q : Nat → Nat} {z : Int} {last : Bool}
    (shape : L = 4 ∨ L = 7) (code : e.code.drop pc = Helper.emit L d pc last ++ tail)
    (big : 16 < d) (room : ring + 56 ≤ B) (ptr : s.regs (ringReg L) = some ring)
    (flag : s.regs (d+11) = some (if z < 0 then 1 else 0))
    (cont : ∀ t, Emitted L d last z q s t → Cert e cut t tail tr) :
    Cert e cut s (Helper.emit L d pc last ++ tail) (Helper.fetch L ring q z ++ tr) := by
  rcases shape with rfl|rfl
  · by_cases sg : z < 0
    · exact emit4N code big room ptr sg flag cont
    · exact emit4P code big room ptr sg flag cont
  cases last <;> by_cases sg : z < 0
  · exact emit7AN code big room ptr sg flag cont
  · exact emit7AP code big room ptr sg flag cont
  · exact emit7ZN code big room ptr sg flag cont
  · exact emit7ZP code big room ptr sg flag cont

#print axioms helper_emit
end ExpLUT

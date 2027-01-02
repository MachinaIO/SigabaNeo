import SigabaNeoStd.Circuit.Ops.Field.Body
import SigabaNeoStd.Machines.ComponentMachine.Words.Counters

/-!
# The rounds of the `Field` machine against the streaming decoder

After `i` rounds on the bits `w₀`, the state `MS` holds (`Inv`): the bits not yet read, the cut
countdown, the flag `l < i`, and the decoder state `pAt i` on the first `min i l` bits (its flags,
the counts of closed words against `j` and `n` as countdowns with passed flags, the length of the
field, the too-long flag, the field right-aligned in `Y` and the thermometer `Q`). `inv_step`:
one round keeps it.
-/

namespace SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.Words FieldSpec

namespace FieldTM

/-- The fixed words of the counters. -/
structure CsOk (c : Cs) (Wl wj wn : ℕ) : Prop where
  zw : c.zw = List.replicate Wl false
  ow : c.ow = (List.replicate Wl false ++ [true]).tail
  zj : c.zj = List.replicate wj false
  oj : c.oj = (List.replicate wj false ++ [true]).tail
  zn : c.zn = List.replicate wn false
  on : c.on = (List.replicate wn false ++ [true]).tail

/-- The decoder state after `i` rounds: the first `min i l` bits. -/
def pAt (j l : ℕ) (w0 : List Bool) (i : ℕ) : Ps :=
  (w0.take (min i l)).foldl (pstep j) ⟨false, false, 0, []⟩

/-- The state after `i` rounds. -/
structure Inv (Wl wj wn M l j n : ℕ) (w0 : List Bool) (i : ℕ) (m : MS) : Prop where
  w : m.w = w0.drop i
  lcl : m.lc.length = Wl
  lcv : (bitsVal m.lc + i) % 2 ^ Wl = l
  e : m.e = decide (l < i)
  d : m.d = (pAt j l w0 i).d
  o : m.o = (pAt j l w0 i).o
  jl : m.j.length = wj
  jv : (bitsVal m.j + (pAt j l w0 i).t) % 2 ^ wj = j
  uj : m.uj = decide (j < (pAt j l w0 i).t)
  nl : m.n.length = wn
  nv : (bitsVal m.n + (pAt j l w0 i).t) % 2 ^ wn = n
  un : m.un = decide (n < (pAt j l w0 i).t)
  kc : m.kc = Component.bitsBE Wl (pAt j l w0 i).f.length
  tl : m.tl = decide (M < (pAt j l w0 i).f.length)
  y : m.y = (List.replicate M false ++ (pAt j l w0 i).f).drop (pAt j l w0 i).f.length
  q : m.q = List.replicate (M - (pAt j l w0 i).f.length) true ++
    List.replicate (min (pAt j l w0 i).f.length M) false

theorem pAt_succ (j l : ℕ) (w0 : List Bool) {i : ℕ} (hi : i < w0.length) :
    pAt j l w0 (i + 1) = if i < l then pstep j (pAt j l w0 i) w0[i] else pAt j l w0 i := by
  unfold pAt
  split_ifs with h
  · rw [show min (i + 1) l = i + 1 by omega, show min i l = i by omega, List.take_add_one,
      List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append]
    rfl
  · rw [show min (i + 1) l = l by omega, show min i l = l by omega]

theorem y_shift (M : ℕ) (f : List Bool) (b : Bool) :
    ((List.replicate M false ++ f).drop f.length ++ [b]).tail =
      (List.replicate M false ++ (f ++ [b])).drop (f ++ [b]).length := by
  have hk : f.length ≤ (List.replicate M false ++ f).length := by simp
  rw [← List.drop_append_of_le_length hk, List.tail_drop, List.append_assoc, List.length_append,
    List.length_singleton]

theorem q_shift (M a : ℕ) :
    ((List.replicate (M - a) true ++ List.replicate (min a M) false) ++ [false]).tail =
      List.replicate (M - (a + 1)) true ++ List.replicate (min (a + 1) M) false := by
  by_cases h : a < M
  · obtain ⟨r, hr⟩ : ∃ r, M - a = r + 1 := ⟨M - a - 1, by omega⟩
    rw [hr, show M - (a + 1) = r by omega, show min (a + 1) M = min a M + 1 by omega,
      List.replicate_succ]
    simp [List.replicate_succ']
  · rw [show M - a = 0 by omega, show M - (a + 1) = 0 by omega, show min a M = M by omega,
      show min (a + 1) M = M by omega]
    cases M with
    | zero => rfl
    | succ M =>
      simp only [List.replicate_succ, List.replicate_zero, List.nil_append, List.cons_append,
        List.tail_cons]
      rw [← List.replicate_succ', List.replicate_succ]

theorem headD_q (M a : ℕ) :
    (List.replicate (M - a) true ++ List.replicate (min a M) false).headD false = decide (a < M) := by
  by_cases h : a < M
  · obtain ⟨r, hr⟩ : ∃ r, M - a = r + 1 := ⟨M - a - 1, by omega⟩
    rw [hr]; simp [List.replicate_succ, h]
  · rw [show M - a = 0 by omega, show min a M = M by omega]
    cases M <;> simp [List.replicate_succ, h]

theorem head_q (M a : ℕ) :
    (List.replicate (M - a) true ++ List.replicate (min a M) false).head?.getD false =
      decide (a < M) := by
  rw [← headD_q M a]; cases (List.replicate (M - a) true ++ List.replicate (min a M) false) <;> rfl

theorem tl_or (M a : ℕ) : (decide (M < a) || !decide (a < M)) = decide (M < a + 1) := by
  by_cases h : M < a
  · simp [h, show M < a + 1 by omega]
  · by_cases h' : a < M
    · simp [h, h', show ¬ M < a + 1 by omega]
    · simp [h, h', show M < a + 1 by omega]

set_option maxHeartbeats 1000000 in
/-- **One round keeps the invariant.** -/
theorem inv_step {Wl wj wn M l j n : ℕ} {w0 : List Bool} {i : ℕ} {c : Cs} {m : MS}
    (hc : CsOk c Wl wj wn) (hl : l < 2 ^ Wl) (hj : j < 2 ^ wj) (hn : n < 2 ^ wn)
    (h : Inv Wl wj wn M l j n w0 i m) (hi : i < w0.length) :
    Inv Wl wj wn M l j n w0 (i + 1) (mstep c m) := by
  have hb : hd m.w = w0[i] := by rw [h.w, List.drop_eq_getElem_cons hi]; rfl
  have hwt : m.w.tail = w0.drop (i + 1) := by rw [h.w, ← List.tail_drop]
  have hE := (countdown_zero h.lcl hl h.lcv).1
  have hJ := countdown_zero h.jl hj h.jv
  have hN := countdown_zero h.nl hn h.nv
  have hdec := countdown_dec h.lcl h.lcv
  rw [← h.e, ← hc.zw] at hE
  rw [← h.uj, ← hc.zj] at hJ
  rw [← h.un, ← hc.zn] at hN
  rw [← hc.ow] at hdec
  have hps := pAt_succ j l w0 hi
  generalize hbi : w0[i] = b at hb hps
  obtain ⟨hw, hlcl, hlcv, he, hd, ho, hjl, hjv, huj, hnl, hnv, hun, hkc, htl, hy, hq⟩ := h
  generalize pAt j l w0 i = p at *
  obtain ⟨d0, o0, t0, f0⟩ := p
  dsimp only at hd ho hjv huj hnv hun hkc htl hy hq hJ hN
  have hcj := countdown_dec hjl hjv
  have hcn := countdown_dec hnl hnv
  rw [← hc.oj] at hcj
  rw [← hc.on] at hcn
  rw [huj] at hJ
  rw [hun] at hN
  have htgt : (m.j = c.zj ∧ t0 ≤ j) ↔ t0 = j := by
    have := Bool.eq_iff_iff.mp hJ.2; simpa using this
  have hJ1 : (decide (j < t0) || decide (m.j = c.zj)) = decide (j ≤ t0) := by
    rw [hJ.1]; simp
  have hN1 : (decide (n < t0) || decide (m.n = c.zn)) = decide (n ≤ t0) := by
    rw [hN.1]; simp
  have hadd : ∀ x, (carryOp addBit (Component.bitsBE Wl x) c.ow).2 = Component.bitsBE Wl (x + 1) := by
    intro x; rw [hc.ow]; exact carryOp_add_succ x
  have hqh : m.q.headD false = decide (f0.length < M) := by rw [hq]; exact headD_q M _
  have hqh' : m.q.head?.getD false = decide (f0.length < M) := by
    rw [← hqh]; cases m.q <;> rfl
  by_cases hil : i < l
  · have he' : (m.e || decide (m.lc = c.zw)) = false := by rw [hE]; simp; omega
    simp only [hil, ↓reduceIte] at hps
    cases d0 <;> cases b <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [hps, mstep, pstep, hb, hwt, he', hdec, hlcl, hd, ho, hjl, hnl, hil,
      hjv, hnv, hcj, hcn, huj, hun, hkc, htl, hy, htgt, hJ1, hN1, hadd, y_shift]
    all_goals first
      | exact hq
      | (split_ifs <;> simp only [hq, head_q, tl_or, List.length_append, List.length_singleton] <;>
          simp; done)
      | (split_ifs
         · rw [hq, q_shift]; simp
         · exact hq)
      | (split_ifs <;> simp; done)
  · have he' : (m.e || decide (m.lc = c.zw)) = true := by rw [hE]; simp; omega
    simp only [hil, ↓reduceIte] at hps
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [hps, mstep, hb, hwt, he', hdec, hlcl, hd, ho, hjl, hnl, hjv, hnv, huj, hun, hkc, htl, hy,
      hq]
    omega

end FieldTM

end SigabaNeo.Circuit.Ops

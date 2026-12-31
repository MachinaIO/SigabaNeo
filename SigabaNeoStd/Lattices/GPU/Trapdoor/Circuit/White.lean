import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Reserve

/-!
# The white warp on a finite reserve

The number of remaining outputs controls compaction. A zero count
stops at a ballot boundary only. Every later lane in the last ballot
still tests for a suffix read.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open SigabaNeo.Fixed.Unsigned (Context Word U64 Flag)
open SigabaNeo.Lattices.Trapdoor.MP12 Stream Geometric

variable {C : Context} {r : C.Input} {m n k t b p q h : ℕ} {α : Type}

variable (hb : 2 ≤ b)
noncomputable def whiteScript (k : ℕ) (f : ZV k → α) :=
  batchScript (Source.white b) (white_scale hb) (Double.PTX.white_supported hb)
    le_rfl k (fun y ↦ Plan.done (f y)) (fun y ↦ Script.done (f y))

noncomputable def whiteRun (n k : ℕ) (f : ZV k → α) (t : ℕ) :=
  Warp.read (whiteSlot hb) n (whiteScript hb k f) t

noncomputable def afterWhite (n : ℕ) :
    (k : ℕ) → (ZV k → α) → ∀ t, Option ℤ → Warp.Tape (stepWords (whiteHalf b)) n t → Option α
  | 0, f, t, _ => whiteRun hb n 0 f t
  | k+1, f, t, none => whiteRun hb n (k+1) f t
  | k+1, f, t, some z => whiteRun hb n k (fun y ↦ f (Fin.cons z y)) t

theorem whiteRun_zero (f : ZV k → α) (v : Warp.Tape (stepWords (whiteHalf b)) 0 t) :
    whiteRun hb 0 k f t v = if k = 0 then some (f 0) else none := by
  cases k <;> rfl

theorem whiteRun_succ (f : ZV k → α)
    (v : Fin (n+1) → Words64 (stepWords (whiteHalf b))) (u : Fin t → Words64 3) :
    whiteRun hb (n+1) k f t (v,u) =
      if k = 0 ∧ (n+1)%32 = 0 then some (f 0)
      else Warp.issue ((whiteSlot hb).read (v 0)) (afterWhite hb n k f) t (Fin.tail v,u) := by
  cases k with
  | zero =>
    change Warp.read _ (n+1) (.done (f 0)) t (v,u) = _
    rw [Warp.read]
    split
    · next h => rw [ite_eq_left ⟨rfl,h⟩]
    · next h => rw [ite_eq_right (by simp [h])]; rfl
  | succ k =>
    have he : afterWhite hb n (k+1) f = fun t z ↦ match z with
      | none => whiteRun hb n (k+1) f t
      | some z => whiteRun hb n k (fun y ↦ f (Fin.cons z y)) t := by
      funext t z
      cases z <;> rfl
    rw [ite_eq_right (by simp), he]
    rfl

def endBallot (k : Word C 8) (n : ℕ) : Flag C :=
  (k.eq (.constant 8 0)).and (.lit (decide (n%32 = 0)))

theorem endBallot_eq {v : Word C 8} (hv : (v.bits r).toNat = k) (n : ℕ) :
    (endBallot v n).test r = true ↔ k = 0 ∧ n%32 = 0 := by
  rw [endBallot, Flag.test_and, Word.test_eq, Flag.test_lit, Bool.and_eq_true,
    decide_eq_true_eq, decide_eq_true_eq, ← BitVec.toNat_inj, hv, Word.bits_constant]
  rfl

def whiteLoop (b m : ℕ) : (n : ℕ) → {C : Context} →
    Word C 8 → Word C p → Word C q → Result C m
  | 0, _, k, _, _ => Word.choose (endBallot k 0) (halt m true) (halt m false)
  | n+1, _, k, a, u =>
    Word.choose (endBallot k (n+1)) (halt m true)
      (bind4 k (advance a 128 1) u (offer b (atBlock a 128 0) (atBlock u 193 0))
        fun j p w z ↦ serve z w fun w' ↦
          attach j z (whiteLoop b m n (tick j z) p w'))


abbrev HeadersAt (r : C.Input) (a : Word C p) (v : Fin n → Words64 (stepWords h)) :=
  Queue r a (fun i ↦ headBits (v i))

theorem whiteLoop_eq (n : ℕ)
    {v : Fin n → Words64 (stepWords (whiteHalf b))} {u : Fin t → Words64 3}
    {j : Word C 8} {a : Word C p} {w : Word C q} (f : ZV k → α)
    (hj : (j.bits r).toNat = k) (hk : k ≤ m)
    (ha : HeadersAt r a v) (hw : ReserveAt r w u) :
    Stores r (whiteLoop b m n j a w) f (whiteRun hb n k f t (v,u)) := by
  induction n generalizing C k t with
  | zero =>
    rw [whiteLoop, whiteRun_zero]
    cases k with
    | zero =>
      rw [ite_eq_left rfl]
      apply (complete_empty m r f).transport
      rw [Word.bits_choose, ite_eq_left ((endBallot_eq hj 0).mpr ⟨rfl,rfl⟩)]
    | succ k =>
      rw [ite_eq_right (by omega)]
      apply (failed m r f).transport
      rw [Word.bits_choose, ite_eq_right (mt (endBallot_eq hj 0).mp (by simp))]
  | succ n ih =>
    rw [whiteLoop, whiteRun_succ]
    split
    · next h =>
      obtain ⟨rfl,hn⟩ := h
      apply (complete_empty m r f).transport
      rw [Word.bits_choose, ite_eq_left ((endBallot_eq hj _).mpr ⟨rfl,hn⟩)]
    next h =>
      let body := fun {D : Context} (j : Word D 8) (p : Word D p) (w : Word D q)
        (z : Word D 130) ↦ serve z w fun w' ↦ attach j z (whiteLoop b m n (tick j z) p w')
      obtain ⟨D,s,l,p',w',z,hl,hp,hw',hz,he⟩ :=
        bind4_view j (advance a 128 1) w (offer b (atBlock a 128 0) (atBlock w 193 0))
          (@body) r
      have hr : (l.bits s).toNat = k := (congrArg BitVec.toNat hl).trans hj
      have hp' : HeadersAt s p' (Fin.tail v) := ha.tail.transport hp
      have hz' := hz.trans (offer_eq hb (ha.get ⟨0,by omega⟩) (peek_eq hw))
      refine Stores.transport (v := body l p' w' z) (r := s) ?_ ?_
      · apply serve_eq (hw.transport hw') hz' (Fin.tail v)
        intro i y x tie u' hy hx
        have e := attach_eq hr hx (whiteLoop b m n (tick l z) p' y)
        have hl' := tick_eq hr hx
        cases k with
        | zero =>
          rw [ite_eq_left (.inl rfl)] at e
          have hn : ((tick l z).bits s).toNat = 0 := by rw [hl']; split <;> rfl
          exact (ih f hn hk hp' hy).transport e
        | succ k =>
          cases x with
          | none =>
            rw [ite_eq_left (.inr rfl)] at e
            exact (ih f hl' hk hp' hy).transport e
          | some x =>
            rw [ite_eq_right (by simp)] at e
            have ht : ((tick l z).bits s).toNat = k := hl'
            have hpayload : ((payload z).slice 0 64).bits s = BitVec.ofInt 64 x := by
              rw [Word.bits_slice, payload_eq hx, low_signed _ (by decide)]
              rfl
            exact ((ih (fun y ↦ f (Fin.cons x y)) ht (by omega) hp' hy).push hk hpayload).transport e
      · rw [Word.bits_choose, ite_eq_right (mt (endBallot_eq hj _).mp h)]
        exact he

end SigabaNeo.Lattices.GPU.Trapdoor.Gates

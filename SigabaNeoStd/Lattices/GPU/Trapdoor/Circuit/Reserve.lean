import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Offer

/-!
# Serving the shared reserve of a white warp

The next triple is shifted out precisely on a tie. A tie on an
empty queue fails even if the candidate would have been rejected.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open SigabaNeo.Fixed.Unsigned (Context Word U64 Flag)
open SigabaNeo.Fixed.Unsigned (blockAt)
open SigabaNeo.Lattices.Trapdoor.MP12 Stream Geometric

variable {C : Context} {r : C.Input} {m n k t b d p q : ℕ} {α : Type}

def peek (v : Fin t → Words64 3) : Words64 3 :=
  if h : 0 < t then v ⟨0,h⟩ else 0

abbrev ReserveAt (r : C.Input) (a : Word C q) (v : Fin t → Words64 3) :=
  Queue r a (fun i ↦ moreBits (v i))

theorem peek_eq {a : Word C q} {v : Fin t → Words64 3} (h : ReserveAt r a v) :
    ∀ i, ((more (atBlock a 193 0) i).bits r).toNat = (peek v i).val := by
  cases t with
  | zero => exact more_empty (h.empty 0)
  | succ t => exact more_eq (h.get 0)

def serve (a : Word C 130) (w : Word C q) (f : Word C q → Result C m) : Result C m :=
  let tie := isSet a 129
  let valid := isSet (atBlock w 193 0) 192
  Word.choose (tie.and valid.inv) (halt m false) (f (Word.choose tie (advance w 193 1) w))

theorem serve_eq {a : Word C 130} {w : Word C q} {v : Fin t → Words64 3}
    (hw : ReserveAt r w v) {o : Request} (ha : a.bits r = answer (o.result (peek v)))
    (u : Fin n → Words64 d) (next : ∀ i, Option ℤ → Warp.Tape d n i → Option α)
    (f : ZV k → α) (g : Word C q → Result C m)
    (hg : ∀ {j : ℕ} {y : Word C q} {z : Option ℤ} {tie : Bool} {p : Fin j → Words64 3},
      ReserveAt r y p → a.bits r = answer (z,tie) → Stores r (g y) f (next j z (u,p))) :
    Stores r (serve a w g) f (Warp.issue o next t (u,v)) := by
  have he := tie_eq ha
  unfold serve
  cases o with
  | now z =>
    have eq : Warp.issue (.now z) next t (u,v) = next t z (u,v) := by cases t <;> rfl
    rw [eq]
    have ht : (isSet a 129).test r = false := he
    have hs : (Word.choose (isSet a 129) (advance w 193 1) w).bits r = w.bits r := by
      rw [Word.bits_choose, ht, ite_eq_right (by decide)]
    apply (hg (hw.transport hs) (z := z) (tie := false) ha).transport
    rw [Word.bits_choose, Flag.test_and, ht, Bool.false_and, ite_eq_right (by decide)]
  | tie l =>
    have ht : (isSet a 129).test r = true := he
    cases t with
    | zero =>
      change Stores r _ f none
      apply (failed m r f).transport
      rw [Word.bits_choose, Flag.test_and, ht, Flag.test_inv, isSet_eq, hw.empty 0]
      rfl
    | succ t =>
      have hp : (isSet (atBlock w 193 0) 192).test r = true := by
        rw [isSet_eq, hw.get ⟨0,by omega⟩, moreBits, BitVec.testBit_toNat, BitVec.getLsbD_append,
          ite_eq_right (by decide : ¬192 < 64*3)]
        rfl
      have hs : (Word.choose (isSet a 129) (advance w 193 1) w).bits r =
          (advance w 193 1).bits r := by rw [Word.bits_choose, ht, ite_eq_left rfl]
      change Stores r _ f (next t (l (v 0)) (u, Fin.tail v))
      apply (hg (p := Fin.tail v) (hw.tail.transport hs) (z := l (v 0)) (tie := true) ha).transport
      rw [Word.bits_choose, Flag.test_and, ht, Flag.test_inv, hp, ite_eq_right (by decide)]

def tick (k : Word C 8) (a : Word C 130) : Word C 8 :=
  Word.choose ((k.eq (.constant 8 0)).inv.and (isSet a 128)) (k.sub (.constant 8 1)) k

theorem tick_eq {v : Word C 8} {a : Word C 130} {z : Option ℤ} {tie : Bool}
    (hv : (v.bits r).toNat = k) (ha : a.bits r = answer (z,tie)) :
    ((tick v a).bits r).toNat = if z.isSome then k-1 else k := by
  have := (v.bits r).isLt
  simp only [tick, Word.bits_choose, Flag.test_and, Flag.test_inv, Word.test_eq,
    ← BitVec.toNat_inj, hv, yes_eq ha, Word.bits_constant, BitVec.toNat_ofNat]
  cases z <;> simp only [Option.isSome_none, Option.isSome_some, Bool.and_false,
    Bool.and_true, Bool.not_eq_true', decide_eq_false_iff_not, Bool.false_eq_true, ↓reduceIte]
  · exact hv
  split
  · rw [Word.bits_sub, BitVec.toNat_sub, hv, Word.bits_constant, BitVec.toNat_ofNat]
    omega
  · rw [hv]
    omega

def attach (k : Word C 8) (a : Word C 130) (v : Result C m) : Result C m :=
  v.share (k.cat a) fun y w ↦
    let t := w.slice 130 8
    let x := w.slice 0 130
    let keep := (t.eq (.constant 8 0)).inv.and (isSet x 128)
    Word.choose keep (prepend ((payload x).slice 0 64) y) y

theorem attach_eq {v : Word C 8} {a : Word C 130} {z : Option ℤ} {tie : Bool}
    (hv : (v.bits r).toNat = k) (ha : a.bits r = answer (z,tie))
    (y : Result C m) :
    (attach v a y).bits r = if k = 0 ∨ z = none then y.bits r
      else (prepend ((payload a).slice 0 64) y).bits r := by
  unfold attach
  apply Word.share_eq
  intro D s t w ht hw
  have he : (w.slice 0 130).bits s = a.bits r := by
    rw [Word.bits_slice, hw, Word.bits_cat, BitVec.extractLsb'_append_eq_right]
  have hd : ((w.slice 130 8).bits s).toNat = k := by
    rw [Word.bits_slice, hw, Word.bits_cat, BitVec.extractLsb'_append_eq_left, hv]
  simp only [Word.bits_choose, Flag.test_and, Flag.test_inv, Word.test_eq,
    ← BitVec.toNat_inj, hd, yes_eq (he.trans ha), Word.bits_constant, BitVec.toNat_ofNat]
  have hp : (prepend ((payload (w.slice 0 130)).slice 0 64) t).bits s =
      (prepend ((payload a).slice 0 64) y).bits r := by
    unfold prepend values payload ok
    simp only [Word.bits_cat, flagWord_eq, isSet_eq, ht, Word.bits_slice, hw,
      BitVec.extractLsb'_append_eq_right]
  rw [hp, ht]
  cases z <;> by_cases hk : k = 0 <;> simp [hk]

end SigabaNeo.Lattices.GPU.Trapdoor.Gates

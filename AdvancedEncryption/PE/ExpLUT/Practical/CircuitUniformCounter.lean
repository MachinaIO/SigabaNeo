import PE.ExpLUT.Practical.CircuitUniformAssembler

/-! Timing and semantics of unary allocation, tags and source fields. -/
namespace ExpLUTSaved.Uniform.Assembler
open Cslib Turing Turing.MultiTapeTM SigabaNeo
set_option maxHeartbeats 600000
set_option maxRecDepth 5000

variable {q r : Q} {s : Option Q} {z w t u : ℕ} {p l : ℤ} {a b c d : List Bool}

theorem Run.cast (h : Run q z p a s w l b t) (e : a = c) (f : b = d) (g : t = u) :
    Run q z p c s w l d u := e ▸ f ▸ g ▸ h

theorem scanLeft (k : Op) (j : ℕ) (h : j ≤ z) :
    Run (.left k) z (j-1 : ℤ) [] (some (.right k)) z 0 (unary j) (j+1) := by
  induction j with
  | zero =>
    have u := Run.stay (q := .left k) (s := some (.right k)) (p := -1) (z := z) (some false) 1
      (fun _ => by simp [tr,marks])
    simpa [unary] using u
  | succ j ih =>
    have u := Run.stay (q := .left k) (s := some (.left k)) (p := j) (z := z) (some true) (-1)
      (fun _ => by simp [tr,marks,show j < z by omega])
    have e : (j : ℤ) + ((-1 : SignType).cast : ℤ) = j-1 := by simp; omega
    rw [e] at u
    simpa [unary,List.replicate_succ,Nat.add_comm] using u.seq (ih (by omega))

theorem scanRight (k : Op) (i j : ℕ) (h : i+j = z) :
    Run (.right k) z i [] (some (next k)) (z+1) (z+1) [] (j+1) := by
  induction j generalizing i with
  | zero =>
    simp only [Nat.add_zero] at h
    subst i
    simpa [Block] using Run.grow (q := .right k) (s := some (next k)) (z := z)
      (fun _ => by simp [tr,marks])
  | succ j ih =>
    have u := Run.stay (q := .right k) (s := some (.right k)) (p := i) (z := z) none 1
      (fun _ => by simp [tr,marks,show i < z by omega])
    have e : (i : ℤ) + ((1 : SignType).cast : ℤ) = ((i+1 : ℕ) : ℤ) := by simp
    rw [e] at u
    simpa [Nat.add_comm] using u.seq (ih (i+1) (by omega))

theorem tags (k : Op) (z : ℕ) (i : Fin 8) :
    Block (.tag k i) z [] (some (.tag k 0)) z (List.replicate i.val true) i.val := by
  obtain ⟨i,hi⟩ := i
  induction i with
  | zero => exact Run.skip _ _ _
  | succ i ih =>
    have u := Run.stay (q := .tag k ⟨i+1,hi⟩) (s := some (.tag k ⟨i,by omega⟩))
      (z := z) (p := z) (some true) 0 (fun _ => rfl)
    simp only [SignType.coe_zero,add_zero] at u
    simpa [List.replicate_succ,Nat.add_comm] using u.seq (ih (by omega))

theorem enter (k : Op) (z : ℕ) (e : afterTag k = tick s (some false)) :
    Block (beginOp k) z [] s z k.tag (k.code.val+1) := by
  have u := Run.stay (q := .tag k 0) (s := s) (z := z) (p := z)
    (some false) 0 (fun _ => e)
  simp only [SignType.coe_zero,add_zero] at u
  exact (tags k z k.code).seq u

theorem allocate (k : Op) (z : ℕ)
    (e : afterTag k = tick (some (.left k)) (some false) 0 (-1)) :
    Block (beginOp k) z [] (some (next k)) (z+1) (k.tag++unary z) (k.code.val+2*z+3) := by
  have u := Run.stay (q := .tag k 0) (s := some (.left k)) (z := z) (p := z)
    (some false) (-1) (fun _ => e)
  have e' : (z : ℤ) + ((-1 : SignType).cast : ℤ) = z-1 := by simp; omega
  rw [e'] at u
  have r := scanRight (z := z) k 0 z (by omega)
  simp only [Nat.cast_zero] at r
  exact ((((tags k z k.code).seq u).seq (scanLeft k z le_rfl)).seq r).cast rfl
    (by rw [List.append_nil]; rfl) (by omega)

theorem fields (k : Op) (z : ℕ) (a : List Bool) (h : a.length < 7) :
    Block (.fields k ⟨a.length,h⟩) z a (some (.address k)) z a (a.length+1) := by
  induction a with
  | nil =>
    have u := Run.stay (q := .fields k 0) (s := some (.address k)) (z := z) (p := z)
      none 0 (fun _ => rfl)
    simpa using u
  | cons v a ih =>
    have l : a.length < 7 := by simp at h; omega
    have u := Run.read (q := .fields k ⟨(v::a).length,h⟩) (s := some (.fields k ⟨a.length,l⟩))
      (z := z) (p := z) v (some v) rfl
    exact (u.seq (ih l)).cast rfl rfl (by simp; omega)

theorem address (k : Op) (z n : ℕ) :
    Block (.address k) z (unary n) (some (next k)) z (unary n) (n+1) := by
  induction n with
  | zero => exact Run.read false (some false) rfl
  | succ n ih =>
    have u := Run.read (q := .address k) (s := some (.address k)) (z := z) (p := z)
      true (some true) rfl
    simpa [unary,List.replicate_succ,Nat.add_comm] using u.seq ih

theorem operand (k : Op) (z n : ℕ) (a : List Bool) (h : a.length < 7)
    (e : afterTag k = tick (some (.fields k ⟨a.length,h⟩)) (some false)) :
    Block (beginOp k) z (a++unary n) (some (next k)) z (k.tag++a++unary n)
      (k.code.val+a.length+n+3) := by
  exact (((enter k z e).seq (fields k z a h)).seq (address k z n)).cast rfl rfl (by omega)

end ExpLUTSaved.Uniform.Assembler

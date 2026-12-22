import PE.ExpLUT.Practical.CircuitUniformSwitch

open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Switch
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 600000
set_option maxRecDepth 6000

open Turing.MultiTapeTM
open Wiring (Tick Script Field get getCode send right left mark mark_read)
variable {i j n r m t k u : ℕ} {x y z o : List Bool}

variable {p q : Code}

def Accepts (p : Code) (w y : List Bool) : Prop :=
  ∀ (x : List Bool) (i : ℕ), i ≤ x.length → x.drop i = w → Ends p x i [] y

theorem Accepts.run (v : Accepts p x y) : (machine p).run x = PMF.pure y :=
  start (v x 0 (Nat.zero_le _) rfl)

theorem head_step (e : i < x.length) :
    moveInputPos (mark x i) (1 : SignType) = mark x (i+1) := by
  apply Fin.ext
  have := val_moveInputPos_eq (mark x i) (1 : SignType)
  simp [mark] at *; omega

theorem back_step (e : i < x.length) :
    moveInputPos (mark x (i+1)) (-1 : SignType) = mark x i := by
  apply Fin.ext
  have := val_moveInputPos_eq (mark x (i+1)) (-1 : SignType)
  simp [mark] at *; omega

theorem go (e : i+j ≤ x.length) (v : Ends p x (i+j) o y) :
    Ends (List.replicate j (tick right) ++ p) x i o y := by
  induction j generalizing i with
  | zero => simpa using v
  | succ j ih =>
    rw [List.replicate_succ,List.cons_append]
    apply cons _ (by omega) (head_step (by omega))
    simpa [Wiring.Tick.bit,right,show i+1+j = i+(j+1) by omega] using
      ih (i := i+1) (by omega) (by rw [show i+1+j = i+(j+1) by omega]; exact v)

theorem back (e : i+j ≤ x.length) (v : Ends p x i o y) :
    Ends (List.replicate j (tick left) ++ p) x (i+j) o y := by
  induction j with
  | zero => simpa using v
  | succ j ih =>
    rw [List.replicate_succ,List.cons_append,←Nat.add_assoc]
    apply cons _ e (back_step (i := i+j) (by omega))
    simpa [Wiring.Tick.bit,left] using ih (by omega)

theorem emit (a : Option Bool) (e : i ≤ x.length)
    (v : Ends p x i (o ++ [a.getD (x[i]?.getD false)]) y) :
    Ends (tick (send a) :: p) x i o y :=
  cons _ e (moveInputPos_zero _) v

theorem one (e : i ≤ x.length) (h : (x.drop i).length = n) (a : Field)
    (v : Ends p x i (o ++ [get (x.drop i) a]) y) :
    Ends ((getCode n a).map tick ++ p) x i o y := by
  cases a with
  | inl b => exact emit (some b) e v
  | inr j =>
    simp only [getCode,Wiring.get,List.getD] at *
    split
    · have z : i+j ≤ x.length := by rw [List.length_drop] at h; omega
      rw [List.getElem?_drop] at v
      rw [List.map_append,List.map_append,List.map_replicate,List.map_replicate,
        List.append_assoc,List.append_assoc]
      exact go z (emit none z (back z v))
    · rw [List.getElem?_eq_none (by omega : (x.drop i).length ≤ j)] at v
      exact emit (some false) e v

def leaf (w : Script) : Code := w.map tick ++ [stop]

theorem leaf_ok (e : x.length = n) (w : List Field) :
    Accepts (leaf (w.flatMap (getCode n))) x (w.map (get x)) := by
  intro a i h u
  subst x
  suffices ∀ o, Ends (leaf (w.flatMap (getCode n))) a i o (o ++ w.map (get (a.drop i))) from
    this []
  induction w with
  | nil => intro o; rw [List.map_nil,List.append_nil]; exact end_ok h
  | cons c w ih =>
    intro o
    rw [List.flatMap_cons,leaf,List.map_append,List.append_assoc,List.map_cons]
    apply one h e
    simpa [leaf] using ih (o++[get (a.drop i) c])

end ExpLUTSaved.Uniform.Switch

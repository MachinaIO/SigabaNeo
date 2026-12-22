import PE.ExpLUT.Practical.CircuitUniformScript
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Wiring
open Turing.MultiTapeTM
variable {m n i j k r u : ℕ} {x y z : List Bool}

theorem advance (h : i ≤ x.length) : Does x (List.replicate i right) 0 i [] := by
  induction i with
  | zero => exact first
  | succ i ih =>
    rw [List.replicate_succ']
    exact (ih (by omega)).thenDo (forward h)

theorem rewind (h : i ≤ x.length) : Does x (List.replicate i left) i 0 [] := by
  induction i with
  | zero => exact first
  | succ i ih =>
    rw [List.replicate_succ]
    exact (back h).thenDo (ih (by omega))

abbrev Field := Bool ⊕ ℕ

def get (x : List Bool) : Field → Bool
  | .inl b => b
  | .inr i => x.getD i false

def getCode (n : ℕ) : Field → Script
  | .inl b => [send (some b)]
  | .inr i => if i < n then List.replicate i right ++ [send none] ++ List.replicate i left
              else [send (some false)]

theorem get_ok (e : x.length = n) (a : Field) : Does x (getCode n a) 0 0 [get x a] := by
  cases a with
  | inl b => exact send_ok (some b) (Nat.zero_le _)
  | inr i =>
    simp only [getCode,get]
    split
    · have h : i ≤ x.length := by omega
      exact ((advance h).thenDo (send_ok none h)).thenDo (rewind h)
    · simp only [List.getD,List.getElem?_eq_none (by omega : x.length ≤ i),Option.getD_none]
      exact send_ok (some false) (Nat.zero_le _)

def run (n : ℕ) (t : List Field) := (hardware (t.flatMap (getCode n))).machine
  (t.flatMap (getCode n)).length

theorem clock (n : ℕ) (t : List Field) :
    (run n t).time ≤ t.length * (2*n+1) := by
  change (t.flatMap (getCode n)).length ≤ _
  induction t with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have c : (getCode n a).length ≤ 2*n+1 := by
      cases a with
      | inl b => simp [getCode]
      | inr i =>
        simp only [getCode]
        split <;> simp; omega
    omega

theorem ok (e : x.length = n) (t : List Field) :
    (run n t).run x = PMF.pure (t.map (get x)) := by
  have h : Does x (t.flatMap (getCode n)) 0 0 (t.map (get x)) := by
    induction t with
    | nil => exact first
    | cons a t ih => exact (get_ok e a).thenDo ih
  have r := h [] [] []
  simp only [List.nil_append,List.length_nil,Nat.zero_add] at r
  rw [List.append_nil] at r
  rw [run,Device.law]
  have a : ∀ s, (hardware s).model.initCfg x = cfg s x 0 0 [] := by
    intro s
    apply Cfg.ext
    · simp [Device.model,hardware,q₀_ofTr,cfg]
    · apply Fin.ext; simp [cfg,mark]
    · exact funext fun i => Fin.elim0 i
    · exact funext fun i => Fin.elim0 i
    · rfl
  rw [a,r]
  rfl

end Wiring
end ExpLUTSaved.Uniform

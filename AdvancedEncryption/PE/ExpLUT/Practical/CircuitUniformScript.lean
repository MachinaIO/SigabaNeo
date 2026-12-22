import PE.ExpLUT.Practical.CircuitUniformLaunchInstances

/-! An explicit generator backend with zero work tapes. Emit literal bits,
or move to an input field, emit a bit from that field and rewind. The state
number is the program counter, so its description is charged in full. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Wiring
open Turing.MultiTapeTM
variable {m n i j k r u : ℕ} {x y z : List Bool}

structure Tick where
  dir : SignType
  emit : Option (Option Bool)

def Tick.bit (a : Tick) (b : Option Bool) := a.emit.map (fun o => o.getD (b.getD false))

abbrev Script := List Tick

def action (t : Script) (s : Fin (t.length+1)) (b : Option Bool) :
    Action 0 Bool (Fin (t.length+1)) :=
  if h : s.val < t.length then
    let a := t[s.val]
    ⟨a.dir,Fin.elim0,a.bit b,some ⟨s.val+1,by omega⟩⟩
  else ⟨0,Fin.elim0,none,none⟩

abbrev hardware (t : Script) : Device := ⟨0,t.length+1,0,fun s i _ => action t s i⟩

def mark (x : List Bool) (i : ℕ) : Virtual.Pos x := ⟨min (i+1) (x.length+1),by omega⟩

def cfg (t : Script) (x : List Bool) (k i : ℕ) (o : List Bool) :
    Cfg 0 Bool (Fin (t.length+1)) x :=
  ⟨some ⟨min k t.length,by omega⟩,mark x i,Fin.elim0,Fin.elim0,o⟩

def Does (x : List Bool) (p : Script) (i j : ℕ) (y : List Bool) : Prop :=
  ∀ (l r : Script) (o : List Bool), let t := l++p++r
    (hardware t).model.runFrom (cfg t x l.length i o) p.length =
      cfg t x (l.length+p.length) j (o++y)

variable {p q : Script}
theorem first : Does x [] i i [] := by
  intro l r o
  simp [runFrom]

theorem Does.thenDo (a : Does x p i j y) (b : Does x q j k z) :
    Does x (p++q) i k (y++z) := by
  intro l r o
  have y₀ := a l (q++r) o
  have z₀ := b (l++p) r (o++y)
  dsimp only at *
  simp only [List.length_append,runFrom] at y₀ z₀ ⊢
  rw [Nat.add_comm p.length,Function.iterate_add_apply,Nat.add_comm q.length]
  simp only [Nat.add_assoc] at z₀
  have e : l++(p++q)++r = l++p++(q++r) := by simp
  have f : l++p++q++r = l++p++(q++r) := by simp
  rw [e]
  rw [f] at z₀
  rw [y₀,z₀,List.append_assoc o]

theorem mark_read (h : i ≤ x.length) : Virtual.atHead x (mark x i) = x[i]? := by
  simp [Virtual.atHead,mark,Nat.min_eq_left (Nat.succ_le_succ h)]

theorem single (a : Tick) (h : i ≤ x.length)
    (f : moveInputPos (mark x i) a.dir = mark x j) :
    Does x [a] i j (a.bit x[i]?).toList := by
  intro l r o
  dsimp only
  simp only [List.length_singleton,runFrom,Function.iterate_one]
  rw [step_of_state rfl,Virtual.read]
  have d : l.length < (l++[a]++r).length := by simp
  have w : action (l++[a]++r) ⟨min l.length (l++[a]++r).length,by omega⟩ x[i]? =
      ⟨a.dir,Fin.elim0,a.bit x[i]?,some ⟨l.length+1,by omega⟩⟩ := by
    simp [action]
  simp only [Device.model,hardware,tr_ofTr,cfg,mark_read h,w]
  apply Cfg.ext
  · simp [Action.apply]
  · exact f
  · exact funext fun i => Fin.elim0 i
  · exact funext fun i => Fin.elim0 i
  · simp [Action.apply]

def right : Tick := ⟨1,none⟩
def left : Tick := ⟨-1,none⟩
def send (a : Option Bool) : Tick := ⟨0,some a⟩

theorem forward (h : i < x.length) : Does x [right] i (i+1) [] := by
  apply single right h.le
  apply Fin.ext
  have := val_moveInputPos_eq (mark x i) (1 : SignType)
  simp [right,mark] at *; omega

theorem back (h : i < x.length) : Does x [left] (i+1) i [] := by
  apply single left h
  apply Fin.ext
  have := val_moveInputPos_eq (mark x (i+1)) (-1 : SignType)
  simp [left,mark] at *; omega

theorem send_ok (a : Option Bool) (h : i ≤ x.length) :
    Does x [send a] i i [a.getD (x[i]?.getD false)] :=
  single _ h (moveInputPos_zero _)

end Wiring
end ExpLUTSaved.Uniform

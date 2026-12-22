import PE.ExpLUT.Practical.CircuitUniformFactory

/-! A closed, zero-work-tape generator with the four mode bits and
two unary loop limits on the request tape. The controller uses forward
branches over complete blocks. A jump is measured in states. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Switch
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 600000
set_option maxRecDepth 6000

open Turing.MultiTapeTM
open Wiring (Tick Script Field get getCode send right left mark mark_read)
variable {i j n r m t k u : ℕ} {x y z o : List Bool}

abbrev Op := ℕ × Tick
abbrev Code := List Op
def tick (a : Tick) : Op := (0,a)
def stop : Op := (1,right)
def branch (n : ℕ) : Op := (n+2,right)

def pc (p : Code) (i : ℕ) : Fin (p.length+1) := ⟨min i p.length,by omega⟩

def decode (p : Code) (i : ℕ) (b : Option Bool) : Op → Action 0 Bool (Fin (p.length+1))
  | (0,a) => ⟨a.dir,Fin.elim0,a.bit b,some (pc p (i+1))⟩
  | (1,_) => ⟨0,Fin.elim0,none,none⟩
  | (n+2,_) => ⟨1,Fin.elim0,none,some (pc p (i+1+(if b.getD false then n else 0)))⟩

abbrev chip (p : Code) : Device :=
  ⟨0,p.length+1,0,fun s b _ => decode p s.val b (p.getD s.val stop)⟩

def machine (p : Code) := (chip p).machine p.length

def cfg (p : Code) (x : List Bool) (s i : ℕ) (o : List Bool) :
    Cfg 0 Bool (Fin (p.length+1)) x :=
  ⟨some (pc p s),mark x i,Fin.elim0,Fin.elim0,o⟩

def Ends (p : Code) (x : List Bool) (i : ℕ) (o y : List Bool) : Prop :=
  ∀ (l r : Code) (n : ℕ), p.length ≤ n →
    let q := l ++ (p ++ r)
    let a := (chip q).model.runFrom (cfg q x l.length i o) n
    a.state = none ∧ a.output = y

variable {p q : Code}

theorem fetch (l r : Code) (a : Op) (e : i ≤ x.length) :
    let s := l ++ a :: r
    (chip s).model.step (cfg s x l.length i o) =
      (decode s l.length x[i]? a).apply (cfg s x l.length i o) := by
  dsimp only
  rw [step_of_state rfl,Virtual.read]
  have w : (pc (l ++ a :: r) l.length).val = l.length := by simp [pc]
  simp only [Device.model,chip,tr_ofTr,cfg,mark_read e,w]
  simp [List.getD]

theorem end_ok (e : i ≤ x.length) : Ends [stop] x i o o := by
  intro l r n h
  dsimp only
  have a : (chip (l ++ stop :: r)).model.runFrom (cfg (l ++ stop :: r) x l.length i o) 1 =
      (decode (l ++ stop :: r) l.length x[i]? stop).apply
        (cfg (l ++ stop :: r) x l.length i o) := by
    rw [runFrom,Function.iterate_one,fetch _ _ _ e]
  change 1 ≤ n at h
  simp only [List.singleton_append]
  rw [runFrom_eq_of_halt _ _ h (by rw [a]; rfl),a]
  simp [Action.apply,decode,stop,cfg]

theorem start (v : Ends p x 0 [] y) : (machine p).run x = PMF.pure y := by
  have a : (chip p).model.initCfg x = cfg p x 0 0 [] := by
    apply Cfg.ext
    · simp [Device.model,chip,q₀_ofTr,cfg,pc]
    · apply Fin.ext; simp [cfg,mark]
    · exact funext fun i => Fin.elim0 i
    · exact funext fun i => Fin.elim0 i
    · rfl
  have b := v [] [] _ le_rfl
  simp only [List.nil_append,List.length_nil] at b
  rw [List.append_nil] at b
  rw [machine,Device.law,a,b.2]

theorem cons (a : Tick) (e : i ≤ x.length)
    (moved : moveInputPos (mark x i) a.dir = mark x j)
    (v : Ends p x j (o ++ (a.bit x[i]?).toList) y) :
    Ends (tick a :: p) x i o y := by
  intro l r n h
  cases n with
  | zero => simp at h
  | succ n =>
    have b := v (l++[tick a]) r n (by simpa using h)
    dsimp only at b ⊢
    rw [List.append_assoc,List.singleton_append,
      show (l++[tick a]).length = l.length+1 by simp] at b
    rw [List.cons_append]
    let s := l ++ tick a :: (p ++ r)
    have d : (decode s l.length x[i]? (tick a)).apply (cfg s x l.length i o) =
        cfg s x (l.length+1) j (o ++ (a.bit x[i]?).toList) := by
      apply Cfg.ext
      · rfl
      · exact moved
      · exact funext fun i => Fin.elim0 i
      · exact funext fun i => Fin.elim0 i
      · simp [cfg,Action.apply,decode,tick]
    rw [runFrom,Function.iterate_succ_apply,fetch _ _ _ e,d]
    exact b

end ExpLUTSaved.Uniform.Switch

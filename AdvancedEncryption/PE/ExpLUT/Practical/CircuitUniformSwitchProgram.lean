import PE.ExpLUT.Practical.CircuitUniformSwitchRead

/-! A single transition table runs every stage and schedule within the
chosen unary capacity. Table contents only appear on the input tape. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Switch
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 600000
set_option maxRecDepth 6000

open Turing.MultiTapeTM
open Wiring (Tick Script Field get getCode send right left mark mark_read)
variable {i j n r m t k u : ℕ} {x y z o : List Bool}

variable {p q : Code}

open Batch (Query Mode)
open Portable (Shape encShape)
open Wiring (script count pins)
open FinitePE BlockSampler
abbrev Board := Shape × ℕ
abbrev encBoard := encPair encShape encUnary
def width (b : Board) (a : Mode) := if a.2 then (if a.1 then 0 else b.2) else 70*64

def program (b : Board) (n : ℕ) :=
  pairRead fun a => pairRead fun m => choose n fun t => choose n fun r =>
    leaf (script (b.1,(a,m,r),t,width b a))

def generator (b : Board) (n : ℕ) := machine (program b n)

def word (q : Query) (t : ℕ) (x : List Bool) :=
  q.1.1 :: q.1.2 :: q.2.1.1 :: q.2.1.2 :: counter t (counter q.2.2 x)

theorem word_size (q : Query) :
    (word q t x).length = t+q.2.2+x.length+6 := by
  simp [word,counter]; omega

theorem valid (b : Board) (q : Query) (ht : t ≤ n) (hr : q.2.2 ≤ n) (l : x.length = width b q.1) :
    Accepts (program b n) (word q t x) (Wiring.generate b.1 q t x) := by
  let a := Wiring.compiler b.1 q t (width b q.1)
  rw [←a.valid _ l]
  exact pair_ok q.1 (pair_ok q.2.1 (choose_ok ht (choose_ok hr (leaf_ok l a.pins))))

variable {p' : Params} {J : KeyNet.InputData p'} {f : Factors}
  (h : Fits p') (b : Initialized J.profile f) (d : Calibrated.Request J k)

def board (k : ℕ) : Board := (Portable.shape h b k,Calibrated.prefixSize J k+70*64+70*64)
def command (t : ℕ) (q : Query) := word q t (pins d q)

theorem registers (a : Fits (Depth.atDepth p' t)) (q : Query) (ht : t ≤ n) (hr : q.2.2 ≤ n) :
    Tables.Result (fun _ => generator (board h b k) n) (command d t q)
      (Calibrated.generate h b k (Calibrated.input t d q)) (Calibrated.target a d q) := by
  have z := Wiring.registers h b a d q
  refine ⟨fun _ => Device.deterministic _ _,fun _ _ => ?_,z.correct,z.replay⟩
  have u := (valid (board h b k) q ht hr (Wiring.pin_length d q)).run
  have v : Wiring.generate (board h b k).1 q t (pins d q) =
      Portable.applyShape (Portable.shape h b k) (Calibrated.input t d q) :=
    Wiring.agreement _ (Calibrated.input t d q)
  rw [v,Portable.shape_eq] at u
  exact u

theorem capacity (a : Fits (Depth.atDepth p' t)) (q : Query) :
    Tables.Result (generator (board h b k)) (command d t q)
      (Calibrated.generate h b k (Calibrated.input t d q)) (Calibrated.target a d q) := by
  have z := Wiring.registers h b a d q
  refine ⟨fun _ => Device.deterministic _ _,?_,z.correct,z.replay⟩
  intro n l
  have u := l
  rw [command,word_size] at u
  exact (registers h b d a q (n := n) (by omega) (by omega)).build n l

end ExpLUTSaved.Uniform.Switch

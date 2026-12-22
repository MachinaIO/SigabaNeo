import PE.ExpLUT.Practical.CircuitUniformWireLink

/-! A closed script for every shape, public field count, depth and
query. Only the registers used by the selected stage go on the tape. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Wiring
open Turing.MultiTapeTM
variable {m n i j k r u : ℕ} {x y z : List Bool}

open Batch Batch.Macro
open Portable (Block Probe Key Shape)
variable (s : Shape) (q : Query) (t : ℕ)

def fields (x : Calibrated.Task) : List Bool :=
  if x.2.2.2.2.1.2 then
    if x.2.2.2.2.1.1 then [] else Variable.concat x.2
  else Variable.active x.2

def call (a : Key) (q : Query) (x : List Bool) :=
  if q.2.1.1 then
    (if q.2.1.2 then a.rowCall x q.2.2 else a.indexedCall x q.2.2)
  else a.basic.call x

def generate (x : List Bool) :=
  if q.1.2 then
    if q.1.1 then s.scan.link 0 t s.dec.plain else
    s.key.scan.link (s.key.coins ([],[],[],q)) t (call s.key q x)
  else codeword (if q.1.1 then s.enc.call x else s.setup.call x)

theorem agreement (x : Calibrated.Task) :
    generate s x.2.2.2.2 x.1 (fields x) = Portable.applyShape s x := by
  rcases x with ⟨t,a,b,c,⟨_|_,_|_⟩,q⟩ <;>
    simp only [generate,Portable.applyShape,fields,call,Key.call,Key.coins,Bool.false_eq_true,↓reduceIte]

open Wired

def choose (n : ℕ) (a : Key) :
    Wired n (fun x => unfoldBook (call a q x).1 (call a q x).2) :=
  if u : q.2.1.1 then
    if v : q.2.1.2 then
      (rows n a q.2.2).cast (by intros; simp only [call,u,v,↓reduceIte])
    else (index n a q.2.2).cast (by intros; simp only [call,u,v,Bool.false_eq_true,↓reduceIte])
  else (block n a.basic).cast (by intros; simp only [call,u,Bool.false_eq_true,↓reduceIte])

def compiler (n : ℕ) : Wired n (generate s q t) :=
  if u : q.1.2 then
    if v : q.1.1 then
      (Wired.fix n (s.scan.link 0 t s.dec.plain)).cast (by intros; simp only [generate,u,v,↓reduceIte])
    else
      (link s.key.scan (s.key.coins ([],[],[],q)) t (c := call s.key q)
        (choose q n s.key)).cast (by intros; simp only [generate,u,v,Bool.false_eq_true,↓reduceIte])
  else
    if v : q.1.1 then (direct n s.enc).cast (by intros; simp only [generate,u,v,Bool.false_eq_true,↓reduceIte])
    else (direct n s.setup).cast (by intros; simp only [generate,u,v,Bool.false_eq_true,↓reduceIte])

def engine (n : ℕ) := (compiler s q t n).machine

theorem apply (x : Calibrated.Task) (e : (fields x).length = n) :
    (engine s x.2.2.2.2 x.1 n).run (fields x) = PMF.pure (Portable.applyShape s x) := by
  rw [engine,Wired.correct _ e,agreement]

theorem cycles (x : Calibrated.Task) (e : (fields x).length = n) :
    (engine s x.2.2.2.2 x.1 n).time ≤ (Portable.applyShape s x).length * (2*n+1) := by
  rw [←agreement]; exact Wired.time _ e

end Wiring
end ExpLUTSaved.Uniform

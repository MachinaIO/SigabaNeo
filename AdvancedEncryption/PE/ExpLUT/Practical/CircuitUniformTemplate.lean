import PE.ExpLUT.Practical.CircuitUniformScriptFields
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Wiring
open Turing.MultiTapeTM
variable {m n i j k r u : ℕ} {x y z : List Bool}

abbrev Render := List Bool → List Bool

structure Wired (n : ℕ) (f : Render) where
  pins : List Field
  valid : ∀ x : List Bool, x.length = n → pins.map (get x) = f x

namespace Wired
variable {f g : Render}
def fix (n : ℕ) (a : List Bool) : Wired n (fun _ => a) :=
  ⟨a.map Sum.inl,by intros; simp [List.map_map,Function.comp_def,get]⟩

def slot (n i : ℕ) : Wired n (fun x => [x.getD i false]) := ⟨[.inr i],fun _ _ => rfl⟩

def cast (w : Wired n f) (e : ∀ x : List Bool, x.length = n → f x = g x) : Wired n g :=
  ⟨w.pins,fun x l => (w.valid _ l).trans (e x l)⟩

def cat (w : Wired n f) (v : Wired n g) : Wired n (fun x => f x ++ g x) :=
  ⟨w.pins++v.pins,by intro x h; rw [List.map_append,w.valid _ h,v.valid _ h]⟩

def drop (w : Wired n f) (k : ℕ) : Wired n (fun x => (f x).drop k) :=
  ⟨w.pins.drop k,by intro x h; rw [List.map_drop,w.valid _ h]⟩

def many {A : Type} {p : A → Render} (n : ℕ) (l : List A) (w : ∀ i, Wired n (p i)) :
    Wired n (fun x => l.flatMap fun i => p i x) := by
  refine ⟨l.flatMap (fun i => (w i).pins),?_⟩
  intro x h
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons,List.map_append,(w a).valid _ h,ih,List.flatMap_cons]

theorem size (w : Wired n f) (e : x.length = n) : w.pins.length = (f x).length := by
  rw [←w.valid x e,List.length_map]

def packet (m k : ℕ) (w : Wired n f) :
    Wired n (fun x => Assembler.unary m ++ Assembler.unary (width m k (f x).length) ++ f x) :=
  ((fix n (Assembler.unary m ++ Assembler.unary (width m k w.pins.length))).cat w).cast
    (by intro x e; rw [w.size e])

def machine (w : Wired n f) := run n w.pins

theorem deterministic (w : Wired n f) : w.machine.Deterministic := Device.deterministic _ _

theorem correct (w : Wired n f) (e : x.length = n) : w.machine.run x = PMF.pure (f x) := by
  rw [machine,ok e,w.valid _ e]

theorem time (w : Wired n f) (e : x.length = n) : w.machine.time ≤ (f x).length * (2*n+1) := by
  rw [←w.size e]; exact clock _ _

theorem states (w : Wired n f) : w.machine.states = w.machine.time+1 := rfl

theorem description (w : Wired n f) :
    w.machine.descLen = 6*w.machine.states*(4+w.machine.states.size) := by
  change 6*w.machine.states*3^0*3^0*(4+4*0+w.machine.states.size) = _
  simp

end Wired
end Wiring
end ExpLUTSaved.Uniform

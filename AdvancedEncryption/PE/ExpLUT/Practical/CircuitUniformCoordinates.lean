import PE.ExpLUT.Practical.CircuitUniformPowers

/-! A single polynomial-time transducer indexed by the dimension, the
number of half-angle steps and the public word width. Output order is
entry, coordinate, positive/negative part, then low bit first. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Binary
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

open Turing.MultiTapeTM ComputableTidilyInPolyTime
open Tables
variable {A : Type} {E : A ↪ List Bool}
abbrev Num (E : A ↪ List Bool) (f : A → ℕ) := ComputableTidilyInPolyTime f E encUnary

def coordinates (n d j i : ℕ) : Point :=
  let t := ((2*j+1)*i) % (2*n)
  turn (t/(n/2)) (power d (t%(n/2)))

theorem coordinates_eq (p : Params) (d : ℕ) (j i : Fin p.n) :
    coordinates p.n d j i = roots p d j i := by
  unfold coordinates roots entry
  dsimp only
  rw [powers_eq]
  by_cases h : p.n/2 = 0
  · rw [h,Nat.mod_zero]
    have hn := j.isLt
    have u := Nat.mod_lt ((2*j.val+1)*i.val) (by omega : 0 < 2*p.n)
    omega
  · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero h)).le.trans (by omega)

variable {n d i j k : A → ℕ}
theorem div_u (hn : Num E n) (hi : Num E i) : Num E (fun a => n a / i a) :=
  unary_div.comp (prod hn hi)

theorem mod_u (hn : Num E n) (hi : Num E i) : Num E (fun a => n a % i a) :=
  unary_mod.comp (prod hn hi)

theorem coordinates_pt (hn : Num E n) (hd : Num E d) (hj : Num E j) (hi : Num E i) :
    ComputableTidilyInPolyTime (fun a => coordinates (n a) (d a) (j a) (i a)) E encPoint := by
  have s : Num E (fun x => ((2*j x+1)*i x)%(2*n x)) := by
    apply mod_u <;> unfold Num at * <;> fun_prop
  have f := div_u hn (const 2)
  exact (turn_pt (div_u s f).computableInPolyTime
    (power_pt hd.computableInPolyTime (mod_u s f).computableInPolyTime)).tidy

def component (z : Point) (u v : ℕ) :=
  let a := if u = 0 then z.1 else z.2
  if v = 0 then a.toNat else (-a).toNat

theorem component_pt {z : A → Point} (hz : ComputableTidilyInPolyTime z E encPoint)
    (hj : Num E j) (hi : Num E i) :
    ComputableTidilyInPolyTime (fun x => component (z x) (j x) (i x)) E encNat := by
  have a : ComputableTidilyInPolyTime (fun x => if j x = 0 then (z x).1 else (z x).2) E encIntBin :=
    ite_decide (decide_eq' hj (const 0)) ((fst _ _).comp hz) ((snd _ _).comp hz)
  have l := ComputableInPolyTime.intBin_toNat.tidy
  exact ite_decide (decide_eq' hi (const 0)) (l.comp a)
    (l.comp (ComputableInPolyTime.intBin_neg.tidy.comp a))

def atBit (n d k i : ℕ) :=
  let x := i/(2*(2*k))
  let b := i%(2*(2*k))
  let c := b%(2*k)
  (component (coordinates n d (x/n) (x%n)) (b/(2*k)) (c/k)).testBit (c%k)

theorem atBit_pt (hn : Num E n) (hd : Num E d) (hk : Num E k) (hi : Num E i) :
    ComputableTidilyInPolyTime (fun x => atBit (n x) (d x) (k x) (i x)) E encBool := by
  have f : Num E (fun x => 2*k x) := by unfold Num at *; fun_prop
  have g : Num E (fun x => 2*(2*k x)) := by unfold Num at *; fun_prop
  have x := div_u hi g
  have b := mod_u hi g
  have c := mod_u b f
  exact binary_testBit (component_pt (coordinates_pt hn hd (div_u x hn) (mod_u x hn))
    (div_u b f) (div_u c hk)) (mod_u c hk)

theorem mapBits {f : A → ℕ → Bool} (l : Num E n)
    (h : ComputableTidilyInPolyTime (fun p : A × ℕ => f p.1 p.2) (encPair E encUnary) encBool) :
    ComputableTidilyInPolyTime (fun x => (List.range (n x)).map (f x)) E encBits := by
  have t := flatMapToBitsWithInput (enc := encUnary) (f := fun x j => [f x j])
    (range.comp l) (bitsCons h (const []))
  have h' : (fun x => (List.range (n x)).map (f x)) =
      (fun x => (List.range (n x)).flatMap (fun j => [f x j])) := by
    funext x
    rw [←List.flatMap_singleton' ((List.range (n x)).map (f x)),List.flatMap_map]
  rw [h']
  exact t

def build (n d k : ℕ) := (List.range ((n*n)*(2*(2*k)))).map (atBit n d k)

theorem build_pt (hn : Num E n) (hd : Num E d) (hk : Num E k) :
    ComputableTidilyInPolyTime (fun x => build (n x) (d x) (k x)) E encBits := by
  unfold build
  apply mapBits
  · unfold Num at *; fun_prop
  · exact atBit_pt (hn.comp (fst _ _)) (hd.comp (fst _ _)) (hk.comp (fst _ _)) (snd _ _)

abbrev Design := ℕ × ℕ × ℕ
abbrev encDesign := encPair encUnary (encPair encUnary encUnary)
theorem root_machine : Batch.Timed encDesign (fun p : Design => build p.1 p.2.1 p.2.2) :=
  Batch.timed (build_pt (fst _ _) ((fst _ _).comp (snd _ _)) ((snd _ _).comp (snd _ _)))
end ExpLUTSaved.Uniform.Binary

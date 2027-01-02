import SigabaNeoStd.Circuit.Unsigned.Lookup
import SigabaNeoStd.Circuit.Unsigned.Random

/-! # Logical witnesses for finite word functions

The balanced selection tree supplies an ordinary NAND network, a plan
and a checked equation page. Its size is exponential in the input bits.
It is a logical specification, independent of the device implementation.
-/

namespace SigabaNeo.Fixed.Unsigned

namespace Word

variable {C : Context} {m n : ℕ}

def tabulate (x : Word C m) (f : BitVec m → Word C n) : Word C n :=
  muxTree m x (fun j => f (BitVec.ofNat m j))

theorem bits_tabulate (x : Word C m) (f : BitVec m → Word C n) (z : C.Input) :
    (tabulate x f).bits z = (f (x.bits z)).bits z := by
  rw [tabulate,bits_keyed,Nat.mod_eq_of_lt (x.bits z).isLt,BitVec.ofNat_toNat, BitVec.setWidth_eq]

def applyFn (x : Word C m) (f : BitVec m → BitVec n) : Word C n :=
  x.tabulate fun b => .constant n (f b).toNat

theorem bits_applyFn (x : Word C m) (f : BitVec m → BitVec n) (z : C.Input) :
    (applyFn x f).bits z = f (x.bits z) := by
  rw [applyFn,bits_tabulate,bits_constant,BitVec.ofNat_toNat, BitVec.setWidth_eq]

end Word

namespace Finite

variable {n : ℕ} {a b out : Width}

def sample (name : Title) (pos : 0 < n) (out : Width) (f : BitVec n → BitVec out.n) : Subcircuit [] [.uint out] :=
  draw name (n-1) out ((coins (n-1+1)).applyFn fun r => f (r.cast (Nat.sub_add_cancel pos)))

theorem sample_coins (name : Title) (pos : 0 < n) (f : BitVec n → BitVec out.n) :
    (sample name pos out f).circuit.coins = n :=
  (draw_coins name (out:=out) _).trans (by omega)

theorem sample_run (name : Title) (pos : 0 < n) (f : BitVec n → BitVec out.n)
    (x : Env []) (r : BitVec (sample name pos out f).circuit.coins) :
    (sample name pos out f).circuit.run x r =
      .cons ⟨f (r.cast (sample_coins (out:=out) name pos f))⟩ .nil := by
  have e := sample_coins (out:=out) name pos f
  unfold sample at *
  erw [draw_run,Word.bits_applyFn]
  change Fixed.Bundle.cons (F:=Val) (t:=Ty.uint out) (Γ:=[]) ⟨f ((r.extractLsb' 0 (n-1+1)).cast (Nat.sub_add_cancel pos))⟩
    .nil = _
  rw [BitVec.extractLsb'_eq_cast (by omega),BitVec.cast_cast]

def samplePair (name : Title) (pos : 0 < n) (a b out : Width) (f : BitVec a.n → BitVec b.n → BitVec n → BitVec out.n) :
    Subcircuit [.uint a,.uint b] [.uint out] :=
  randomInputs name (n-1) out <|
    (randomLeft a b (n-1+1)).tabulate fun x =>
    (randomRight a b (n-1+1)).tabulate fun y =>
    (randomTape a b (n-1+1)).applyFn fun r => f x y (r.cast (Nat.sub_add_cancel pos))

theorem samplePair_coins (name : Title) (pos : 0 < n) (f : BitVec a.n → BitVec b.n → BitVec n → BitVec out.n) :
    (samplePair name pos a b out f).circuit.coins = n :=
  (randomInputs_coins (a:=a) (b:=b) (out:=out) name _).trans (by omega)

theorem samplePair_run (name : Title) (pos : 0 < n) (f : BitVec a.n → BitVec b.n → BitVec n → BitVec out.n)
    (x : Env [.uint a,.uint b]) (r : BitVec (samplePair name pos a b out f).circuit.coins) :
    (samplePair name pos a b out f).circuit.run x r =
      .cons ⟨f (x.get .here).data (x.get (.prev .here)).data
        (r.cast (samplePair_coins (a:=a) (b:=b) (out:=out) name pos f))⟩ .nil := by
  have e := samplePair_coins (a:=a) (b:=b) (out:=out) name pos f
  unfold samplePair at *
  erw [randomInputs_run,Word.bits_tabulate,Word.bits_tabulate,Word.bits_applyFn]
  change Fixed.Bundle.cons (F:=Val) (t:=Ty.uint out) (Γ:=[])
    ⟨f (x.get .here).data (x.get (.prev .here)).data ((r.extractLsb' 0 (n-1+1)).cast (Nat.sub_add_cancel pos))⟩ .nil = _
  rw [BitVec.extractLsb'_eq_cast (by omega),BitVec.cast_cast]

/-- A sampler with a zero budget has one outcome and needs no extra coins. -/
def fixed (name : Title) (out : Width) (v : BitVec out.n) : Subcircuit [] [.uint out] where
  circuit := .bind (.const (t:=.uint out) ⟨v⟩) (.ret (.cons (.wire .here) .nil))
  body := .basic _
  page := {
    name := name.name, identifier := name.valid, args := [], arity := rfl
    body := .output .s (.nat v.toNat)
    valid := rfl
    exact := by intro x r; rfl }

def fromTape (name : Title) (n : ℕ) (out : Width) (f : BitVec n → BitVec out.n) :=
  if h : 0 < n then sample name h out f else fixed name out (f 0)

variable (name : Title) (f : BitVec n → BitVec out.n)

theorem fromTape_coins : (fromTape name n out f).circuit.coins = n := by
  unfold fromTape
  split
  · exact sample_coins (out:=out) _ _ _
  · change 0 = n; omega

theorem fromTape_run (x : Env []) (r : BitVec (fromTape name n out f).circuit.coins) :
    (fromTape name n out f).circuit.run x r =
      .cons ⟨f (r.cast (fromTape_coins (out:=out) name f))⟩ .nil := by
  suffices ∀ (s : Subcircuit [] [.uint out]), s = fromTape name n out f →
      ∀ (e : s.circuit.coins = n) (t : BitVec s.circuit.coins),
        s.circuit.run x t = .cons ⟨f (t.cast e)⟩ .nil from
    this _ rfl (fromTape_coins (out:=out) name f) r
  intro s h
  unfold fromTape at h
  split at h
  · rename_i pos
    subst s
    exact fun _ t => sample_run (out:=out) name pos f x t
  · have hn : n = 0 := by omega
    subst n s
    intro e t
    rw [show t.cast e = 0 from Subsingleton.elim _ _]
    rfl

end Finite
end SigabaNeo.Fixed.Unsigned

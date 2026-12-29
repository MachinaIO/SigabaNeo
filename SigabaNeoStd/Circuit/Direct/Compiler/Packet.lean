import SigabaNeoStd.Circuit.Direct.CoinStream

/-! A continuation returns a packet. Its first two wires record an
early exit (rejection or a coin request). A guard selects only those
two wires. The payload is masked once at the outer interface. -/
namespace SigabaNeo.Circuit.Direct.Compiler
open Cslib Block
set_option autoImplicit false

abbrev Replies := List (Fin 2)
abbrev Result := Option (List Bool)

variable {ops : Nat}

def event : Result → Event ops
  | none => .inr (.inl 1)
  | some xs => .inl xs

/-- Follow exactly the supplied coin replies. A finished computation
ignores spare bits. No external oracle action satisfies this relation. -/
inductive Responds (test : Result → Prop) : Replies → Process ops → Prop where
  | done {rs : Replies} {xs : List Bool} (h : test (some xs)) : Responds test rs (.pure xs)
  | ask {k : Fin 2 → Process ops} (h : test none) :
      Responds test [] (.liftBind (.inl 1) k)
  | next {a : Fin 2} {rs : Replies} {k : Fin 2 → Process ops}
      (h : Responds test rs (k a)) :
      Responds test (a :: rs) (.liftBind (.inl 1) k)

theorem Responds.map {f g : Result → Prop} {rs : Replies} {p : Process ops}
    (h : Responds f rs p) (hg : ∀ v, f v → g v) : Responds g rs p := by
  induction h with
  | done h => exact .done (hg _ h)
  | ask h => exact .ask (hg _ h)
  | next _ ih => exact .next ih

theorem Responds.execute (d : Driver) (p : Process ops) (xs : List (List Bool))
    (h : ∀ rs, Responds (fun v => d.Emits (xs ++ coinFrames rs) (event v : Event ops)) rs p) :
    d.controller.Executes xs p := by
  induction p generalizing xs with
  | pure bs =>
    have hh := h []
    cases hh with
    | done he => exact Driver.done (by simpa [coinFrames,event] using he)
  | liftBind q k ih =>
    have hh := h []
    cases hh with
    | ask he =>
      apply Driver.ask
      · simpa [coinFrames,event] using he
      intro a
      apply ih
      intro rs
      have hh := h (a :: rs)
      cases hh with
      | next e => simpa [coinFrames,List.append_assoc] using! e

structure Packet where
  capacity : Nat
  logic : Block

namespace Packet

def Encodes (p : Packet) (x : Bus) (v : Result) : Prop :=
  let y := p.logic.run x
  if y 0 then v = (if y 1 then none else some [])
  else ∃ bs, v = some bs ∧ bs.length ≤ p.capacity ∧
    ∀ i ≤ p.capacity, y (2+i) = (wordCode bs).testBit i

def Realizes (p : Packet) (x : Bus) (rs : Replies) (q : Process ops) :=
  Responds (p.Encodes x) rs q

def reject : Packet := ⟨0,constant 1⟩

theorem reject_ok (x : Bus) (rs : Replies) :
    reject.Realizes x rs (.pure [] : Process ops) := .done (by simp [Encodes,reject,constant_run,show Nat.testBit 1 1 = false by decide])

def feed (b : Block) (p : Packet) : Packet := ⟨p.capacity,seq b p.logic⟩

theorem feed_ok {b : Block} {p : Packet} {x : Bus} {rs : Replies} {q : Process ops}
    (h : p.Realizes (b.run x) rs q) : (p.feed b).Realizes x rs q := h

/-- Test true continues. Test false overrides the continuation's status. -/
def check (test : Block) (draw : Bool) (p : Packet) : Packet :=
  let choose := seq (pair 3 (wire 0) (constant (if draw then 3 else 1))) (mux 2)
  ⟨p.capacity,seq (pair 1 test p.logic) (pair 2 choose (wire 3))⟩

private theorem check_bits (p : Packet) (x : Bus) (b : Block) (draw : Bool) :
    let z := (p.check b draw).logic.run x
    let y := p.logic.run x
    z 0 = (if b.run x 0 then y 0 else true) ∧
    z 1 = (if b.run x 0 then y 1 else draw) ∧
    ∀ i, z (2+i) = y (2+i) := by
  let y := p.logic.run x
  let t := append 1 (b.run x) y
  let c := (if draw then 3 else 1 : Nat)
  let u := append 3 t c.testBit
  have e : (p.check b draw).logic.run x =
      append 2 ((mux 2).run u) ((wire 3).run t) := by
    simp only [check,seq_run,pair_run,wire_id,constant_run,u,c,t,y]
  dsimp only
  rw [e]
  refine ⟨?_,?_,?_⟩
  · rw [append_left (by decide : 0<2),mux_bit u _ (by decide)]
    cases draw <;> simp [u,t,c,y,append]
  · rw [append_left (by decide : 1<2),mux_bit u _ (by decide)]
    cases draw <;> simp [u,t,c,y,append,show Nat.testBit 1 1 = false by decide,
      show Nat.testBit 3 1 = true by decide]
  intro i
  rw [append_right,wire_at,show 3+i=1+(2+i) by omega]
  exact append_right 1 (2+i)

theorem proceed {p : Packet} {x : Bus} {b : Block} {rs : Replies} {q : Process ops}
    (draw : Bool) (hb : b.run x 0 = true) (h : p.Realizes x rs q) :
    (p.check b draw).Realizes x rs q := by
  obtain ⟨h₀,h₁,hr⟩ := check_bits p x b draw
  apply Responds.map h
  intro v hv
  simpa only [Encodes,h₀,h₁,hr,hb,↓reduceIte] using! hv

theorem stopped (p : Packet) {x : Bus} {b : Block} (draw : Bool) (hb : b.run x 0 = false) :
    (p.check b draw).Encodes x (if draw then none else some []) := by
  obtain ⟨h₀,h₁,_⟩ := check_bits p x b draw
  simp only [Encodes,h₀,h₁,hb,↓reduceIte,Bool.false_eq_true]

def render (p : Packet) : Block :=
  let w := p.capacity+1
  seq p.logic (pair 2 (pair 1 (band (wire 0) (wire 1)) (constant 0))
    (seq (pair 1 (wire 0) (pair w (constant 1) (wire 2))) (mux w)))

def family (f : Nat → Packet) : Driver where
  width n := (f n).capacity+2
  logic n := (f n).render

theorem render_bits (p : Packet) (x : Bus) :
    let z := p.render.run x
    let y := p.logic.run x
    z 0 = (y 0 && y 1) ∧ z 1 = false ∧
    ∀ i ≤ p.capacity, z (2+i) = if y 0 then Nat.testBit 1 i else y (2+i) := by
  simp only [render,seq_run,pair_run,wire_id,constant_run]
  refine ⟨?_,rfl,?_⟩
  · exact band_bit (wire 0) (wire 1) _
  intro i hi
  rw [append_right,mux_bit _ _ (by omega),Nat.add_assoc,append_right,append_right,
    append_left (by omega),append_right,wire_at,append_left (by omega)]

theorem emits {xs : List (List Bool)} {f : Nat → Packet} {v : Result}
    (h : (f (encodeTuple xs).length).Encodes (stream (encodeTuple xs)) v) :
    (family f).Emits xs (event v : Event ops) := by
  let p := f (encodeTuple xs).length
  let x := stream (encodeTuple xs)
  let y := p.logic.run x
  have e := render_bits p x
  have out : (eventCode (event v : Event ops)) < 2^(p.capacity+3) ∧
      ∀ i < p.capacity+3, p.render.run x i = (eventCode (event v : Event ops)).testBit i := by
    change p.Encodes x v at h
    unfold Encodes at h
    dsimp only at h
    have small : 8 ≤ 2^(p.capacity+3) := Nat.pow_le_pow_right (by decide : 0<2)
      (show 3 ≤ p.capacity+3 by omega)
    by_cases h0 : y 0 = true
    · rw [ite_eq_left h0] at h
      subst v
      change eventCode (event (if y 1 then none else some []) : Event ops) < _ ∧ _
      by_cases h1 : y 1 = true
      · rw [ite_eq_left h1]
        refine ⟨Nat.lt_of_lt_of_le (by decide : 5 < 8) small,?_⟩
        intro i hi
        match i with
        | 0 => rw [e.1]; change (y 0 && y 1) = Nat.testBit 5 0; rw [h0,h1]; decide
        | 1 => rw [e.2.1];exact (by decide : false = Nat.testBit 5 1)
        | i+2 =>
          rw [Nat.add_comm i 2,e.2.2 _ (by omega),ite_eq_left h0]
          change Nat.testBit 1 i = Nat.testBit 5 (2+i)
          rw [Nat.add_comm 2 i,Nat.testBit_succ,Nat.testBit_succ]
      · rw [ite_eq_right h1]
        refine ⟨Nat.lt_of_lt_of_le (by decide : 4 < 8) small,?_⟩
        intro i hi
        match i with
        | 0 => rw [e.1]; change (y 0 && y 1) = Nat.testBit 4 0; rw [h0,Bool.eq_false_iff.mpr h1]; decide
        | 1 => rw [e.2.1];exact (by decide : false = Nat.testBit 4 1)
        | i+2 =>
          rw [Nat.add_comm i 2,e.2.2 _ (by omega),ite_eq_left h0]
          change Nat.testBit 1 i = Nat.testBit 4 (2+i)
          rw [Nat.add_comm 2 i,Nat.testBit_succ,Nat.testBit_succ]
    · rw [ite_eq_right h0] at h
      obtain ⟨bs,rfl,len,hb⟩ := h
      refine ⟨Nat.lt_of_lt_of_le (output_width bs).2 (Nat.pow_le_pow_right (by decide) (by omega)),?_⟩
      intro i hi
      change _ = (2^2 * wordCode bs).testBit i
      rw [Nat.testBit_two_pow_mul]
      match i with
      | 0 => rw [e.1]; change (y 0 && y 1) = false; simp [h0]
      | 1 => exact e.2.1
      | i+2 =>
        rw [Nat.add_comm i 2,e.2.2 _ (by omega),ite_eq_right h0,
          decide_eq_true (by omega : 2+i ≥ 2),Bool.true_and,Nat.add_sub_cancel_left]
        exact hb i (by omega)
  exact out

end Packet

end SigabaNeo.Circuit.Direct.Compiler

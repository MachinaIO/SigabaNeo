import SigabaNeoStd.Circuit.Unsigned.Interface

/-! Two input words and a uniform random tape. The equation has free
variables r, a and b in the same order as the fixed page bindings. -/
namespace SigabaNeo.Fixed.Unsigned

open Paper

def randomPair (a b : Width) (n : ℕ) : Context :=
  ⟨.pair (.vec a.n) (.pair (.vec b.n) (.vec n)), [(.r, ℕ),(.a, ℕ),(.b, ℕ)],
    fun x => (x.2.2.toNat,x.1.toNat,x.2.1.toNat,())⟩

def randomLeft (a b : Width) (n : ℕ) : Word (randomPair a b n) a.n :=
  ⟨.fst,.var .a,fun _ => rfl⟩
def randomRight (a b : Width) (n : ℕ) : Word (randomPair a b n) b.n :=
  ⟨.seq .snd .fst,.var .b,fun _ => rfl⟩
def randomTape (a b : Width) (n : ℕ) : Word (randomPair a b n) n :=
  ⟨.seq .snd .snd,.var .r,fun _ => rfl⟩

variable {a b out : Width} {n : ℕ}

private def randomCircuit (n : ℕ) (out : Width) (z : Word (randomPair a b (n+1)) out.n) :
    Circuit [.uint a, .uint b] [.uint out] :=
  .bind (.uniformBits ⟨n+1, Nat.succ_pos _⟩)
    (.bind (.circuit (t := .uint out)
      (.pair (.word (.wire (.prev .here)))
        (.pair (.word (.wire (.prev (.prev .here)))) (.word (.wire .here)))) z.net)
      (.ret (.cons (.wire .here) .nil)))

def randomInputs (name : Title) (n : ℕ) (out : Width)
    (z : Word (randomPair a b (n+1)) out.n) :
    Subcircuit [.uint a, .uint b] [.uint out] where
  circuit := randomCircuit n out z
  body := .basic _
  page := {
    name := name.name, identifier := name.valid, args := [.a,.b], arity := rfl
    body := .output .s z.term
    valid := rfl
    exact := by
      intro x r
      match x with
      | .cons i (.cons j .nil) =>
        let w := (BitVec.ofFin r).extractLsb' 0 (n+1)
        have h : w.toNat = r.val := by
          have hr := r.isLt
          change _ < 2 ^ (0 + (n+1)) at hr
          rw [Nat.zero_add] at hr
          simp [w,BitVec.extractLsb'_toNat,Nat.mod_eq_of_lt hr]
        change z.term.eval (r.val,i.data.toNat,j.data.toNat,()) =
          (z.net.eval (i.data,j.data,w)).toNat
        exact (congrArg (fun t => z.term.eval (t,i.data.toNat,j.data.toNat,())) h.symm).trans
          (z.exact (i.data,j.data,w)) }

theorem randomInputs_coins (name : Title) (z : Word (randomPair a b (n+1)) out.n) :
    (randomInputs name n out z).circuit.coins = n+1 := Nat.zero_add _

theorem randomInputs_run (name : Title) (z : Word (randomPair a b (n+1)) out.n)
    (x : Env [.uint a,.uint b]) (r : BitVec (randomInputs name n out z).circuit.coins) :
    (randomInputs name n out z).circuit.run x r =
      .cons ⟨z.bits ((x.get .here).data,(x.get (.prev .here)).data,r.extractLsb' 0 (n+1))⟩ .nil := rfl

end SigabaNeo.Fixed.Unsigned

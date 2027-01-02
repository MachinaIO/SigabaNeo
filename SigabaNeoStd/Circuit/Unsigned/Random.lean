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

/-- A sampler with a zero budget has one outcome and needs no extra coins. -/
def fixed (name : Title) (out : Width) (v : BitVec out.n) : Subcircuit [] [.uint out] where
  circuit := .bind (.const (t:=.uint out) ⟨v⟩) (.ret (.cons (.wire .here) .nil))
  body := .basic _
  page := {
    name := name.name, identifier := name.valid, args := [], arity := rfl
    body := .output .s (.nat v.toNat)
    valid := rfl
    exact := by intro x r; rfl }

/-- Supply the tape pins of an explicit network, including an empty tape. -/
def fromTape (name : Title) (out : Width) :
    (n : ℕ) → Word (random n) out.n → Subcircuit [] [.uint out]
  | 0, z => fixed name out (z.bits (0 : BitVec 0))
  | k+1, z => draw name k out z

theorem fromTape_coins (name : Title) (z : Word (random n) out.n) :
    (fromTape name out n z).circuit.coins = n := by
  cases n with
  | zero => rfl
  | succ k => exact draw_coins (out:=out) name z

theorem fromTape_run (name : Title) (z : Word (random n) out.n)
    (x : Env []) (r : BitVec (fromTape name out n z).circuit.coins) :
    (fromTape name out n z).circuit.run x r =
      .cons ⟨z.bits (r.cast (fromTape_coins (out:=out) name z))⟩ .nil := by
  cases n with
  | zero =>
    rw [show r.cast (fromTape_coins (out:=out) name z) = 0 from Subsingleton.elim _ _]
    rfl
  | succ k =>
    have e := fromTape_coins (out:=out) name z
    erw [draw_run (out:=out) name z,BitVec.extractLsb'_eq_cast e.symm]

/-- Two input ports and a nonempty tape, with the output wired by the caller. -/
def fromPair (name : Title) (a b out : Width) :
    (n : ℕ) → 0 < n → Word (randomPair a b n) out.n →
      Subcircuit [.uint a,.uint b] [.uint out]
  | 0, h, _ => False.elim (Nat.not_lt_zero _ h)
  | k+1, _, z => randomInputs name k out z

theorem fromPair_coins (name : Title) (h : 0 < n) (z : Word (randomPair a b n) out.n) :
    (fromPair name a b out n h z).circuit.coins = n := by
  cases n with
  | zero => omega
  | succ k => exact randomInputs_coins (a:=a) (b:=b) (out:=out) name z

theorem fromPair_run (name : Title) (h : 0 < n) (z : Word (randomPair a b n) out.n)
    (x : Env [.uint a,.uint b]) (r : BitVec (fromPair name a b out n h z).circuit.coins) :
    (fromPair name a b out n h z).circuit.run x r =
      .cons ⟨z.bits ((x.get .here).data,(x.get (.prev .here)).data,
        r.cast (fromPair_coins (a:=a) (b:=b) (out:=out) name h z))⟩ .nil := by
  cases n with
  | zero => omega
  | succ k =>
    have e := fromPair_coins (a:=a) (b:=b) (out:=out) name h z
    erw [randomInputs_run (a:=a) (b:=b) (out:=out) name z,BitVec.extractLsb'_eq_cast e.symm]

end SigabaNeo.Fixed.Unsigned

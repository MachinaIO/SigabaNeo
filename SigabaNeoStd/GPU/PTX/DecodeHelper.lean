import SigabaNeoStd.GPU.PTX

/-! The six ABI parameters and the entry signature check. -/

namespace PtxSym

open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front

/-- Explicit unfolding equation for `Lachesis.Front.commas.go` (used with `@[local cbv_eval]`). -/
theorem commasStep {α : Type}
    (p : List Tok → Except String (α × List Tok)) (n : ℕ) (ts : List Tok) :
    commas.go p n ts = (do
      let (x, ts) ← p ts
      match n, ts with
      | n + 1, .punct ',' :: ts => do
        let (xs, r) ← commas.go p n ts
        pure (x :: xs, r)
      | _, ts => pure ([x], ts)) := by
  cases n with
  | zero => rfl
  | succ n =>
    delta commas.go
    simp only [Nat.brecOn.go, commas.go._f]
    cases h : p ts with
    | error => rfl
    | ok z =>
      rcases z with ⟨x, _ | ⟨y, l⟩⟩
      · rfl
      cases y with
      | punct c =>
        by_cases hc : c = ','
        · subst c; rfl
        · simp [Bind.bind, Except.bind, hc]
      | _ => rfl

/-- Standard ABI v1 6-parameter variable descriptor for Lachesis `KDecoded`. -/
def abiV1Param (sym : String) (i : ℕ) : Var :=
  ⟨sym ++ "_param_" ++ toString i, .param, (i + 1) * 262144, 8, 8, []⟩

/-- Standard ABI v1 6-parameter list. -/
def abiV1Vars (sym : String) : Vars :=
  ⟨[abiV1Param sym 0, abiV1Param sym 1, abiV1Param sym 2,
    abiV1Param sym 3, abiV1Param sym 4, abiV1Param sym 5]⟩

/-- Construct `validParams` from shared `lex` and `(targetsOf ts).bind topsOf`. -/
theorem validParams_of_tops {text sym ver : String} {ts : List Tok} {tops : List Top}
    (hLex : lex text = some (.word ".version" :: .word ver :: .word ".target" :: ts))
    (hTops : (targetsOf ts).bind topsOf = .ok tops)
    (hAny : tops.any (fun
      | .entry nm ps _ _ => nm == sym && ps.length == 6 && ps.all fun p =>
          p.space == "param" && p.ty == "u64" && p.vec == 1 &&
          match p.items with
          | [i] => i.dims.isEmpty && !i.ranged
          | _ => false
      | _ => false) = true) :
    validParams text sym = true := by
  simp only [validParams, Id.run, hLex, hTops]
  exact hAny

end PtxSym

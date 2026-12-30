import SigabaNeoStd.Circuit.Unsigned.Interface

namespace SigabaNeo.Fixed.Unsigned
open Paper

variable {a b : Width}

def twoResults (name : Title) (u v : Width)
    (x : Word (binary a b) u.n) (y : Word (binary a b) v.n) :
    Subcircuit [.uint a, .uint b] [.uint u, .uint v] where
  circuit := .parallel (twoInputs name u x).circuit (twoInputs name v y).circuit
  body := .parallel (twoInputs name u x).body (twoInputs name v y).body
  page := {
    name := name.name, identifier := name.valid, args := [.a,.b], arity := rfl
    body := .both (.output .x x.term) (.output .y y.term)
    valid := rfl
    exact := by
      intro env r
      match env with
      | .cons i (.cons j .nil) =>
        let args : (binary a b).Input := (i.data,j.data)
        exact Prod.ext (x.exact args) (y.exact args) }

end SigabaNeo.Fixed.Unsigned

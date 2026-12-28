import SigabaNeoStd.Graph.FixedWords

/-! These expressions must be rejected by the type checker. -/
namespace SigabaNeo.Fixed.Test
open SigabaNeo.Fixed
set_option autoImplicit false

def byte : Width := ⟨8, by decide⟩

-- Bits are not unsigned integers.
#check_failure (fun x : View [] (.bits byte) ↦ Op.add x x)

-- A one-bit word is not a condition without a view.
#check_failure (fun (b : View [] (.uint one)) (x : View [] (.uint byte)) ↦ Op.select b x x)

-- Signed and unsigned operands cannot be mixed.
#check_failure (fun (x : View [] (.uint byte)) (y : View [] (.sint byte)) ↦ Op.mul x y)

-- No implicit wrap or narrowing.
#check_failure (fun x : View [] (.uint byte) ↦ (Op.add x x : Op [] (.uint byte)))

-- No references to forward or unbound values.
#check_failure (Ref.here : Ref [] (.uint byte))

-- No data-dependent slice offsets.
#check_failure (fun (x : View [] (.bits byte)) (k : View [] (.uint byte)) ↦
  View.slice x k one)

end SigabaNeo.Fixed.Test

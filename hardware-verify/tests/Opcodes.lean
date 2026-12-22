import SigabaNeo

namespace PureTable

structure Table (Op : Type) where
  Param : Op → Type
  In : (o : Op) → Param o → Type
  Out : (o : Op) → Param o → Type
  fits : (o : Op) → Param o → Prop
  tmFamily : (o : Op) → Param o → SigabaNeo.Machine 0
  encIn : (o : Op) → (p : Param o) → In o p → List Bool
  encOutOpt : (o : Op) → (p : Param o) → Option (Out o p) → List Bool
  opId : Op → String

def spec : Table (Fin 2) where
  Param := fun _ => Unit
  In := fun _ _ => Unit
  Out := fun _ _ => Unit
  fits := fun _ _ => True
  tmFamily := fun _ _ => {
    tapes := 0, states := 1, time := 0
    machine := {
      initial := 0
      tr := fun _ _ _ _ _ =>
        .step ⟨0, fun _ => (none, 0), none, none⟩ (fun _ => none) (fun _ => 0) } }
  encIn := fun _ _ _ => []
  encOutOpt := fun _ _ v => match v with | some _ => [] | none => [true]
  opId := fun i => if i.val = 0 then "zero" else "sample"

end PureTable

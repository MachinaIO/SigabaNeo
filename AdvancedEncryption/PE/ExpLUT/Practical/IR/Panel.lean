import PE.ExpLUT.Practical.IR.OnlineCode

/-! One physical preparation with immutable factor reuse and independent per-draw statuses. -/
namespace ExpLUT.LDL

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

set_option linter.unusedSimpArgs true


def Parameters.online (p : Parameters) (u : Output) (z : Nat → Int) : Online :=
  ⟨p.rows,p.cols,p.length,u,z⟩

/-- The immutable cache is shared by all clients. Each client receives
its own buffer and has a local failure result. A failed draw must not
invalidate an otherwise usable cache for later retries. -/
def Parameters.clients (p : Parameters) (u : Output) :
    List (Nat → Int) → Program (List (Option Centers))
  | [] => .ret []
  | z::zs => seq (p.online u z).centers fun cs =>
    seq (p.clients u zs) fun rest => .ret (cs::rest)

def Parameters.panel (p : Parameters) (init : Nat → Matrix) (zs : List (Nat → Int)) :=
  seq (p.batch init) fun
    | none => .ret none
    | some u => seq (p.clients u zs) (fun cs => .ret (some cs))

theorem Parameters.replay (p : Parameters) (u : Output) (zs : List (Nat → Int)) :
    value (p.clients u zs) = zs.map fun z => value (p.online u z).centers := by
  induction zs with
  | nil => rfl
  | cons z zs ih => rw [clients,value_seq,value_seq,value,ih,List.map_cons]

theorem Parameters.reuse (p : Parameters) (init : Nat → Matrix) (zs : List (Nat → Int)) :
    value (p.panel init zs) = (value (p.batch init)).map fun u =>
      zs.map fun z => value (p.online u z).centers := by
  rw [panel,value_seq]
  cases value (p.batch init) with
  | none => rfl
  | some u => rw [value_seq,value,replay];rfl

end ExpLUT.LDL

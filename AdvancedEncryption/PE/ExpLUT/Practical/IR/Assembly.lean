import PE.ExpLUT.Practical.IR.Words

/-! Line-oriented assembly. Load all four complete stages and reject missing returns, unknown tags and trailing data. -/
namespace ExpLUTIR
set_option autoImplicit false

abbrev Rows := List (List String)

def Listing.rows : Listing → Rows
  | .ret v => [["return"] ++ v.words]
  | .bind op v body => (op.spelling :: v.words) :: body.rows

def sectionBody : Rows → Option (Listing × Rows)
  | (name :: args) :: rows => do
    let v ← argument args
    if name = "return" then return (.ret v, rows)
    let op ← operation name
    let (body, remaining) ← sectionBody rows
    return (.bind op v body, remaining)
  | _ => none

theorem Listing.read_rows (b : Listing) (tail : Rows) :
    sectionBody (b.rows ++ tail) = some (b,tail) := by
  induction b with
  | ret v =>
    simp only [rows,List.cons_append,List.nil_append,
      sectionBody,Arg.parse,Option.bind_eq_bind,Option.bind_some]
    rfl
  | bind op v body ih =>
    simp only [rows,List.cons_append,sectionBody,Arg.parse,Option.bind_eq_bind,
      Option.bind_some,keyword,↓reduceIte,operation_name,ih]
    rfl

def block (name : String) (rs : Rows) : Option (Listing × Rows) := do
  let [head] :: tail := rs | none
  guard (name = head)
  sectionBody tail

theorem Listing.read_block (l : Listing) (n : String) (rs : Rows) :
    block n ([n] :: (l.rows ++ rs)) = some (l,rs) := by
  simp [block,read_rows,guard]

def Bundle.rows (b : Bundle) : Rows :=
  ["ExpLUT", "1"] ::
  ["Setup"] :: (b.setup.rows ++
  (["KeyGen"] :: (b.keyGen.rows ++
  (["Enc"] :: (b.enc.rows ++
  (["Dec"] :: b.dec.rows))))))

def assemble : Rows → Option Bundle
  | ["ExpLUT", "1"] :: rs => do
    let (a,rs) ← block "Setup" rs
    let (b,rs) ← block "KeyGen" rs
    let (c,rs) ← block "Enc" rs
    let (d,[]) ← block "Dec" rs | none
    return ⟨a,b,c,d⟩
  | _ => none

theorem Bundle.assemble_rows (x : Bundle) : assemble x.rows = some x := by
  have dec := x.dec.read_block "Dec" []
  rw [List.append_nil] at dec
  simp only [rows,assemble,Listing.read_block,dec,Option.bind_eq_bind,Option.bind_some]
  rfl

end ExpLUTIR

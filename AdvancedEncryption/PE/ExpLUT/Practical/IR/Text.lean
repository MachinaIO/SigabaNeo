import PE.ExpLUT.Practical.IR.Lexer

/-! Round-trip all bundles through characters. A known template loads without assumptions on a parser or a generated file. -/
namespace ExpLUTIR
set_option autoImplicit false

theorem Op.word (o : Op) : Word o.spelling := by cases o <;> decide

theorem word_number (n : Nat) : Word n.repr := by
  have h := String.isNat_iff.mp (Nat.isNat_repr n)
  refine ⟨?_,?_⟩
  · intro he
    exact h.1 (by rw [← String.ofList_toList (s:=n.repr),he])
  · intro c hc
    have hh := h.2.1 _ hc
    constructor <;> intro e <;> subst c <;> revert hh <;> decide

theorem Arg.clean (a : Arg) : ∀ w ∈ a.words, Word w := by
  induction a with
  | unit => simp only [words]; decide
  | read n =>
    simp only [words,List.forall_mem_cons]
    exact ⟨by decide,word_number n,by simp⟩
  | pair a b ih jh =>
    rw [words,List.forall_mem_append,List.forall_mem_append]
    exact ⟨⟨ih,jh⟩,by decide⟩
  | fst a ih | snd a ih =>
    rw [words,List.forall_mem_append]
    exact ⟨ih,by decide⟩

theorem Clean.cons {rs : Rows} (h : Clean rs) {w : String} (hw : Word w)
    {ws : List String} (hs : ∀ x ∈ ws, Word x) : Clean ((w :: ws) :: rs) := by
  unfold Clean
  rw [List.forall_mem_cons]
  exact ⟨⟨by simp,List.forall_mem_cons.mpr ⟨hw,hs⟩⟩,h⟩

theorem Clean.append {a b : Rows} (h : Clean a) (g : Clean b) : Clean (a ++ b) :=
  List.forall_mem_append.mpr ⟨h,g⟩

theorem Clean.tag {rs : Rows} (h : Clean rs) {w : String} (hw : Word w) : Clean ([w] :: rs) :=
  h.cons hw (by simp)

theorem Listing.clean (l : Listing) : Clean l.rows := by
  induction l with
  | ret v =>
    have h : Clean [] := by simp [Clean]
    exact h.cons (w:="return") (by decide) v.clean
  | bind op v body ih =>
    exact ih.cons op.word v.clean

theorem Bundle.clean (b : Bundle) : Clean b.rows := by
  have h := b.dec.clean.tag (w:="Dec") (by decide)
  have h := (b.enc.clean.append h).tag (w:="Enc") (by decide)
  have h := (b.keyGen.clean.append h).tag (w:="KeyGen") (by decide)
  have h := (b.setup.clean.append h).tag (w:="Setup") (by decide)
  exact h.cons (w:="ExpLUT") (ws:=["1"]) (by decide) (by decide)

theorem Bundle.tokenize (b : Bundle) : tokens (emitText b) = b.rows := by
  rw [tokens,emitText,String.toList_ofList,scan_all _ b.clean]
  rfl

def parseText (x : String) := assemble (tokens x)

def readText (x : String) : Option Design := (parseText x).bind load

/-- Exact template recognition is checked after elaboration. -/
def supported (x : String) : Bool := (parseText x).any canonical

theorem supports_iff (x : String) :
    supported x ↔ parseText x = some exportProgram := by
  cases h : parseText x <;> simp [supported,h,canonical_iff]

theorem recognized {x : String} (hx : supported x) : readText x = some program := by
  rw [readText,(supports_iff _).mp hx,Option.bind_some,load_program]


theorem roundtrip (b : Bundle) : parseText (emitText b) = some b := by
  rw [parseText,b.tokenize,b.assemble_rows]

theorem program_file : readText (emitText exportProgram) = some program :=
  recognized ((supports_iff _).mpr (roundtrip _))

end ExpLUTIR

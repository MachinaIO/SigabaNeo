import PE.ExpLUT.Practical.IR.Assembly

/-! Tail-recursive lexer and round trip for rows with nonempty, whitespace-free tokens. -/
namespace ExpLUTIR
set_option autoImplicit false

def finish (w : List Char) (acc : List String) :=
  if w = [] then acc else String.ofList w.reverse :: acc

def close (row : List String) (acc : Rows) :=
  if row = [] then acc else row.reverse :: acc

def scan : List Char → List Char → List String → Rows → Rows
  | [], w, r, acc => (close (finish w r) acc).reverse
  | c :: cs, w, r, acc =>
    if c = '\n' then scan cs [] [] (close (finish w r) acc)
    else if c = ' ' then scan cs [] (finish w r) acc
    else scan cs (c :: w) r acc

def tokens (s : String) := scan s.toList [] [] []

def writeRow : List String → List Char
  | [] => []
  | w :: ws => w.toList ++ (if ws = [] then '\n' else ' ') :: writeRow ws

def emitText (x : Bundle) := String.ofList (x.rows.flatMap writeRow)

def Word (w : String) : Prop :=
  w.toList ≠ [] ∧ ∀ c ∈ w.toList, c ≠ '\n' ∧ c ≠ ' '

instance (w : String) : Decidable (Word w) := by unfold Word; infer_instance

theorem scan_word (w : List Char) (ok : ∀ c ∈ w, c ≠ '\n' ∧ c ≠ ' ')
    (tail pre : List Char) (r : List String) (acc : Rows) :
    scan (w ++ tail) pre r acc = scan tail (w.reverse ++ pre) r acc := by
  induction w generalizing pre with
  | nil => rfl
  | cons a w ih =>
    simp only [List.forall_mem_cons] at ok
    rw [List.cons_append,scan,ite_eq_right ok.1.1,ite_eq_right ok.1.2,ih ok.2]
    simp

theorem scan_row (r : List String) (hne : r ≠ []) (hw : ∀ w ∈ r, Word w)
    (tail : List Char) (pre : List String) (acc : Rows) :
    scan (writeRow r ++ tail) [] pre acc =
      scan tail [] [] ((pre.reverse ++ r) :: acc) := by
  induction r generalizing pre with
  | nil => contradiction
  | cons w ws ih =>
    simp only [List.forall_mem_cons] at hw
    have hs : finish w.toList.reverse pre = w :: pre := by
      simp [finish,hw.1.1]
    rw [writeRow,List.append_assoc,scan_word _ hw.1.2,List.append_nil,List.cons_append]
    by_cases e : ws = []
    · subst ws
      rw [ite_eq_left rfl,writeRow,List.nil_append,scan,ite_eq_left rfl,hs]
      simp [close]
    · rw [ite_eq_right e,scan,ite_eq_right (by decide),ite_eq_left rfl,hs,ih e hw.2]
      simp

def Clean (rs : Rows) : Prop :=
  ∀ r ∈ rs, r ≠ [] ∧ ∀ w ∈ r, Word w

theorem scan_all (rs : Rows) (h : Clean rs) (acc : Rows) :
    scan (rs.flatMap writeRow) [] [] acc = acc.reverse ++ rs := by
  induction rs generalizing acc with
  | nil => simp [scan,finish,close]
  | cons r rs ih =>
    have hw := h r (by simp)
    rw [List.flatMap_cons,scan_row _ hw.1 hw.2,ih (fun t ht => h t (by simp [ht]))]
    simp

end ExpLUTIR

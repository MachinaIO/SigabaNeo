import SigabaNeoStd.GPU.PTX.Decode.Normalize

/-! Verify register ranges without iterating the complete special register
table for each name in a large declaration. -/

namespace PtxSym.Normalize
open Lachesis Lachesis.Front

def names (w : String) (n : ℕ) : List String :=
  (List.range n).map fun i => w ++ toString i

def items (w : String) (n : ℕ) : List Item :=
  (names w n).map fun name => { name, ranged := true }

def regDecl (ty : String) (is : List Item) : Decl := {space := "reg", ty, items := is}

/-- A range cannot declare a special register when even its prefix is
incompatible with every reserved name. This is checked once per prefix. -/
def available (w : String) : Bool :=
  (launchedNames ++ varying.map Prod.fst).all fun a =>
    a.toList.take w.toList.length != w.toList

theorem available_ok (w : String) (n : ℕ) (hw : available w = true) :
    itemOf.check (w :: names w n) = .ok () := by
  have free (s : String) (hs : s ∈ w :: names w n) :
      s ∉ launchedNames ++ varying.map Prod.fst := by
    intro h
    have bad := List.all_eq_true.mp hw s h
    rcases List.mem_cons.mp hs with rfl|hs
    · simp at bad
    · obtain ⟨k,_,rfl⟩ := List.mem_map.mp hs
      simp only [String.toList_append,List.take_left,bne_self_eq_false] at bad
      cases bad
  have no : (w :: names w n).find? (fun s =>
      launchedNames.contains s || (varying.lookup s).isSome) = none := by
    rw [List.find?_eq_none]
    intro s hs
    have absent := free s hs
    have plain : s ∉ launchedNames := fun h => absent (List.mem_append_left _ h)
    have more : varying.lookup s = none := by
      apply List.lookup_eq_none_iff.mpr
      intro p hp
      apply bne_iff_ne.mpr
      exact fun h => absent (List.mem_append_right _ (List.mem_map.mpr ⟨p,hp,h.symm⟩))
    simp [more,plain]
  unfold itemOf.check
  rw [no]
  rfl

theorem rangeDecl {ts : List Tok} (ty w k : String) (n : ℕ) (r : List Tok)
    (head : headOf (ts ++ r) = (["reg",ty], .word w :: .punct '<' :: .word k ::
      .punct '>' :: .punct ';' :: r))
    (mk : headDecl ["reg",ty] = .ok (regDecl ty))
    (back : w.back.isDigit = false) (num : natOf k = .ok n)
    (valid : itemOf.check (w :: names w n) = .ok ()) :
    declStmt (ts ++ r) = .ok (regDecl ty (items w n),r) := by
  have nm : namesOf w k = .ok (names w n) := by
    simp only [namesOf, back,num, names, Bind.bind, Except.bind, Bool.false_eq_true,↓reduceIte]
    rfl
  have item (t : Option Lachesis.PTX.Ty) :
      itemOf true t (.word w :: .punct '<' :: .word k :: .punct '>' :: .punct ';' :: r) =
        .ok (items w n,.punct ';' :: r) := by
    rw [itemOf]
    simp [nm, valid, items, Bind.bind, Except.bind]
    rfl
  have read (t : Option Lachesis.PTX.Ty) :
      commas (itemOf true t) (.word w :: .punct '<' :: .word k :: .punct '>' :: .punct ';' :: r) =
        .ok ([items w n], .punct ';' :: r) := by
    unfold commas
    rw [commasStep, item]
    rfl
  simp [declStmt,Decl.of,head,mk,Bind.bind,Except.bind,read]
  rfl

end PtxSym.Normalize

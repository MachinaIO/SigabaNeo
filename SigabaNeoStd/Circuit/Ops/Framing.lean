import SigabaNeoStd.Circuit.Ops.Blocks
import SigabaNeoStd.Circuit.Ops.Words

/-!
# Parsing input tuples

The words `Field` reads (`SigabaNeoStd.Circuit.Ops.Blocks`): an input `x` arrives in a buffer of `D` elements of one
bit with its length (`Program.wordIn`), so the word `Field` parses is `x.take D`.

* `parseTuple_encodeTuple`: a tuple parses back;
* `parseTuple_take_encodeTuple`: a prefix of a tuple parses, if at all, into a prefix of its words;
  so a field of a tuple of the right arity read from a prefix is the field of the tuple
  (`field?_take_encodeTuple`), and on the whole tuple the field is found (`field?_encodeTuple`);
* `fieldWord`: the word a `Field` call reads from the input buffer and its length.
-/

namespace SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.Circuit

theorem frameBits_cons (b : Bool) (w : List Bool) :
    frameBits (b :: w) = true :: b :: frameBits w := rfl

@[simp] theorem frameBits_nil : frameBits [] = [false] := rfl

theorem unframe?_frameBits_append (w rest : List Bool) :
    unframe? (frameBits w ++ rest) = some (w, rest) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [frameBits_cons, List.cons_append, List.cons_append, unframe?, ih]
    rfl

/-- A prefix of a framed word followed by `rest` unframes, if at all, into the word and a prefix
of `rest`. -/
theorem unframe?_take (w rest : List Bool) (n : ℕ) {w' r' : List Bool}
    (h : unframe? ((frameBits w ++ rest).take n) = some (w', r')) :
    w' = w ∧ r' = rest.take (n - (frameBits w).length) := by
  induction w generalizing n w' r' with
  | nil =>
    rcases n with _ | n
    · simp [unframe?] at h
    · simp only [frameBits_nil, List.cons_append, List.nil_append, List.take_succ_cons,
        unframe?, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
  | cons b w ih =>
    rcases n with _ | _ | n
    · simp [unframe?] at h
    · simp [frameBits_cons, unframe?] at h
    · simp only [frameBits_cons, List.cons_append, List.take_succ_cons, unframe?,
        Option.map_eq_some_iff] at h
      obtain ⟨⟨a, c⟩, hac, he⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨rfl, rfl⟩ := ih n hac
      simp [frameBits_cons]

theorem length_frameBits_pos (w : List Bool) : 0 < (frameBits w).length := by
  simp

/-- **A prefix of a tuple parses, if at all, into a prefix of its words.** -/
theorem parseTupleF_take (fuel : ℕ) (ws : List (List Bool)) (n : ℕ) {fs : List (List Bool)}
    (h : parseTupleF fuel ((encodeTuple ws).take n) = some fs) : fs = ws.take fs.length := by
  induction ws generalizing fuel n fs with
  | nil =>
    simp only [encodeTuple_nil, List.take_nil] at h
    cases fuel <;> simp [parseTupleF] at h <;> subst h <;> rfl
  | cons w ws ih =>
    rw [encodeTuple_cons] at h
    rcases n with _ | n
    · cases fuel <;> simp [parseTupleF] at h <;> subst h <;> rfl
    · have hne : (frameBits w ++ encodeTuple ws).take (n + 1) ≠ [] := by
        cases w <;> simp [frameBits_cons]
      obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil hne
      rw [hy] at h
      rcases fuel with _ | fuel
      · simp [parseTupleF] at h
      · simp only [parseTupleF] at h
        split at h
        · rename_i r hr
          rw [← hy] at hr
          obtain ⟨rfl, hr2⟩ := unframe?_take w (encodeTuple ws) (n + 1) (w' := r.1) (r' := r.2) hr
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨fs', hfs', rfl⟩ := h
          rw [hr2] at hfs'
          have := ih fuel _ hfs'
          simp only [List.length_cons, List.take_succ_cons]
          rw [← this]
        · simp at h

theorem parseTuple_take_encodeTuple (ws : List (List Bool)) (n : ℕ) {fs : List (List Bool)}
    (h : parseTuple ((encodeTuple ws).take n) = some fs) : fs = ws.take fs.length :=
  parseTupleF_take _ ws n h

theorem length_encodeTuple_ge (ws : List (List Bool)) : ws.length ≤ (encodeTuple ws).length := by
  induction ws with
  | nil => simp
  | cons w ws ih => simp [encodeTuple_cons]; omega

theorem parseTupleF_encodeTuple (ws : List (List Bool)) (fuel : ℕ) (hf : ws.length ≤ fuel) :
    parseTupleF fuel (encodeTuple ws) = some ws := by
  induction ws generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons w ws ih =>
    rcases fuel with _ | fuel
    · simp at hf
    · rw [encodeTuple_cons]
      have hne : frameBits w ++ encodeTuple ws ≠ [] := by cases w <;> simp [frameBits_cons]
      obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil hne
      rw [hy, parseTupleF]
      rw [← hy, unframe?_frameBits_append]
      simp only [Option.map_eq_some_iff]
      exact ⟨ws, ih fuel (by simpa using hf), rfl⟩

/-- **A tuple parses back.** -/
theorem parseTuple_encodeTuple (ws : List (List Bool)) : parseTuple (encodeTuple ws) = some ws :=
  parseTupleF_encodeTuple ws _ (length_encodeTuple_ge ws)

/-- **A field read from a prefix of a tuple** of the right arity is the field of the tuple. -/
theorem field?_take_encodeTuple {n j M x D : ℕ} {ws : List (List Bool)} (hn : ws.length = n)
    {f : List Bool} (h : field? n j M x ((encodeTuple ws).take D) = some f) :
    f = ws.getD j [] ∧ j < n ∧ (if x = 1 then f.length = M else f.length ≤ M) := by
  unfold field? at h
  split at h
  · rename_i fs hfs
    have hp := parseTuple_take_encodeTuple ws D hfs
    by_cases hc : fs.length = n ∧ j < n ∧
        (if x = 1 then (fs.getD j []).length = M else (fs.getD j []).length ≤ M)
    · rw [if_pos hc] at h
      simp only [Option.some.injEq] at h
      subst h
      have : fs = ws := by rw [hp, hc.1, ← hn, List.take_length]
      subst this
      exact ⟨rfl, hc.2.1, hc.2.2⟩
    · rw [if_neg hc] at h; simp at h
  · simp at h

/-- **The field of a tuple.** -/
theorem field?_encodeTuple {n j M x : ℕ} {ws : List (List Bool)} (hn : ws.length = n) (hj : j < n)
    (hl : if x = 1 then (ws.getD j []).length = M else (ws.getD j []).length ≤ M) :
    field? n j M x (encodeTuple ws) = some (ws.getD j []) := by
  unfold field?
  rw [parseTuple_encodeTuple]
  simp only [hn, hj, hl, and_self, ite_true]

/-! ### The word in the input buffer -/

theorem ofBits_singleton (b : Bool) : ofBits [b] = b.toNat := by
  cases b <;> rfl

theorem natsToBits_chunks_one (n : ℕ) (x : List Bool) :
    natsToBits (chunks n 1 x) = (x ++ List.replicate n false).take n := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [natsToBits, chunks, List.getElem_map, List.getElem_range, List.getElem_take]
  simp only [length_natsToBits, length_chunks] at h1
  by_cases hk : k < x.length
  · have hd : (x.drop (k * 1)).take 1 = [x[k]] := by
      rw [Nat.mul_one, List.take_one, List.head?_drop, List.getElem?_eq_getElem hk]; rfl
    rw [hd, List.getElem_append_left hk]
    simp [ofBits_singleton]
  · have hd : (x.drop (k * 1)).take 1 = [] := by
      rw [Nat.mul_one, List.drop_eq_nil_of_le (by omega)]; rfl
    rw [hd, List.getElem_append_right (by omega)]
    simp [ofBits_singleton]

/-- **The word a `Field` call reads**: the input cut at `D` bits. -/
theorem fieldWord (D Wl : ℕ) (hD : D < 2 ^ Wl) (x : List Bool) :
    (natsToBits (fit D (chunks D 1 x))).take (min x.length (D * 1) % 2 ^ Wl) = x.take D := by
  rw [fit_of_length (length_chunks D 1 x), natsToBits_chunks_one, Nat.mul_one,
    Nat.mod_eq_of_lt (lt_of_le_of_lt (min_le_right _ _) hD), List.take_take]
  rcases le_total x.length D with h | h
  · rw [min_eq_left h, min_eq_left h, List.take_append_of_le_length (le_refl _), List.take_length,
      List.take_of_length_le h]
  · rw [min_eq_right h, min_self, List.take_append_of_le_length h]

/-- **The word read** after `Field` wrote a word `f` of at most `M` bits and its
length. -/
theorem paddedWordRead (M Wl : ℕ) (f : List Bool) (hf : f.length ≤ M) (hM : M < 2 ^ Wl) :
    (natsToBits (fit M (fit M (bitsToNats f)))).take (f.length % 2 ^ Wl) = f := by
  rw [fit_of_length (length_fit M _), Nat.mod_eq_of_lt (by omega)]
  simp only [fit, natsToBits, List.map_take, List.map_append, List.take_take]
  rw [min_eq_left hf, List.take_append_of_le_length (by simp [bitsToNats])]
  simp only [bitsToNats, List.map_map, List.length_map]
  rw [List.take_of_length_le (by simp)]
  conv_rhs => rw [← List.map_id f]
  congr 1
  funext b
  cases b <;> rfl

/-- The outputs of `Field` for the field found (or not). -/
def fieldOut (o : Option (List Bool)) (M Wl : ℕ) : List (List ℕ) :=
  match o with
  | some f => [fit M (bitsToNats f), [f.length % 2 ^ Wl], [1]]
  | none => [zeros M, [0], [0]]

/-- The bit of an option. -/
def okv {α : Type} (o : Option α) : ℕ := if o.isSome then 1 else 0

theorem field_meaning (L Wl n j M xf : ℕ) (w l : List ℕ) (cs : List Bool) :
    Field.meaning [L, Wl, n, j, M, xf] [w, l] cs =
      fieldOut (field? n j M xf ((natsToBits (fit L w)).take (l.headD 0))) M Wl := by
  simp only [Field, par, port, elem, fieldOut, List.getD_cons_succ, List.getD_cons_zero]
  split <;> rename_i h <;> rw [h]

theorem natsToBits_slice (w : List Bool) (o c : ℕ) :
    natsToBits (((bitsToNats w).drop o).take c) = (w.drop o).take c := by
  have h := natsToBits_bitsToNats w
  unfold natsToBits bitsToNats at h ⊢
  rw [List.map_take, List.map_drop, h]

/-- The word the `Field` calls read from the input buffer, for an input of at most `D` bits. -/
theorem fieldWord_of_take (D Wl : ℕ) (hD : D < 2 ^ Wl) (x : List Bool) (htake : x.take D = x) :
    (natsToBits (fit D (chunks D 1 x).toArray.toList)).take
      (#[min x.length (D * 1) % 2 ^ Wl].toList.headD 0) = x := by
  simp only [List.toList_toArray, List.headD_cons]
  rw [fieldWord D Wl hD x, htake]

theorem fieldOut_some {f : List Bool} {M : ℕ} (Wl : ℕ) (h : f.length = M) :
    ((fieldOut (some f) M Wl).getD 0 []).toArray = (bitsToNats f).toArray := by
  simp only [fieldOut, List.getD_cons_zero]
  rw [fit_of_length (by rw [length_bitsToNats, h])]

theorem okv_some {α : Type} (a : α) : okv (some a) = 1 := rfl

/-! ### Applying word operations to fully populated buffers -/

theorem fit_bitsToNats {n : ℕ} {bs : List Bool} (h : bs.length = n) :
    fit n (bitsToNats bs) = bitsToNats bs :=
  fit_of_length (by simpa using h)

theorem bitsToNats_append (xs ys : List Bool) :
    bitsToNats xs ++ bitsToNats ys = bitsToNats (xs ++ ys) := by
  simp [bitsToNats]

theorem unchunk_append (w : ℕ) (a b : List ℕ) : unchunk w (a ++ b) = unchunk w a ++ unchunk w b :=
  List.flatMap_append

theorem mask_meaning_one (n : ℕ) (x : List ℕ) (cs : List Bool) :
    Mask.meaning [n, 1] [[1], x] cs = [(fit n x).map (· % 2 ^ 1)] := rfl

theorem map_mod_two_bits (w : List Bool) :
    (bitsToNats w).map (· % 2 ^ 1) = bitsToNats w := by
  simp only [bitsToNats, List.map_map]
  congr 1; funext b; cases b <;> rfl

theorem meaning_Unpack {K : ℕ} (cs : List Bool) (n : ℕ) (xs : List ℕ) (h : xs.length = n) :
    Unpack.meaning [n, K] [xs] cs = [bitsToNats (unchunk K xs)] := by
  rw [show Unpack.meaning [n, K] [xs] cs = [fit (n * K) (bitsToNats (unchunk K xs))] from rfl,
    fit_of_length (by simp [h])]

theorem meaning_Frame (cs : List Bool) (n : ℕ) (w : List Bool) (h : w.length = n) :
    Frame.meaning [n] [bitsToNats w] cs = [bitsToNats (frameBits w)] := by
  rw [show Frame.meaning [n] [bitsToNats w] cs = [bitsToNats (frameBits (natsToBits (fit n (bitsToNats w))))]
    from rfl, fit_of_length (by simp [h]), natsToBits_bitsToNats]

end SigabaNeo.Circuit.Ops

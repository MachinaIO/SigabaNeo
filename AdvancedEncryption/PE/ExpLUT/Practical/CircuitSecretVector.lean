import PE.ExpLUT.Practical.CircuitSecretDraw

open AdvancedEncryption.ExpLUT.Practical


/-! Decode the physical two-bit tags to the first gather in finite encryption.
The decoder is postprocessing. The stage itself emits the tags. -/
namespace ExpLUTSaved.Secret
open SigabaNeo Cslib Cslib.Probability CoinLoader.Gates
noncomputable section

def untag : List Bool → Option ℕ
  | [false,false] => some 0
  | [false,true] => some 1
  | [true,false] => some 2
  | _ => none

private theorem untag_bounded (c : List Bool) (j : ℕ) :
    untag (tag (bounded3 c j)) = bounded3 c j := by
  cases h : bounded3 c j with
  | none => rfl
  | some v =>
    obtain ⟨_,i,_,_,hi,_⟩ := List.findSome?_eq_some_iff.mp h
    unfold attempt at hi
    dsimp only at hi
    split at hi
    · contradiction
    · have hv : v < 3 := (Option.some.inj hi) ▸ Nat.mod_lt _ (by decide)
      interval_cases v <;> rfl

theorem read_output (c : List Bool) {n : ℕ} (i : Fin n) :
    untag (FinitePE.slot (output c (List.range n)) (i.val*2) 2) =
      bounded3 c (i.val*8192) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le i.isLt
  have h : List.range n = List.range i.val ++ i.val :: (List.range k).map
      (fun j => i.val+1+j) := by
    calc
      _ = List.range (i.val+1+k) := congrArg List.range hk
      _ = _ := by rw [List.range_add, List.range_succ, List.append_assoc]; rfl
  rw [h]
  have hl : (output c (List.range i.val)).length = i.val*2 := by
    rw [output_length, List.length_range]
  have ht : (tag (bounded3 c (i.val*8192))).length = 2 := by
    cases bounded3 c (i.val*8192) <;> rfl
  unfold FinitePE.slot output
  unfold output at hl
  rw [List.flatMap_append, List.flatMap_cons, List.drop_left' hl, List.take_left' ht, untag_bounded]

def gather {α : Type} {n : ℕ} (x : Fin n → Option α) : Option (Fin n → α) :=
  if h : ∀ i, (x i).isSome then some fun i => (x i).get (h i) else none

def secret (n Q : ℕ) (c : List Bool) : Option (Fin n → ZMod Q) :=
  gather fun i => do
    let u ← bounded3 c (i.val*8192)
    return (u : ZMod Q) - 1

def decode (n Q : ℕ) (o : List Bool) : Option (Fin n → ZMod Q) :=
  gather fun i => do
    let u ← untag (FinitePE.slot o (i.val*2) 2)
    return (u : ZMod Q) - 1

theorem decode_output (n Q : ℕ) (c : List Bool) :
    decode n Q (output c (List.range n)) = secret n Q c := by
  unfold decode secret
  congr 1
  funext i
  rw [read_output]

private theorem stable (c t : List Bool) (start : ℕ) (h : start + 8192 ≤ c.length) :
    bounded3 (c ++ t) start = bounded3 c start := by
  have aux (is : List ℕ) (hi : ∀ i ∈ is, i < 128) :
      is.findSome? (attempt (c ++ t) start) = is.findSome? (attempt c start) := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      have hv := hi i (by simp)
      have he : attempt (c ++ t) start i = attempt c start i := by
        unfold attempt FinitePE.slot
        rw [List.drop_append_of_le_length (by omega),
          List.take_append_of_le_length (by rw [List.length_drop]; omega)]
      rw [List.findSome?_cons, List.findSome?_cons, he, ih (fun j hj => hi j (by simp [hj]))]
  exact aux _ fun _ hi => List.mem_range.mp hi

theorem secret_suffix (n Q : ℕ) (c t : List Bool) (h : c.length = n*8192) :
    secret n Q (c ++ t) = secret n Q c := by
  unfold secret
  congr 1
  funext i
  rw [stable c t _ (by omega)]

theorem law (n Q extra : ℕ) :
    ((program (circuit n extra)).compile.run []).map (decode n Q) =
      (BitString.uniformList (n*8192)).map (secret n Q) := by
  rw [CoinLoader.Program.run _ _ le_rfl]
  change ((BitString.uniformList (n*8192+extra)).map
    (fun c => output c (List.range n))).map _ = _
  rw [PMF.map_comp]
  simp only [Function.comp_def, decode_output]
  rw [← BitString.uniformList_take (show n*8192 ≤ n*8192+extra by omega), PMF.map_comp]
  apply PMF.map_congr_on_support
  intro c hc
  have hl := BitString.length_of_mem_support_uniformList hc
  simpa only [List.take_append_drop, Function.comp_apply] using
    secret_suffix n Q (c.take (n*8192)) (c.drop (n*8192)) (by rw [List.length_take]; omega)

def execBound (n extra : ℕ) := n*33030 * (2*(n*8192+extra+3)+1)+1
def states (n extra : ℕ) := 2*(n*8192+extra+1) + execBound n extra * 2
def budget (n extra : ℕ) :=
  let k := states n extra
  n*8192+extra + (n*8192+extra + 2 + execBound n extra) + 6*k*3*(8 + Nat.size k)

theorem charge (n extra : ℕ) : (program (circuit n extra)).compile.cost ≤ budget n extra := by
  let C := circuit n extra
  have hb : bound C = execBound n extra := by rw [bound, gate_count]; rfl
  have ht := (resources C).1
  have hs := (resources C).2.1
  rw [hb] at ht hs
  have he : (program C).compile.states ≤ states n extra := hs
  apply Nat.add_le_add ht
  rw [Machine.descLen, pow_zero, mul_one]
  change 6 * (program C).compile.states * 3^1 * Machine.entryBits 1 _ 0 ≤
    6 * states n extra * 3 * (8 + Nat.size (states n extra))
  rw [pow_one]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he))
    (Nat.add_le_add_left (Nat.size_le_size he) 8)

end
end ExpLUTSaved.Secret

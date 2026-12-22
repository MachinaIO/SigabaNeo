import PE.ExpLUT.Practical.CircuitCDTAttempt

open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Noise
open Net CDT CoinLoader.Gates SigabaNeo
noncomputable section
set_option maxHeartbeats 1000000

structure Config where
  sigma : ℚ
  factors : Factors
  limit : Option ℕ

variable (B : Config)
def params : CDT.Params := ⟨0, ⌊B.sigma * U⌋₊, B.factors⟩
def size := bits (params B)
def offset (start j : ℕ) := start+j*db

/-- The even label 2o+2 represents -o. The odd label 2o+3 represents o+1.
A single unsigned comparison therefore implements the absolute cutoff. -/
def cut (l : Option ℕ) (k : ℕ) :=
  match l with
  | none => k
  | some a => if 2*a+2 < k then 0 else k

def filter (l : Option ℕ) (z : ℤ) :=
  if l.any (fun a => decide (a < z.natAbs)) then none else some z

theorem decode_cut (l : Option ℕ) (k : ℕ) (hk : k ≠ 1) :
    CDT.decode (params B) (cut l k) = (CDT.decode (params B) k).bind (filter l) := by
  have e : base (params B) = 0 := by simp [base,params]
  cases l with
  | none => rw [cut]; cases CDT.decode (params B) k <;> simp [filter]
  | some a =>
    by_cases hz : k = 0
    · subst k; simp [cut,CDT.decode]
    by_cases hp : k % 2 = 0
    · have hv : (coord (params B) k (k/2-1)).natAbs = k/2-1 := by simp [coord,e,hp]
      simp only [cut,CDT.decode,ite_eq_right hz,Option.bind_some,filter,Option.any_some,hv,
        decide_eq_true_eq]
      split <;> rename_i h
      · rw [ite_eq_left (show (0:ℕ) = 0 by rfl)]
        simp [show a < k/2-1 by omega]
      · simp [show ¬ a < k/2-1 by omega]
    · have hv : (coord (params B) k (k/2-1)).natAbs = 1+(k/2-1) := by
        rw [coord,ite_eq_right hp,e,zero_add]
        exact_mod_cast Int.natAbs_natCast (1+(k/2-1))
      simp only [cut,CDT.decode,ite_eq_right hz,Option.bind_some,filter,Option.any_some,hv,
        decide_eq_true_eq]
      split <;> rename_i h
      · simp [show a < 1+(k/2-1) by omega]
      · simp [show ¬ a < 1+(k/2-1) by omega]

variable {S : Type} {G : Ctx S} {f : S → ℕ} {n : ℕ}
def cutCost (n : ℕ) := n*4+n*3

theorem cut_net (l : Option ℕ) (kf : Word G f) (hf : Fits f n) :
    ∃ H, Plan G H (cutCost n) ∧ Word H (fun t => cut l (f t)) := by
  cases l with
  | none => exact ⟨_,Plan.nil.weaken (Nat.zero_le _),kf⟩
  | some a =>
    by_cases h : 2*a+2 < 2^n
    · obtain ⟨_,p,x⟩ := less (wc (2*a+2)) kf (fun _ => h) hf
      obtain ⟨_,r,y⟩ := mux x (wc 0) (kf.up p) (fun _ => by positivity) hf
      refine ⟨_,p.seq r,?_⟩
      convert y using 1
      funext t
      rw [cut]
      split
      · rename_i e; symm; apply ite_eq_left; exact decide_eq_true e
      · rename_i e; symm; apply ite_eq_right; exact fun j => e (of_decide_eq_true j)
    · refine ⟨_,Plan.nil.weaken (Nat.zero_le _),?_⟩
      convert kf using 1
      funext t
      rw [cut]
      exact ite_eq_right (fun e => h (e.trans (hf t)))

def code (c : List Bool) (i : ℕ) :=
  if B.sigma = 0 then 2 else if 0 < total (params B) then
    cut B.limit (batch (params B) 128 i c) else 0

def value (c : List Bool) (i : ℕ) :=
  if B.sigma = 0 then some (0 : ℤ) else
    (gaussian (params B) c i).bind (filter B.limit)

theorem batch_ne (A : CDT.Params) (r i : ℕ) (c : List Bool) : batch A r i c ≠ 1 := by
  have aux (u v w : ℕ) : raw A u v w ≠ 1 := by
    unfold raw
    dsimp only
    split
    · unfold label; split <;> omega
    · decide
  induction r generalizing i with
  | zero => rw [batch]; decide
  | succ r ih =>
    rw [batch]
    split
    · exact aux _ _ _
    · exact ih _

theorem code_eq (c : List Bool) (i : ℕ) (hi : B.sigma ≠ 0 → i+db ≤ c.length) :
    CDT.decode (params B) (code B c i) = value B c i := by
  unfold code value
  split
  · simp [CDT.decode,coord,base,params]
  · rename_i h
    rw [gaussian]
    split
    · rw [decode_cut _ _ _ (batch_ne _ _ _ _),batch_eq _ _ _ _ (hi h)]
      rfl
    · rfl

theorem code_lt (c : List Bool) (i : ℕ) : code B c i < 2^size B := by
  have h : 2 < 2^size B :=
    lt_of_lt_of_le (by decide : 2 < 2^2) (Nat.pow_le_pow_right (by decide)
      (by unfold size bits; omega))
  have e : ∀ k, cut B.limit k ≤ k := by
    intro k
    cases B.limit <;> simp [cut]
    split <;> omega
  unfold code
  split
  · exact h
  split
  · exact (e _).trans_lt (batch_lt _ _ _ _)
  · positivity

def unitCost := if B.sigma = 0 then 0 else batchCost (params B) 128 + cutCost (size B)

theorem code_net {m : ℕ} {D : Ctx (Tape m)} (h : src m ⊆ D)
    (i : ℕ) (hi : B.sigma ≠ 0 → i+db ≤ m) :
    ∃ H, Plan D H (unitCost B) ∧ Word H (fun t => code B t.val i) := by
  by_cases hz : B.sigma = 0
  · simp only [code,ite_eq_left hz]
    exact ⟨_,Plan.nil.weaken (Nat.zero_le _), wc 2⟩
  by_cases hv : 0 < total (params B)
  · obtain ⟨_,p,x⟩ := batch_net (params B) h 128 i (hi hz)
    obtain ⟨_,r,z⟩ := cut_net B.limit x (n := size B) (fun t => batch_lt _ _ _ _)
    simp only [code,ite_eq_right hz,ite_eq_left hv,unitCost]
    exact ⟨_,p.seq r,z⟩
  · simp only [code,ite_eq_right hz,ite_eq_right hv]
    exact ⟨_,Plan.nil.weaken (Nat.zero_le _), wc 0⟩


def Packed (f : S → ℕ) (n : ℕ) : List (Sig S) :=
  (List.range n).reverse.map fun j t => (f t).testBit j

theorem packed_eq (x : S → ℕ) (n : ℕ) (t : S) :
    (Packed x n).map (fun a => a t) = msb n (x t) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have eq : List.range (n+1) = 0 :: (List.range n).map (fun j => 1+j) := by
      rw [Nat.add_comm,List.range_add]
      rfl
    have h := ih (fun u => x u / 2)
    simp only [Packed,eq,List.reverse_cons,← List.map_reverse,List.map_append,List.map_map,
      Function.comp_def,msb,Nat.testBit_zero,Nat.add_comm 1,Nat.testBit_succ,
      List.map_cons,List.map_nil] at h ⊢
    rw [h]

def row (c : List Bool) (start : ℕ) (is : List ℕ) :=
  is.flatMap fun j => msb (size B) (code B c (offset start j))

theorem row_length (c : List Bool) (start : ℕ) (is : List ℕ) :
    (row B c start is).length = is.length * size B := by
  simp only [row,List.length_flatMap,length_msb,List.map_const',List.sum_replicate_nat]

def Valid (m start count : ℕ) : Prop := B.sigma ≠ 0 → start + count*db ≤ m

theorem rows_net {m : ℕ} {D : Ctx (Tape m)} (h : src m ⊆ D) (start : ℕ)
    (is : List ℕ) (hv : ∀ j ∈ is, B.sigma ≠ 0 → offset start j + db ≤ m) :
    ∃ H, Plan D H (is.length*unitCost B) ∧ ∀ j ∈ is,
      Word H (fun t => code B t.val (offset start j)) := by
  induction is generalizing D with
  | nil => exact ⟨_,Plan.nil.weaken (by simp), by simp⟩
  | cons j is ih =>
    obtain ⟨_,p,x⟩ := code_net B h _ (hv j (by simp))
    obtain ⟨_,q,y⟩ := ih (h.trans p.sub) (fun i hi => hv i (by simp [hi]))
    refine ⟨_,(p.seq q).weaken (by rw [List.length_cons,Nat.succ_mul]; omega),?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|e
    · exact x.up q
    · exact y i e

def success (c : List Bool) (start : ℕ) (is : List ℕ) :=
  is.all fun i => decide (0 < code B c (offset start i))

theorem success_iff (c : List Bool) (start count : ℕ) (hv : Valid B c.length start count) :
    success B c start (List.range count) = true ↔
      ∀ j < count, value B c (offset start j) ≠ none := by
  rw [success,List.all_eq_true]
  simp only [List.mem_range,decide_eq_true_eq]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  have e : B.sigma ≠ 0 → offset start j + db ≤ c.length := by
    intro hz
    have hh := hv hz
    unfold offset db at *
    omega
  rw [←code_eq B c _ e,ne_eq,decode_zero]
  omega

theorem success_net {m : ℕ} {D : Ctx (Tape m)} (start : ℕ)
    (is : List ℕ) (h : ∀ j ∈ is, Word D (fun t => code B t.val (offset start j))) :
    ∃ H, Plan D H (is.length*(size B*4+1)) ∧ Known H (fun t => success B t.val start is) := by
  induction is with
  | nil => exact ⟨_,Plan.nil.weaken (Nat.zero_le _),kc true⟩
  | cons j is ih =>
    obtain ⟨_,p,x⟩ := ih (fun i hi => h i (by simp [hi]))
    obtain ⟨_,q,y⟩ := less (wc 0) ((h j (by simp)).up p) (n := size B)
      (fun _ => by positivity) (fun t => code_lt _ _ _)
    obtain ⟨_,r,z⟩ := gate y (x.up q) (· && ·)
    refine ⟨_,((p.seq q).seq r).weaken (by rw [List.length_cons,Nat.succ_mul]; omega),?_⟩
    simp only [success,List.all_cons]
    exact z

def work (count : ℕ) := count * unitCost B + count*(size B*4+1)
def output (c : List Bool) (start count : ℕ) :=
  success B c start (List.range count) :: row B c start (List.range count)

def stage (m start count : ℕ) : Stage where
  inputBound := 0
  coinCount := m
  outputBound := count * size B + 1
  eval _ c := output B c start count
  bounded _ c := by rw [output,List.length_cons,row_length,List.length_range]

def charge (m count : ℕ) := area m (work B count) (count * size B + 1)

theorem compile_rows (m start count : ℕ) (hv : Valid B m start count) :
    ∃ C : Circuit (stage B m start count),
      C.cells = m+work B count+1 ∧ C.gates.length ≤ work B count*3 + (count*size B+1) ∧
      (program C).compile.cost ≤ charge B m count := by
  have hi (j : ℕ) (hj : j ∈ List.range count) (hz : B.sigma ≠ 0) : offset start j + db ≤ m := by
    rw [List.mem_range] at hj
    have hh := hv hz
    unfold offset db at *
    omega
  obtain ⟨H,p,h⟩ := rows_net B Set.Subset.rfl start _ hi
  let os : List (Sig (Tape m)) := (List.range count).flatMap fun j =>
    Packed (fun t => code B t.val (offset start j)) (size B)
  have known : ∀ a ∈ os, Known H a := by
    intro a ha
    obtain ⟨j,hj,hx⟩ := List.mem_flatMap.mp ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact h j hj i
  have spec (t : Tape m) : os.map (fun a => a t) = row B t.val start (List.range count) := by
    simp only [os,List.map_flatMap,packed_eq,row]
  have len : os.length = count * size B := by
    simp only [os,Packed,List.length_flatMap,List.length_map,List.length_reverse,
      List.length_range,List.map_const',List.sum_replicate_nat]
  obtain ⟨J,r,z⟩ := success_net B start _ h
  rw [List.length_range] at p r
  let bitsOut := (fun t : Tape m => success B t.val start (List.range count)) :: os
  have ko : ∀ a ∈ bitsOut, Known J a := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl|e
    · exact z
    · exact (known a e).up r
  have eq : bitsOut.length = count*size B+1 := by simp [bitsOut,len]
  have res := Net.compile (s := stage B m start count) rfl (p.seq r) bitsOut ko
    (fun t => congrArg (List.cons (success B t.val start (List.range count))) (spec t))
  obtain ⟨C,hc,hg,ha⟩ := res
  refine ⟨C,hc,hg.trans (Nat.le_of_eq (congrArg (work B count*3+·) eq)),?_⟩
  exact ha.trans (Nat.le_of_eq (congrArg (area m (work B count)) eq))

def extract (o : List Bool) (j : ℕ) :=
  CDT.decode (params B) (Net.read (j*size B) (size B) o)

theorem extract_row (c : List Bool) (start count j : ℕ) (hj : j < count)
    (hv : Valid B c.length start count) :
    extract B (row B c start (List.range count)) j = value B c (offset start j) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hj
  have h : List.range count = List.range j ++ j :: (List.range k).map (fun a => j+1+a) := by
    rw [hk,List.range_add,List.range_succ,List.append_assoc]; rfl
  rw [h]
  have hl : (row B c start (List.range j)).length = j*size B := by
    rw [row_length,List.length_range]
  unfold row at hl
  unfold extract Net.read FinitePE.slot row
  rw [List.flatMap_append,List.flatMap_cons,List.drop_left' hl,List.take_left' (length_msb _ _),
    value_msb _ _ (code_lt B c _)]
  apply code_eq
  intro hz
  have hh := hv hz
  unfold offset db at *
  omega

def noisePoly (n modulus : ℕ) (c : List Bool) (start : ℕ) : Option (Fin n → ZMod modulus) :=
  if B.sigma = 0 then some 0 else
    Secret.gather fun j => do
      let z ← gaussian (params B) c (offset start j.val)
      if B.limit.any (fun a => decide (a < z.natAbs)) then none else some (z : ZMod modulus)

def unpack (n modulus first : ℕ) (o : List Bool) : Option (Fin n → ZMod modulus) :=
  Secret.gather fun j => (extract B o (first+j.val)).map (Int.cast (R := ZMod modulus))

theorem unpack_eq (c : List Bool) (start count first n modulus : ℕ) (hn : first+n ≤ count)
    (hv : Valid B c.length start count) :
    unpack B n modulus first (row B c start (List.range count)) =
      noisePoly B n modulus c (start+first*db) := by
  have e (j : Fin n) :
      extract B (row B c start (List.range count)) (first+j.val) =
        value B c (offset (start+first*db) j.val) := by
    rw [extract_row B c start count _ (by omega) hv]
    simp only [offset,Nat.add_mul,Nat.add_assoc]
  unfold unpack noisePoly
  split
  · rename_i hz
    simp only [e,value,ite_eq_left hz,Option.map_some,Int.cast_zero]
    simp [Secret.gather]
    rfl
  · rename_i hz
    congr 1
    funext j
    rw [e,value,ite_eq_right hz]
    cases gaussian (params B) c (offset (start+first*db) j.val) with
    | none => rfl
    | some z =>
      simp only [bind,Option.bind,filter]
      split <;> rfl
end
end ExpLUTSaved.Noise


namespace ExpLUTSaved.Noise
open Net CDT CoinLoader.Gates SigabaNeo Cslib Cslib.Probability
noncomputable section

variable (B : Config) (m start count : ℕ)
def Implements (C : Circuit (stage B m start count)) : Prop :=
  C.cells = m+work B count+1 ∧
  C.gates.length ≤ work B count*3 + (count*size B+1) ∧
  (program C).compile.cost ≤ charge B m count ∧
  (program C).compile.run [] =
    (BitString.uniformList m).map (fun c => output B c start count) ∧
  (∀ c pad : List Bool, c.length = m → pad.length = m+2+(program C).time →
    FiniteTM.replay (program C).compile [] (c++pad) = pure (true,output B c start count)) ∧
  (∀ c : List Bool, c.length = m →
    ((output B c start count).head? = some true ↔
      ∀ j < count, value B c (offset start j) ≠ none) ∧
    ∀ first n modulus : ℕ, first+n ≤ count →
      unpack B n modulus first (output B c start count).tail =
        noisePoly B n modulus c (start+first*db))

theorem exists_impl (hv : Valid B m start count) :
    ∃ C, Implements B m start count C := by
  obtain ⟨C,ce,ge,co⟩ := compile_rows B m start count hv
  refine ⟨C,ce,ge,co,(program C).run [] le_rfl,fun c pad hc hp =>
    (program C).fixed [] c pad le_rfl hc hp,?_⟩
  intro c hc
  have hv' : Valid B c.length start count := hc.symm ▸ hv
  refine ⟨?_,fun first n modulus hn => unpack_eq _ _ _ _ _ _ _ hn hv'⟩
  simpa only [output,List.head?_cons,Option.some.injEq] using success_iff B c start count hv'

theorem poly_law {C : Circuit (stage B m start count)} (ok : Implements B m start count C)
    (first n modulus : ℕ) (hn : first+n ≤ count) :
    ((program C).compile.run []).map (fun o => unpack B n modulus first o.tail) =
      (BitString.uniformList m).map (fun c => noisePoly B n modulus c (start+first*db)) := by
  rw [ok.2.2.2.1, PMF.map_comp]
  apply PMF.map_congr_on_support
  intro c hc
  exact (ok.2.2.2.2.2 c (BitString.length_of_mem_support_uniformList hc)).2 first n modulus hn

end
end ExpLUTSaved.Noise

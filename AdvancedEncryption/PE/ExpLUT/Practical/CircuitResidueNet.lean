import PE.ExpLUT.Practical.CircuitNoiseGates

open AdvancedEncryption.ExpLUT.Practical

/-! Fixed-width modular reduction and the 128-word bounded sampler used by
RNS setup. Zero and oversized moduli reject every word. -/
namespace ExpLUTSaved.Residue
open Net CoinLoader.Gates
noncomputable section
set_option maxHeartbeats 1200000

def radix : ℕ := 2^64
variable {S : Type} {G : Ctx S} {f : S → ℕ} {n m : ℕ}

def modStep := 65*5 + 66*5 + 65*4 + 65*3
theorem reduce (d : ℕ) (hd : 0 < d) (hu : d ≤ radix)
    (kf : Word G f) (hf : Fits f n) :
    ∃ H, Plan G H (n*modStep) ∧ Word H (fun t => f t % d) := by
  unfold radix at hu
  induction n generalizing f with
  | zero =>
    rw [zero_mul]
    refine ⟨_,.nil,?_⟩
    convert wc 0 using 1
    funext t
    have h := hf t
    rw [pow_zero] at h
    rw [show f t = 0 by omega,Nat.zero_mod]
  | succ n ih =>
    have he : Fits (fun t => f t / 2^1) n := by
      intro t
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2^1)]
      simpa [pow_succ] using hf t
    obtain ⟨_,p,x⟩ := ih (kf.shr 1) he
    have bit : Word G (fun t => f t%2) := kf.low 1
    let r := fun t => 2^1 * (f t / 2^1 % d) + f t%2
    have hr (t : S) : r t < 2*d := by
      have := Nat.mod_lt (f t/2) hd
      unfold r
      rw [pow_one]
      omega
    have h : Fits r 65 := fun t => by have := hr t; omega
    obtain ⟨_,q,y⟩ := Net.add (x.shl 1) (bit.up p) h
    have hs : Fits (fun t => r t + (2^65-d)) 66 := fun t => by
      have := h t
      dsimp
      omega
    obtain ⟨_,u,z⟩ := Net.add y (wc _) hs
    obtain ⟨_,v,e⟩ := less (y.up u) (wc d) h (fun _ => by omega)
    obtain ⟨_,w,o⟩ := mux e (y.up (u.seq v)) ((z.low 65).up v) h
      (fun t => Nat.mod_lt _ (by decide))
    refine ⟨_,((((p.seq q).seq u).seq v).seq w).weaken (by rw [Nat.succ_mul]; unfold modStep; omega),?_⟩
    convert o using 1
    funext t
    have eh : r t % d = f t % d := by
      unfold r
      rw [pow_one,Nat.add_mod,Nat.mul_mod_mod,← Nat.add_mod,Nat.div_add_mod]
    rw [← eh]
    by_cases hl : r t < d
    · rw [Nat.mod_eq_of_lt hl]
      symm; apply ite_eq_left; exact decide_eq_true hl
    · have h' : (r t+(2^65-d)) % 2^65 = r t - d := by
        rw [show r t+(2^65-d) = (r t-d)+2^65 by omega,Nat.add_mod_right,
          Nat.mod_eq_of_lt (by have := h t; omega)]
      rw [Nat.mod_eq_sub_mod (by omega : r t ≥ d),Nat.mod_eq_of_lt (by have := hr t; omega),←h']
      symm; apply ite_eq_right; exact fun h => hl (of_decide_eq_true h)

def ub := 128*64
def trial (c : List Bool) (start d j : ℕ) :=
  let a := Net.read (start+64*j) 64 c
  if a < radix%d then none else some (a%d)
def bounded (c : List Bool) (start d : ℕ) :=
  (List.range 128).findSome? (trial c start d)
def tag : Option ℕ → ℕ
  | none => 0
  | some a => a+1
def untag (v : ℕ) := if v = 0 then none else some (v-1)
theorem untag_tag (o : Option ℕ) : untag (tag o) = o := by cases o <;> simp [untag,tag]

def trialCost := 64*modStep + 65*5 + 65*4 + 65*3

theorem trials_net {D : Ctx (Tape m)} (h : src m ⊆ D) (start d : ℕ) (is : List ℕ)
    (hi : ∀ j ∈ is, start+64*j+64 ≤ m) :
    ∃ H, Plan D H (is.length*trialCost) ∧
      Word H (fun t => tag (is.findSome? (trial t.val start d))) ∧
      Fits (fun t : Tape m => tag (is.findSome? (trial t.val start d))) 65 := by
  induction is generalizing D with
  | nil => exact ⟨_,Plan.nil.weaken (Nat.zero_le _),wc 0,fun _ => by change 0 < 2^65; decide⟩
  | cons j is ih =>
    have hj := hi j (by simp)
    let a := fun t : Tape m => Net.read (start+64*j) 64 t.val
    have ha : Fits a 64 := fun t => read_lt _ _ _ (by rw [t.property]; exact hj)
    have ka : Word D a := fun i => (read_word _ _ hj i).inc h
    obtain ⟨H,p,k,hk⟩ := ih h (fun i he => hi i (by simp [he]))
    by_cases hd : 0 < d ∧ d ≤ radix
    · obtain ⟨_,q,x⟩ := reduce d hd.1 hd.2 (ka.up p) ha
      have hv : Fits (fun t => a t%d+1) 65 := fun t => by
        have := ha t
        have := Nat.mod_le (a t) d
        dsimp
        omega
      obtain ⟨_,u,y⟩ := Net.add x (wc 1) hv
      obtain ⟨_,v,z⟩ := less (ka.up ((p.seq q).seq u)) (wc (radix%d))
        (ha.pad (by decide : 64 ≤ 65)) (fun _ => by
          have := Nat.mod_le radix d
          unfold radix at *
          omega)
      obtain ⟨_,w,word⟩ := mux z (k.up ((q.seq u).seq v)) (y.up v) hk hv
      have eq : (fun t : Tape m => tag ((j::is).findSome? (trial t.val start d))) =
          fun t => if decide (a t < radix%d) then tag (is.findSome? (trial t.val start d))
            else a t%d+1 := by
        funext t
        rw [List.findSome?_cons]
        by_cases e : a t < radix%d
        · have ht : trial t.val start d j = none := ite_eq_left e
          rw [ht,decide_eq_true e]; rfl
        · have ht : trial t.val start d j = some (a t%d) := ite_eq_right e
          rw [ht,decide_eq_false e]; rfl
      rw [eq]
      refine ⟨_,((((p.seq q).seq u).seq v).seq w).weaken (by
        rw [List.length_cons,Nat.succ_mul is.length]; unfold trialCost; omega),word,?_⟩
      intro t
      dsimp only
      split
      · exact hk t
      · exact hv t
    · have he : radix % d = radix := by
        by_cases hz : d = 0
        · rw [hz,Nat.mod_zero]
        · exact Nat.mod_eq_of_lt (by omega)
      have eq (t : Tape m) : trial t.val start d j = none := by
        unfold trial
        rw [he]
        exact ite_eq_left (ha t)
      simp only [List.findSome?_cons,eq]
      exact ⟨_,p.weaken (by rw [List.length_cons,Nat.succ_mul]; omega),k,hk⟩


/-! Emit a vector of independently addressed fixed-width words, with shared
source access. Each element may have different compiler constants. -/
variable (F : List Bool → ℕ → ℕ)
def vec (width : ℕ) (c : List Bool) (is : List ℕ) :=
  is.flatMap fun j => CDT.msb width (F c j)
theorem vec_length (width : ℕ) (c : List Bool) (is : List ℕ) :
    (vec F width c is).length = is.length * width := by
  simp only [vec,List.length_flatMap,CDT.length_msb,List.map_const',List.sum_replicate_nat]

def stage (m count width : ℕ) : Stage where
  inputBound := 0
  coinCount := m
  outputBound := count*width
  eval _ c := vec F width c (List.range count)
  bounded _ c := by rw [vec_length,List.length_range]

theorem vec_compile (m count width d : ℕ)
    (one : ∀ j < count, ∀ D : Ctx (Tape m), src m ⊆ D →
      ∃ H, Plan D H d ∧ Word H (fun t => F t.val j)) :
    ∃ C : Circuit (stage F m count width),
      C.cells = m+count*d+1 ∧ C.gates.length ≤ count*d*3 + count*width ∧
      (program C).compile.cost ≤ area m (count*d) (count*width) := by
  have many (is : List ℕ) (hi : ∀ j ∈ is, j < count) :
      ∃ H, Plan (src m) H (is.length*d) ∧ ∀ j ∈ is, Word H (fun t => F t.val j) := by
    induction is with
    | nil => exact ⟨_, Plan.nil.weaken (Nat.zero_le _), by simp⟩
    | cons j is ih =>
      obtain ⟨_,p,x⟩ := ih (fun i he => hi i (by simp [he]))
      obtain ⟨_,q,y⟩ := one j (hi j (by simp)) _ p.sub
      rw [List.length_cons,Nat.succ_mul]
      refine ⟨_,p.seq q,?_⟩
      intro i he
      rcases List.mem_cons.mp he with rfl|e
      · exact y
      · exact (x _ e).up q
  obtain ⟨H,p,x⟩ := many (List.range count) (fun _ h => List.mem_range.mp h)
  rw [List.length_range] at p
  let os : List (Sig (Tape m)) := (List.range count).flatMap fun i =>
    Noise.Packed (fun t => F t.val i) width
  have known : ∀ a ∈ os, Known H a := by
    intro a ha
    obtain ⟨j,hj,hx⟩ := List.mem_flatMap.mp ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact x j hj i
  have spec (t : Tape m) : os.map (fun a => a t) = vec F width t.val (List.range count) := by
    simp only [os,List.map_flatMap,Noise.packed_eq,vec]
  have eq : os.length = count * width := by
    simp only [os,Noise.Packed,List.length_flatMap,List.length_map,List.length_reverse,
      List.length_range,List.map_const',List.sum_replicate_nat]
  obtain ⟨C,hc,hg,ha⟩ := Net.compile (s := stage F m count width) rfl p os known spec
  refine ⟨C,hc,hg.trans (Nat.le_of_eq (congrArg (count*d*3+·) eq)),?_⟩
  exact ha.trans (Nat.le_of_eq (congrArg (area m (count*d)) eq))

theorem vec_get (width count i : ℕ) (c : List Bool) (hi : i < count) (h : F c i < 2^width) :
    Net.read (i*width) width (vec F width c (List.range count)) = F c i := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hi
  have e : List.range count = List.range i ++ i :: (List.range k).map (fun j => i+1+j) := by
    rw [hk,List.range_add,List.range_succ,List.append_assoc]; rfl
  rw [e]
  have hl : (vec F width c (List.range i)).length = i*width := by
    rw [vec_length,List.length_range]
  unfold vec at hl
  unfold Net.read FinitePE.slot vec
  rw [List.flatMap_append,List.flatMap_cons,List.drop_left' hl,List.take_left' (CDT.length_msb _ _),
    CDT.value_msb _ _ h]

variable (basis : List ℕ) (start : ℕ)
def codes (n : ℕ) (c : List Bool) (i : ℕ) :=
  tag (bounded c (start+i*ub) (basis[i/n]?.getD 0))

def slotStage (m n : ℕ) := stage (codes basis start n) m (basis.length*n) 65
def cost (m n : ℕ) := area m (basis.length*n*(128*trialCost)) (basis.length*n*65)

theorem bounded_net (d : ℕ) (hi : start+ub ≤ m)
    {D : Ctx (Tape m)} (h : src m ⊆ D) :
    ∃ H, Plan D H (128*trialCost) ∧
      Word H (fun t => tag (bounded t.val start d)) ∧
      Fits (fun t : Tape m => tag (bounded t.val start d)) 65 := by
  have aux (j : ℕ) (hj : j ∈ List.range 128) : start+64*j+64 ≤ m := by
    rw [List.mem_range] at hj
    unfold ub at *
    omega
  have ok := trials_net h start d _ aux
  rw [List.length_range] at ok
  exact ok

theorem span (i k : ℕ) (hi : i < k) (h : start+k*ub ≤ m) : start+i*ub+ub ≤ m := by
  unfold ub at *
  omega

theorem compile_rns (m n : ℕ) (hi : start+basis.length*n*ub ≤ m) :
    ∃ C : Circuit (slotStage basis start m n),
      C.cells = m+basis.length*n*(128*trialCost)+1 ∧
      C.gates.length ≤ basis.length*n*(128*trialCost)*3 + basis.length*n*65 ∧
      (program C).compile.cost ≤ cost basis m n := by
  apply vec_compile
  intro j hj D h
  obtain ⟨_,p,w,_⟩ := bounded_net (start+j*ub) (basis[j/n]?.getD 0)
    (span start j _ hj hi) h
  exact ⟨_,p,w⟩

/-- CRT reconstruction and object decoding are mathematical postprocessing
of the physical residue tags. -/
def combine (n modulus : ℕ) (v : Fin basis.length → Fin n → Option ℕ) :
    Option (Fin n → ZMod modulus) := do
  let u ← Secret.gather fun j => Secret.gather fun i => v j i
  return fun i => ∑ j : Fin basis.length,
    let l := basis.get j
    let d := modulus/l
    ((d * ((d : ZMod l)⁻¹).val * u j i : ℕ) : ZMod modulus)

def rns (n modulus : ℕ) (c : List Bool) :=
  combine basis n modulus fun j i => bounded c (start+(j.val*n+i.val)*ub) (basis.get j)

def decode (n modulus : ℕ) (o : List Bool) :=
  combine basis n modulus fun j i => untag (Net.read ((j.val*n+i.val)*65) 65 o)

theorem decode_eq (n modulus : ℕ) (c : List Bool) (h : start+basis.length*n*ub ≤ c.length) :
    decode basis n modulus (vec (codes basis start n) 65 c (List.range (basis.length*n))) =
      rns basis start n modulus c := by
  unfold decode rns
  apply congrArg (combine basis n modulus)
  funext j i
  have he := Nat.mul_le_mul_right n j.isLt
  rw [Nat.succ_mul] at he
  have hj : j.val*n+i.val < basis.length*n := by omega
  have hq : (j.val*n+i.val)/n = j.val :=
    Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
  have hb := span start _ _ hj h
  obtain ⟨_,_,_,hw⟩ := bounded_net _ (basis[(j.val*n+i.val)/n]?.getD 0) hb Set.Subset.rfl
  rw [vec_get _ _ _ _ _ hj (hw ⟨c,rfl⟩), codes, untag_tag,hq,
    List.getElem?_eq_getElem j.isLt]
  rfl

end
end ExpLUTSaved.Residue

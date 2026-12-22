import PE.ExpLUT.Practical.CircuitUniformKernels

/-! The local workspace stores an accumulated word, two temporary cells,
then a candidate, a copy of the input and a reusable test workspace. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Batch
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
open ExpLUTSaved.Recipe (Body Table Source Step)
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {m n i j z r : ℕ} {s : Mem}

def copyBit (a d : ℕ) : Bin := ⟨a,a,Recipe.table (fun x _ => x),d⟩
def blit (z : ℕ) (f : Fin m → ℕ) := List.ofFn fun i => copyBit (f i) (z+i.val)

theorem copy_run (a d : ℕ) (s : Mem) :
    Bin.run s (copyBit a d) = Function.update s d (s a) := by simp [copyBit,Bin.run]

theorem blit_hit (f : Fin m → ℕ) (h : ∀ i, f i < z) (s : Mem) (i : Fin m) :
    exec (blit z f) s (z+i.val) = s (f i) := by
  induction m generalizing z s with
  | zero => exact i.elim0
  | succ m ih =>
    have e : blit z f = copyBit (f 0) z :: blit (z+1) (fun i => f i.succ) := by
      simp [blit,List.ofFn_succ,Nat.add_comm,Nat.add_left_comm]
    rw [e,exec_cons,copy_run]
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero,Nat.add_zero]
      rw [exec_keep _ z,Function.update_self]
      intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      simp [copyBit]; omega
    | succ i =>
      rw [show z+i.succ.val = z+1+i.val by simp; omega,
        ih (z := z+1) (fun j => f j.succ) (fun j => (h _).trans (Nat.lt_succ_self z)) _ i]
      exact Function.update_of_ne (h i.succ).ne _ _

theorem blit_miss (f : Fin m → ℕ) (h : i < z ∨ z+m ≤ i) (s : Mem) :
    exec (blit z f) s i = s i := by
  apply exec_keep
  intro x hx
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
  change z+j.val ≠ i
  omega

def base (m : ℕ) := m+2

def whenTrue (x : Ref) (i d : ℕ) : Bin :=
  ⟨x.addr,i,Recipe.table fun a b => x.lit.getD a && b,d⟩
def whenFalse (x : Ref) (i d : ℕ) : Bin :=
  ⟨x.addr,i,Recipe.table fun a b => !x.lit.getD a && b,d⟩

def select (x : Ref) (i : Fin m) : List Bin :=
  [whenTrue (x.move (base m)) (base m+i.val) m,
   whenFalse (x.move (base m)) i.val (m+1),
   ⟨m,m+1,Recipe.table (· || ·),i.val⟩]

theorem select_keep (x : Ref) (i : Fin m) (s : Mem) (h : j ≠ m ∧ j ≠ m+1 ∧ j ≠ i.val) :
    exec (select x i) s j = s j := by
  apply exec_keep
  simpa [select,whenTrue,whenFalse,ne_comm] using h

theorem select_hit (x : Ref) (i : Fin m) (s : Mem) :
    exec (select x i) s i.val =
      if Ref.read (shift (base m) s) x then s (base m+i.val) else s i.val := by
  simp only [select,exec_cons,exec_nil,whenTrue,whenFalse,Bin.run,Function.update_self,
    Recipe.table_ok,Ref.move,Function.update_of_ne (show base m+x.addr ≠ m by unfold base; omega),
    Function.update_of_ne (show i.val ≠ m by omega),
    Function.update_of_ne (show m ≠ m+1 by omega),Ref.read,shift]
  by_cases h : x.lit.getD (s (base m+x.addr)) <;> simp [h]

def mix (x : Fin m → Ref) (is : List (Fin m)) := is.flatMap fun i => select (x i) i

theorem mix_keep (x : Fin m → Ref) (is : List (Fin m)) (s : Mem)
    (h : base m ≤ j ∨ ∃ i : Fin m, j = i.val ∧ i ∉ is) :
    exec (mix x is) s j = s j := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih =>
    rw [mix,List.flatMap_cons,exec_append]
    have a : base m ≤ j ∨ ∃ i : Fin m, j = i.val ∧ i ∉ is := by
      rcases h with h|⟨l,rfl,e⟩
      · exact Or.inl h
      · exact Or.inr ⟨l,rfl,fun u => e (List.mem_cons_of_mem _ u)⟩
    rw [←mix,ih _ a,select_keep]
    rcases h with h|⟨l,rfl,e⟩
    · unfold base at h; omega
    · have : l ≠ i := fun he => e (List.mem_cons.mpr (Or.inl he))
      omega

theorem mix_hit (x : Fin m → Ref) (is : List (Fin m)) (s : Mem)
    (a : is.Nodup) (i : Fin m) (e : i ∈ is) :
    exec (mix x is) s i.val =
      if Ref.read (shift (base m) s) (x i) then s (base m+i.val) else s i.val := by
  induction is generalizing s with
  | nil => contradiction
  | cons j is ih =>
    obtain ⟨d,h⟩ := List.nodup_cons.mp a
    rw [mix,List.flatMap_cons,exec_append,←mix]
    rcases List.mem_cons.mp e with rfl|l
    · rw [mix_keep _ _ _ (Or.inr ⟨_,rfl,d⟩),select_hit]
    · have ne : i ≠ j := fun k => d (k ▸ l)
      have high (k : ℕ) : exec (select (x j) j) s (base m+k) = s (base m+k) :=
        select_keep _ _ _ (by unfold base; omega)
      rw [ih _ h l,select_keep (j := i.val) _ _ _ (by omega),high]
      simp only [Ref.read,shift,high]
      rfl

variable {f : Flags m} {p : Test m n}
def Test.loop (p : Test m n) :=
  p.ops.map (Bin.move (base m)) ++ mix p.bits (List.finRange m)

theorem Tests.loop_keep (v : Tests p f) (s : Mem) (hj : j < m+n+1) :
    exec p.loop s (base m+j) = s (base m+j) := by
  rw [Test.loop,exec_append,mix_keep _ _ _ (Or.inl (Nat.le_add_right _ _))]
  change shift (base m) (exec (p.ops.map (Bin.move (base m))) s) j = _
  rw [exec_move,exec_keep _ j (fun b h => by have := v.keep _ h; omega)]
  rfl

theorem Tests.loop_hit (v : Tests p f) {a w : List Bool} (hw : w.length = m)
    (l : Initial m n a w (shift (base m) s)) (i : Fin m) :
    exec p.loop s i.val = if f a w i then w[i.val]?.getD false else s i.val := by
  rw [Test.loop,exec_append,mix_hit _ _ _ (List.nodup_finRange _) i (List.mem_finRange i),
    exec_move,v.ok a w _ hw l,exec_below (show i.val < base m by unfold base; omega)]
  have c := l.coins i i.isLt
  have d := exec_keep p.ops i (fun b h => by have := v.keep _ h; omega) (shift (base m) s)
  rw [←c,←d,←exec_move]
  rfl

end ExpLUTSaved.Uniform.Batch

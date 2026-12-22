import PE.ExpLUT.Practical.CircuitUniformLoop

/-! A single-attempt kernel is reused for arbitrarily many attempts.
The caller specifies where each candidate bit resides in the physical tape.
The last attempt seeds the accumulator. Earlier successes overwrite later
ones, preserving whole blocks when their flags agree. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Batch
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
open ExpLUTSaved.Recipe (Body Table Source Step)
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

variable {m n M : ℕ} {s : Mem} {w a : List Bool} {p : Test m n} {f : Flags m}

abbrev Location (m : ℕ) := Fin m → ℕ
abbrev Word (m : ℕ) := Fin m → Bool

def pick (w : List Bool) (d : Location m) : Word m := fun i => w[d i]?.getD false

def prefer (f : Flags m) (a w : List Bool) (d : Location m) (x : Word m) : Word m :=
  fun i => if f a (List.ofFn (pick w d)) i then pick w d i else x i

def best (f : Flags m) (a w : List Bool) (d : ℕ → Location m) (r : ℕ) : Word m :=
  ((List.range r).map d).foldr (prefer f a w) (pick w (d r))

def low (M n : ℕ) := M+n+1
def high (M n m : ℕ) := low M n + base m

structure Saved (M n m : ℕ) (a w : List Bool) (s : Mem) : Prop where
  coin : ∀ i, i < M → s i = w[i]?.getD false
  inp : ∀ i, i < n → s (high M n m+(m+i)) = a[i]?.getD false
  good : s (high M n m+(m+n)) = decide (a.length = n)

def Holds (z : ℕ) (v : Word m) (s : Mem) : Prop := ∀ i : Fin m, s (z+i.val) = v i

def At (M : ℕ) (d : Location m) := ∀ i, d i < M

def prepare (M n m : ℕ) :=
  blit (high M n m+m) (fun i : Fin (n+1) => M+i.val)

theorem begin_saved (h : Initial M n a w s) : Saved M n m a w (exec (prepare M n m) s) := by
  have g (i : Fin (n+1)) : M+i.val < high M n m+m := by unfold high low; omega
  have e (i : Fin (n+1)) : exec (prepare M n m) s (high M n m+(m+i.val)) = s (M+i.val) := by
    rw [←Nat.add_assoc]
    exact blit_hit _ g s i
  refine ⟨?_,fun i hi => (e ⟨i,by omega⟩).trans (h.inputs i hi),
    (e ⟨n,by omega⟩).trans h.check⟩
  intro i hi
  exact (blit_miss _ (Or.inl (by unfold high low; omega)) s).trans (h.coins i hi)

variable {d : Location m} {x : Word m}

theorem Saved.place (u : Saved M n m a w s) {z : ℕ}
    (l : low M n ≤ z) (t : z ≤ high M n m) (e : At M d) :
    Saved M n m a w (exec (blit z d) s) ∧ Holds z (pick w d) (exec (blit z d) s) := by
  have v (i) : d i < z := (e i).trans_le ((by unfold low; omega : M ≤ low M n).trans l)
  refine ⟨⟨?_,?_,?_⟩,fun i => (blit_hit _ v s i).trans (u.coin _ (e i))⟩
  · intro i hi
    exact (blit_miss _ (Or.inl (by unfold low at l; omega)) s).trans (u.coin i hi)
  · intro i hi
    exact (blit_miss _ (Or.inr (by omega)) s).trans (u.inp i hi)
  · exact (blit_miss _ (Or.inr (by omega)) s).trans u.good

theorem Saved.initial (u : Saved M n m a w s) (k : Holds (high M n m) x s) :
    Initial m n a (List.ofFn x) (shift (high M n m) s) := by
  refine ⟨?_,u.inp,u.good⟩
  intro i hi
  simpa [shift,List.getElem?_ofFn,hi] using k ⟨i,hi⟩

def Test.round (p : Test m n) (M : ℕ) (d : Location m) :=
  blit (high M n m) d ++ p.loop.map (Bin.move (low M n))

theorem Tests.round (v : Tests p f) (u : Saved M n m a w s) (g : Holds (low M n) x s)
    (e : At M d) :
    let y := exec (p.round M d) s
    Saved M n m a w y ∧ Holds (low M n) (prefer f a w d x) y := by
  let z := low M n
  let b := high M n m
  let t := exec (blit b d) s
  let y := exec (p.loop.map (Bin.move z)) t
  have l : z ≤ b := Nat.le_add_right _ _
  obtain ⟨h,k⟩ := u.place l le_rfl e
  have above (j : ℕ) (hj : j < m+n+1) : y (b+j) = t (b+j) := by
    change y (z+base m+j) = t (z+base m+j)
    rw [Nat.add_assoc]
    change shift z (exec (p.loop.map (Bin.move z)) t) (base m+j) = shift z t (base m+j)
    rw [exec_move,v.loop_keep _ hj]
  have i' : Initial m n a (List.ofFn (pick w d)) (shift (base m) (shift z t)) := by
    have ee : shift (base m) (shift z t) = shift b t := by
      funext j; simp [shift,b,high,z,Nat.add_assoc]
    rw [ee]
    exact h.initial k
  dsimp only [Test.round]
  rw [exec_append]
  refine ⟨⟨?_,fun i hi => (above _ (by omega)).trans (h.inp i hi),
    (above _ (by omega)).trans h.good⟩,?_⟩
  · intro i hi
    exact (exec_below (by unfold low; omega : i < low M n) t _).trans (h.coin i hi)
  · intro i
    change shift z (exec (p.loop.map (Bin.move z)) t) i.val = _
    have a' : t (z+i.val) = x i :=
      (blit_miss _ (Or.inl (by change z+i.val < z+base m; unfold base; omega)) s).trans (g i)
    rw [exec_move,v.loop_hit (List.length_ofFn) i' i]
    simp [prefer,shift,a',i.isLt]

def Test.again (p : Test m n) (M : ℕ) (ds : List (Location m)) :=
  ds.reverse.flatMap (p.round M)

theorem Tests.again (v : Tests p f) (u : Saved M n m a w s) (g : Holds (low M n) x s)
    (ds : List (Location m)) (e : ∀ d ∈ ds, At M d) :
    let y := exec (p.again M ds) s
    Saved M n m a w y ∧ Holds (low M n) (ds.foldr (prefer f a w) x) y := by
  induction ds with
  | nil => exact ⟨u,g⟩
  | cons d ds ih =>
    obtain ⟨a,b⟩ := ih (fun i h => e i (List.mem_cons_of_mem _ h))
    simp only [Test.again,List.reverse_cons,List.flatMap_append,List.flatMap_singleton,
      exec_append,List.foldr_cons]
    exact v.round a b (e d (by simp))

def restore (M n m : ℕ) :=
  blit (high M n m) (fun i : Fin m => low M n+i.val)

theorem Saved.restored (u : Saved M n m a w s) (g : Holds (low M n) x s) :
    Initial m n a (List.ofFn x) (shift (high M n m) (exec (restore M n m) s)) := by
  have l (i : Fin m) : low M n+i.val < high M n m := by unfold high base; omega
  have v : Saved M n m a w (exec (restore M n m) s) := by
    refine ⟨?_,?_,?_⟩
    · intro i hi
      exact (blit_miss _ (Or.inl (by unfold high low; omega)) s).trans (u.coin i hi)
    · intro i hi
      exact (blit_miss _ (Or.inr (by omega)) s).trans (u.inp i hi)
    · exact (blit_miss _ (Or.inr (by omega)) s).trans u.good
  exact v.initial fun i => (blit_hit _ l s i).trans (g i)

def schedule (M r : ℕ) (p : Test m n) (k : Kernel) (d : ℕ → Location m) : Kernel :=
  let tail := k.move (high M n m)
  ⟨prepare M n m ++ blit (low M n) (d r) ++ p.again M ((List.range r).map d) ++
   restore M n m ++ tail.ops,tail.flag,tail.out⟩

theorem schedule_run (M r : ℕ) (p : Test m n) (k : Kernel) (d : ℕ → Location m)
    (v : Tests p f) (h : Initial M n a w s) (e : ∀ i ≤ r, At M (d i)) :
    ∃ t, Initial m n a (List.ofFn (best f a w d r)) t ∧ (schedule M r p k d).run s = k.run t := by
  obtain ⟨u,g⟩ := (begin_saved (m := m) h).place le_rfl (Nat.le_add_right _ _) (e r le_rfl)
  obtain ⟨u',g'⟩ := v.again u g ((List.range r).map d) (by
    intro b hb; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
    exact e i (List.mem_range.mp hi).le)
  refine ⟨_,u'.restored g',?_⟩
  unfold schedule Kernel.run
  dsimp only
  simp only [exec_append,Kernel.move,read_move,exec_move,List.map_map,Function.comp_def]

end ExpLUTSaved.Uniform.Batch

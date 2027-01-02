import SigabaNeoStd.GPU.PTX.Block.MaximumMemory

/-! # Independent per-lane outputs and a concurrent status word -/

namespace PtxSym.Block.Word

open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

def worst (seed n : ℕ) (report : ℕ → ℕ) :=
  max seed ((Finset.range n).sup report)

def reported (M : Mem) (n : ℕ) (f : ℕ → List Edit) (k b seed : ℕ)
    (report : ℕ → ℕ) :=
  put (scatter M n f) k b 4 (worst seed n report)

variable {T : Type} [Fintype T] {P : Machine T} {C : List PInstr} {idx : T → ℕ}
  {extra : T → Loc → Prop} {n k b seed outputs : ℕ} {f : ℕ → List Edit}
  {report : ℕ → ℕ} {M : Mem}

theorem worst_lt {limit : ℕ} (pos : 0 < n) (h : seed < limit)
    (r : ∀ i < n, report i < limit) : worst seed n report < limit := by
  obtain ⟨i,hi,eq⟩ := Finset.exists_mem_eq_sup (Finset.range n) ⟨0,Finset.mem_range.mpr pos⟩ report
  rw [worst,eq]
  exact max_lt h (r _ (Finset.mem_range.mp hi))

theorem reported_status (pos : 0 < n) (h : seed < 2^32) (r : ∀ i < n, report i < 2^32) :
    At (reported M n f k b seed report) k b 4 (worst seed n report) := by
  have eq : worst seed n report % 2^(8*4) = worst seed n report := Nat.mod_eq_of_lt (worst_lt pos h r)
  have v := stored (scatter M n f) k b 4 (worst seed n report)
  rw [eq] at v
  exact v

theorem reported_grid (code : ∀ t, (P.env t).code = C) (free : independent C)
    (pos : 0 < n) (ok : isWritableAllocIdx outputs k = true)
    (start : At P.init k b 4 seed) (fits : ∀ i < n, report i < 2^32)
    (allowed : ∀ i < n, ∀ e ∈ f i, isWritableAllocIdx outputs e.slot = true)
    (cover : ∀ i < n, ∃ t, idx t = i) (unique : ∀ t u, idx t = idx u → t = u)
    (exclusive : ∀ i < n, ∀ j < n, ∀ l, touches (f i) l → touches (f j) l → i = j)
    (separate : ∀ i < n, ∀ t l, touches (f i) l → extra t l → False)
    (status : ∀ t l, bytes k b 4 l → ¬extra t l)
    (privateOut : ∀ i < n, ∀ l, touches (f i) l → ¬bytes k b 4 l)
    (active : ∀ t, idx t < n →
      Maximum.Local P t (target k b 4 (.inl rfl))
        (fun l => extra t l ∨ ownsList idx n f t l) (ownsList idx n f t)
        (patch P.init (f (idx t))) (Maximum.halt P t) P.init (P.env t).start (report (idx t)))
    (inactive : ∀ t, n ≤ idx t →
      Scalar.Retired P t (fun l => extra t l ∨ ownsList idx n f t l) (ownsList idx n f t)
        P.init (P.env t).start P.init) :
    Total P outputs (fun z => Ended P z ∧ z.mem = reported P.init n f k b seed report) (initial P) := by
  let result := fun t => if idx t < n then report (idx t) else 0
  let read := fun t l => extra t l ∨ ownsList idx n f t l
  have h := (show seed < 2^32 from start.1)
  have seedMax : seed ≤ worst seed n report := le_max_left _ _
  refine Maximum.grid (result:=result) (read:=read) (write:=ownsList idx n f)
    (w:=target k b 4 (.inl rfl)) code free start.target_has seedMax ?_ ?_ ?_
    (fun _ _ => Or.inr) ?_ ?_ ?_ (reported_status pos h fits).target_has ?_
  · intro t
    dsimp only [result,worst]
    split
    · rename_i hi
      exact (Finset.le_sup (f:=report) (Finset.mem_range.mpr hi)).trans (le_max_right _ _)
    · exact Nat.zero_le _
  · obtain ⟨i,hi,eq⟩ := Finset.exists_mem_eq_sup (Finset.range n) ⟨0,Finset.mem_range.mpr pos⟩ report
    obtain ⟨t,ht⟩ := cover _ (Finset.mem_range.mp hi)
    exact ⟨t,by simp only [result,ht,ite_eq_left (Finset.mem_range.mp hi),worst,eq]⟩
  · intro t
    by_cases hi : idx t < n
    · refine ⟨patch P.init (f (idx t)),by simpa only [result,ite_eq_left hi] using active t hi,?_⟩
      intro l hl
      rw [reported,← frame l (privateOut _ hi l hl.2)]
      exact scatter_eq hi (fun j hj => exclusive _ hi _ hj l hl.2)
    · obtain ⟨_,go,done⟩ := inactive t (not_lt.mp hi)
      refine ⟨P.init,?_,fun l hl => (hi hl.1).elim⟩
      simp only [result,ite_eq_right hi]
      exact .step go (.done done)
  · rintro t l hw (a|⟨hi,hl⟩)
    · exact status t l ((target_owns _).mp hw) a
    · exact privateOut _ hi l hl ((target_owns _).mp hw)
  · rintro t u l ⟨hi,hl⟩ (a|⟨hj,hl'⟩)
    · exact (separate _ hi u l hl a).elim
    · exact unique t u (exclusive _ hi _ hj l hl hl')
  · rintro l (⟨t,hi,e,he,j,hj,rfl⟩|hw)
    · exact allowed _ hi _ he
    · obtain ⟨j,_,rfl⟩ := (target_owns _).mp hw
      exact ok
  · intro l miss notStatus
    rw [reported,← frame l (mt (target_owns _).mpr notStatus)]
    apply scatter_miss
    intro i hi
    obtain ⟨t,rfl⟩ := cover _ hi
    exact fun h => miss t ⟨hi,h⟩

end PtxSym.Block.Word

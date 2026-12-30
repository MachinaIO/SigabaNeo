import SigabaNeoStd.Lattices.GPU.Run.Project.Address

namespace SigabaNeo.Lattices.GPU.Project
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

open Raw
variable {p : Param} {P : Machine (Id p)} {t : Id p} {L : Layout}
  {f : Data} {s : Thread} {N M : Mem} {w j : ℕ}

variable {d : KDecoded}

def cells (w : ℕ) (t : Id p) (b : Bool) (j : ℕ) :=
  (List.range w).map fun i => loc t (offset w b j+i)

theorem cell_iff {b : Bool} (l : Loc) :
    privateWord w t b j l ↔ l ∈ cells w t b j := by
  simp only [privateWord,cells,List.mem_map,List.mem_range,eq_comm (a := l)]

theorem nodup (w : ℕ) (t : Id p) (b : Bool) (j : ℕ) : (cells w t b j).Nodup := by
  apply List.nodup_range.map
  intro x y h
  simpa [loc] using h

theorem word_at (t : Id p) (b : Bool) (hj : j < 64) (f : Data)
    (a : ℕ) (l : Loc) (h : (cells w t b j)[a]? = some l) :
    work p w P f l = .num (bits (p.value w f (idx t) j).toNat (8*a) 8) := by
  have ha := (List.getElem?_eq_some_iff.mp h).1
  simp only [cells,List.length_map,List.length_range] at ha
  simp only [cells,List.getElem?_map,List.getElem?_range ha,Option.map_some,
    Option.some.injEq] at h
  rw [← h]
  exact local_word p f t b ha hj

def locAddr (w : ℕ) (b : Bool) (j : ℕ) := 2359296 + offset w b j

theorem elements (D : Device p w d P L f) (t : Id p) (b : Bool) {n : ℕ}
    (size : j+n ≤ 64) (width : w*n = 4 ∨ w*n = 8 ∨ w*n = 16) (align : j % n = 0) :
    (P.env t).elems (.sp .local) w n (locAddr w b j) =
      some ((List.range n).map fun k => cells w t b (j+k)) := by
  have al : offset w b j % (w*n) = 0 := by
    rcases D.hw with rfl|rfl <;> cases b <;> simp only [offset,↓reduceIte, Bool.false_eq_true] <;>
      (have hn : n ≤ 4 := (by omega);interval_cases n <;> omega)
  have le : offset w b j + w*n ≤ 192*w := by
    cases b <;> simp only [offset,↓reduceIte,Bool.false_eq_true] <;> nlinarith
  have h := alignedElements (sp := .sp .local)
    (fun i a hi _ ha hl => D.depot t i a hi ha hl) (w := w) (n := n) (by omega)
    (by rcases width with h|h|h <;> rw [h]) al le
  simpa only [locAddr,cells,offset,Nat.add_mul,Nat.add_assoc] using h

theorem single (D : Device p w d P L f) (t : Id p) (b : Bool) (hj : j < p.source) :
    (P.env t).elems (.sp .local) w 1 (locAddr w b j) = some [cells w t b j] := by
  simpa using elements (j := j) (n := 1) D t b (hj.trans_le p.src.2)
    (by have := D.hw;omega) (Nat.mod_one _)

theorem load (D : Device p w d P L f) (t : Id p) (b : Bool) (hj : j < p.source) :
    Load (P.env t) (plane w t b) (work p w P f) (.sp .local) w (locAddr w b j)
      (p.value w f (idx t) j).toNat :=
  ⟨_,single D t b hj,by simp [cells],fun l hl => ⟨j,hj,(cell_iff l).mpr hl⟩,
   p.bound w f _ _ D.hw,word_at t b (hj.trans_le p.src.2) f⟩

theorem write_value (D : Device p w d P L f) (t : Id p) (b : Bool) (hj : j < p.source)
    (i : ℕ) (l : Loc) (h : (cells w t b j)[i]? = some l) :
    work p w P f l = .num (bits ((p.value w f (idx t) j).toNat % 2^(8*w)) (8*i) 8) := by
  rw [Nat.mod_eq_of_lt (p.bound w f _ _ D.hw)]
  exact word_at t b (hj.trans_le p.src.2) f i l h

theorem store (D : Device p w d P L f) (t : Id p) (b : Bool) (hj : j < p.source) :
    Store (P.env t) (work p w P f) (.sp .local) w (locAddr w b j)
      (p.value w f (idx t) j).toNat (privateWord w t b j) :=
  ⟨_,single D t b hj,by simp [cells],nodup _ _ _ _,cell_iff,write_value D t b hj⟩

def group (w : ℕ) (t : Id p) (j n : ℕ) (l : Loc) :=
  ∃ i < n, privateWord w t true (j+i) l

def values (w : ℕ) (t : Id p) (f : Data) (j n : ℕ) :=
  (List.range n).map fun i => p.value w f (idx t) (j+i)

theorem load_group (D : Device p w d P L f) (t : Id p) {n : ℕ} (h : j+n ≤ p.source)
    (hv : w*n = 16) (ha : j%n = 0) :
    ReadVector (P.env t) (plane w t false) (work p w P f) (.sp .local) w
      (locAddr w false j) (values w t f j n) := by
  have e := elements D t false (h.trans p.src.2) (.inr (.inr hv)) ha
  refine ⟨_,by rw [show (values w t f j n).length = n by simp [values]];exact e,?_⟩
  suffices ∀ (is : List ℕ), (∀ i ∈ is, i < n) →
      Reads (plane w t false) (work p w P f) w
        (is.map fun i => cells w t false (j+i))
        (is.map fun i => p.value w f (idx t) (j+i)) from
    this _ (fun _ hi => List.mem_range.mp hi)
  intro is
  induction is with
  | nil => exact fun _ => .nil
  | cons i is ih =>
    intro small
    have hj : j+i < p.source := by have := small i List.mem_cons_self;omega
    exact .cons (by simp [cells]) (fun l hl => ⟨j+i,hj,(cell_iff l).mpr hl⟩)
      (p.bound _ _ _ _ D.hw) (word_at t false (hj.trans_le p.src.2) f)
      (ih fun a h' => small a (List.mem_cons_of_mem _ h'))

theorem store_group (D : Device p w d P L f) (t : Id p) {n : ℕ} (h : j+n ≤ p.source)
    (hv : w*n = 16) (ha : j%n = 0) :
    WriteVector (P.env t) (work p w P f) (.sp .local) w
      (locAddr w true j) (values w t f j n) (group w t j n) := by
  have e := elements D t true (h.trans p.src.2) (.inr (.inr hv)) ha
  refine ⟨_,by rw [show (values w t f j n).length = n by simp [values]];exact e,?_,?_⟩
  · suffices ∀ (is : List ℕ), (∀ i ∈ is, i < n) →
        Writes (work p w P f) w (is.map fun i => cells w t true (j+i))
          (is.map fun i => p.value w f (idx t) (j+i)) from
      this _ (fun _ hi => List.mem_range.mp hi)
    intro is
    induction is with
    | nil => exact fun _ => .nil
    | cons i is ih =>
      intro small
      have hj : j+i < p.source := by have := small i List.mem_cons_self;omega
      exact .cons (by simp [cells]) (nodup _ _ _ _) (write_value D t true hj)
        (ih fun a h' => small a (List.mem_cons_of_mem _ h'))
  · intro l
    simp only [group,cell_iff,List.mem_flatten,List.mem_map,List.mem_range]
    constructor
    · rintro ⟨i,hi,hl⟩
      exact ⟨_,⟨i,hi,rfl⟩,hl⟩
    · rintro ⟨_,⟨i,hi,rfl⟩,hl⟩
      exact ⟨i,hi,hl⟩

end SigabaNeo.Lattices.GPU.Project

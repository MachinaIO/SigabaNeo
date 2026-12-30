import SigabaNeoStd.Lattices.GPU.Run.Switching.Vector

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


/-! The eight words owned by a lane, with the order of the stores
prescribed by the decoded scalar or vector instructions. -/

variable {f : ℕ → WriteSet} {l : Loc}

theorem mapped_range {n : ℕ} :
    written ((List.range n).map f) l ↔ ∃ j < n, f j l := by
  suffices ∀ ns : List ℕ, written (ns.map f) l ↔ ∃ j ∈ ns, f j l by
    simpa only [List.mem_range] using this (List.range n)
  intro ns
  induction ns with
  | nil => simp [written,blank]
  | cons i ns ih => simp [written,ih]

theorem disjoint_range {n : ℕ}
    (free : ∀ i < n, ∀ j < n, ∀ l, f i l → f j l → i = j) :
    separate ((List.range n).map f) := by
  suffices ∀ ns : List ℕ, ns.Nodup → (∀ i ∈ ns, i < n) → separate (ns.map f) by
    exact this _ List.nodup_range (fun _ => List.mem_range.mp)
  have part : ∀ ns : List ℕ, ∀ l, written (ns.map f) l → ∃ j ∈ ns, f j l := by
    intro ns
    induction ns with
    | nil => exact fun _ h => h.elim
    | cons i ns ih =>
      intro l h
      rcases h with a|a
      · exact ⟨_,List.mem_cons_self,a⟩
      obtain ⟨j,hj,fj⟩ := ih _ a
      exact ⟨j,List.mem_cons_of_mem _ hj,fj⟩
  intro ns
  induction ns with
  | nil => exact fun _ _ => trivial
  | cons i ns ih =>
    intro hn all
    obtain ⟨hi,tail⟩ := List.nodup_cons.mp hn
    have lim := fun j hj => all j (List.mem_cons_of_mem _ hj)
    refine ⟨?_,ih tail lim⟩
    intro l a b
    obtain ⟨j,hj,fj⟩ := part ns l b
    exact hi (free i (all i List.mem_cons_self) j (lim _ hj) _ a fj ▸ hj)

namespace Pass

def fan (b : Pass) (sym : String) (c j : ℕ) (l : Loc) :=
  ∃ r < 4, ∃ k < 2, cell sym b.tile c (b.place (j+256*r) k) l

def scalar (b : Pass) (sym : String) (c j : ℕ) (i : ℕ) := cell sym b.tile c (b.place (j+256*(i/2)) (i%2))

def writes (b : Pass) (sym : String) (inv : Bool) (c j : ℕ) :=
  if b = .s1 ∧ inv = true then (List.range 4).map fun r => adjacent sym c (j+256*r)
  else (List.range 8).map (b.scalar sym c j)

variable {sym : String} {b : Pass} {inv : Bool} {c d i j k : ℕ}

theorem fan.space (hj : j < 256) (h : b.fan sym c j l) : region sym b.tile c l := by
  obtain ⟨r,hr,k,hk,h⟩ := h
  exact ⟨_,b.place_lt (by omega) hk,h⟩

theorem fan.unique (hj : j < 256) (hk : k < 256)
    (a : b.fan sym c j l) (d : b.fan sym c k l) : j = k := by
  obtain ⟨r,hr,o,ho,ha⟩ := a
  obtain ⟨s,hs,p,hp,hd⟩ := d
  have eq := congrArg b.pair (ha.unique hd).2
  rw [pair_place _ _ ho,pair_place _ _ hp] at eq
  omega

theorem fan.cover (b : Pass) (c : ℕ) (l : Loc) :
    region sym b.tile c l ↔ ∃ j : Fin 256, b.fan sym c j.val l := by
  constructor
  · rintro ⟨i,hi,h⟩
    have := b.pair_lt hi
    refine ⟨⟨b.pair i%256,by omega⟩,b.pair i/256,by omega,b.side i,b.side_lt _,?_⟩
    change cell sym b.tile c (b.place (b.pair i%256 + 256*(b.pair i/256)) _) l
    rwa [Nat.mod_add_div,b.cover]
  · rintro ⟨j,h⟩
    exact h.space j.isLt

theorem writes_eq (b : Pass) (inv : Bool) (c j : ℕ) : written (b.writes sym inv c j) = b.fan sym c j := by
  ext l
  unfold writes
  split
  · rename_i h
    obtain ⟨rfl,_⟩ := h
    rw [mapped_range]
    simp [fan,first,tile,adjacent,show ∀ k : ℕ, k < 2 ↔ k = 0 ∨ k = 1 from by intro;omega, or_and_right,exists_or]
  · rw [mapped_range]
    constructor
    · rintro ⟨k,hk,h⟩
      exact ⟨k/2,by omega,k%2,by omega,h⟩
    · rintro ⟨r,hr,k,hk,h⟩
      refine ⟨2*r+k,by omega,?_⟩
      rwa [scalar,show (2*r+k)/2 = r by omega,show (2*r+k)%2 = k by omega]

theorem apart (b : Pass) (sym : String) (inv : Bool) (c j : ℕ) : separate (b.writes sym inv c j) := by
  unfold writes
  split
  · apply disjoint_range
    intro i hi k hk l a d
    rcases a with a|a <;> rcases d with d|d <;> have := (a.unique d).2 <;> omega
  · apply disjoint_range
    intro i hi k hk l a d
    unfold scalar at a d
    have eq := (a.unique d).2
    have h := congrArg b.pair eq
    have h' := congrArg b.side eq
    simp only [pair_place _ _ (Nat.mod_lt _ (by decide : 0 < 2)),
      side_place _ _ (Nat.mod_lt _ (by decide : 0 < 2))] at h h'
    omega

end Pass

end SigabaNeo.Lattices.GPU.Switching

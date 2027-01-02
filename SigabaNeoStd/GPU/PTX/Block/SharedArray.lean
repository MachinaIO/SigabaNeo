import SigabaNeoStd.GPU.PTX.Block.Word
import SigabaNeoStd.GPU.PTX.Block.Coordinates

/-! # Byte images of a shared array, private to each CTA -/

namespace PtxSym.Block.SharedArray
open SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

def cell (name : String) (c w i : ℕ) (l : Loc) :=
  ∃ j < w, l = sharedLoc name c (w*i+j)

def region (name : String) (c w count : ℕ) (l : Loc) := ∃ i < count, cell name c w i l

def fill (m : Mem) (name : String) (blocks w count : ℕ) (f : ℕ → ℕ → ℕ) : Mem
  | l@(.byte key (some (c,none)) k) =>
    if key = name ∧ c < blocks ∧ k/w < count then .num (bits (f c (k/w)) (8*(k%w)) 8) else m l
  | l => m l

def Holds (m : Mem) (name : String) (c w count : ℕ) (f : ℕ → ℕ) :=
  ∀ i < count, ∀ j < w, m (sharedLoc name c (w*i+j)) = .num (bits (f i) (8*j) 8)

variable {name : String} {c d i j w count blocks addr : ℕ} {f : ℕ → ℕ → ℕ} {g : ℕ → ℕ}
  {M : Mem} {l : Loc} {e : Env Reg Loc} {R : Loc → Prop}

theorem sameCell (a : cell name c w i l) (b : cell name d w j l) : c = d ∧ i = j := by
  obtain ⟨_,hx,rfl⟩ := a
  obtain ⟨_,hy,h⟩ := b
  have q := Loc.byte.inj h
  exact ⟨(Prod.mk.inj (Option.some.inj q.2.1)).1,(Coordinates.split_eq hx hy q.2.2).1⟩

theorem owner (x : region name c w count l) (y : region name d w count l) : c = d := by
  obtain ⟨_,_,a⟩ := x
  obtain ⟨_,_,b⟩ := y
  exact (sameCell a b).1

theorem filled (hc : c < blocks) : Holds (fill M name blocks w count f) name c w count (f c) := by
  intro i hi j hj
  simp only [fill,sharedLoc,Coordinates.low hj,Coordinates.high hj,hc,hi,and_self,ite_true]

theorem outside (hw : 0 < w) (h : ∀ c < blocks, ¬region name c w count l) :
    fill M name blocks w count f l = M l := by
  unfold fill
  split
  · split
    · rename_i ok
      obtain ⟨rfl,hc,hi⟩ := ok
      exact (h _ hc ⟨_,hi,_,Nat.mod_lt _ hw,by rw [sharedLoc,Nat.div_add_mod]⟩).elim
    · rfl
  · rfl

def Address (e : Env Reg Loc) (name : String) (c w i addr : ℕ) :=
  e.elems (.sp .shared) w 1 addr =
    some [(List.range w).map fun j => sharedLoc name c (w*i+j)]

theorem Holds.read (h : Holds M name c w count g) (hi : i < count)
    (base : Address e name c w i addr) (ok : ∀ l, cell name c w i l → R l)
    (lim : g i < 2^(8*w)) : Load e R M (.sp .shared) w addr (g i) :=
  Load.of_map (f:=fun j => sharedLoc name c (w*i+j)) base (fun j hj => ok _ ⟨j,hj,rfl⟩) lim (h i hi)

theorem Holds.write (h : Holds M name c w count g) (hi : i < count)
    (base : Address e name c w i addr) {v : ℕ} (eq : g i = v%2^(8*w)) :
    Store e M (.sp .shared) w addr v (cell name c w i) := by
  refine Store.of_map (f:=fun j => sharedLoc name c (w*i+j)) base
    (fun _ _ e => Nat.add_left_cancel (Loc.byte.inj e).2.2) (fun _ => Iff.rfl) ?_
  rw [← eq]
  exact h i hi

end PtxSym.Block.SharedArray

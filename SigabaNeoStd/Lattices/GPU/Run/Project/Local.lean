import SigabaNeoStd.Lattices.GPU.Run.Project.Param
import SigabaNeoStd.GPU.PTX.Block.Shared
import SigabaNeoStd.GPU.PTX.Block.Independent

namespace SigabaNeo.Lattices.GPU.Project
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

open Raw
variable {p : Param} {P : Machine (Id p)} {t : Id p} {L : Layout}
  {f : Data} {s : Thread} {N M : Mem} {w j : ℕ}

/-! The two active planes of the thread-private CUDA arrays. Interleaved
execution keeps them disjoint even for equal local offsets in different CTAs. -/

def loc (t : Id p) (i : ℕ) : Loc := .byte "__local_depot0" (some (t.1.val,some t.2.val)) i
def offset (w : ℕ) (b : Bool) (j : ℕ) := (if b then 64*w else 0)+j*w

def contents (p : Param) (w : ℕ) (f : Data) (base : Mem) : Mem
  | .byte _ (some (c,some k)) i =>
    .num (bits (p.value w f (c*128+k) (i/w%64)).toNat (8*(i%w)) 8)
  | l => base l

def privateWord (w : ℕ) (t : Id p) (b : Bool) (j : ℕ) (l : Loc) :=
  ∃ i < w, l = loc t (offset w b j+i)
def plane (w : ℕ) (t : Id p) (b : Bool) (l : Loc) :=
  ∃ j < p.source, privateWord w t b j l
def cellBytes (w : ℕ) (t : Id p) (j : ℕ) := bytes 6 (w*(j*p.count+idx t)) w
def outgoing (w : ℕ) (t : Id p) (l : Loc) := ∃ j < p.target, cellBytes w t j l

def reads (w : ℕ) (t : Id p) (l : Loc) :=
  Block.ro 1 l ∨ plane w t false l ∨ plane w t true l
def writes (w : ℕ) (t : Id p) (l : Loc) :=
  Active t ∧ ((plane w t false l ∨ plane w t true l) ∨ outgoing w t l)

theorem local_word (p : Param) (f : Data) (t : Id p) (b : Bool) {i : ℕ} (hi : i < w)
    (hj : j < 64) :
    contents p w f M (loc t (offset w b j + i)) =
      .num (bits (p.value w f (idx t) j).toNat (8*i) 8) := by
  have h : offset w b j = ((if b then 64 else 0)+j)*w := by
    cases b <;> simp [offset,Nat.add_mul]
  have m : ((if b then 64 else 0)+j)%64 = j := by split_ifs <;> omega
  rw [h,loc,contents,div_pair _ hi,m,mod_pair _ hi]
  rfl

theorem on_ro (p : Param) (w : ℕ) (f : Data) (M : Mem) (l : Loc) (h : Block.ro 1 l) :
    contents p w f M l = M l := by
  cases l <;> try rfl
  rename_i _ a _
  match a with
  | some (_,some _) => exact h.elim
  | some (_,none) | none => rfl

theorem private_ro (w : ℕ) (t : Id p) (b : Bool) (l : Loc) :
    plane w t b l → ¬ Block.ro 1 l := by
  rintro ⟨_,_,_,_,rfl⟩ h
  exact h

theorem outgoing_free (w : ℕ) (t : Id p) (l : Loc) :
    outgoing w t l → ¬ (Block.ro 1 l ∨ plane w t true l) := by
  rintro ⟨_,_,_,_,rfl⟩ (h|⟨_,_,_,_,h⟩)
  · exact Bool.noConfusion h
  · cases h

theorem planes_disjoint (t : Id p) (l : Loc) (a : plane w t false l)
    (b : plane w t true l) : False := by
  obtain ⟨j,hj,i,hi,rfl⟩ := a
  obtain ⟨k,hk,o,ho,e⟩ := b
  have h := Nat.mul_le_mul_right w (Nat.lt_of_lt_of_le hj p.src.2)
  rw [Nat.succ_mul] at h
  simp [offset,loc] at e
  omega

theorem local_unique {t v : Id p} {b c : Bool} {l : Loc}
    (a : plane w t b l) (b : plane w v c l) : t = v := by
  obtain ⟨_,_,_,_,rfl⟩ := a
  obtain ⟨_,_,_,_,e⟩ := b
  simp only [loc,Loc.byte.injEq,Option.some.injEq,Prod.mk.injEq] at e
  exact Prod.ext (Fin.ext e.2.1.1) (Fin.ext e.2.1.2)

theorem remote {t v : Id p} {b : Bool} {l : Loc}
    (a : outgoing w t l) (b : plane w v b l) : False := by
  obtain ⟨_,_,_,_,rfl⟩ := a
  obtain ⟨_,_,_,_,e⟩ := b
  cases e

theorem unique {v : Id p} {l : Loc}
    (a : writes w t l) (b : reads w v l ∨ writes w v l) : t = v := by
  have here {x : Id p} (hl : plane w x false l ∨ plane w x true l) :
      ∃ c, plane w x c l := hl.elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)
  obtain ⟨ht,h⟩ := a
  rcases b with (hr|h₀) | ⟨hv,h₀|h₂⟩
  · rcases h with ha|ha
    · obtain ⟨_,h'⟩ := here ha
      exact (private_ro _ _ _ _ h' hr).elim
    · exact (outgoing_free _ _ _ ha (.inl hr)).elim
  · obtain ⟨_,h'⟩ := here h₀
    rcases h with ha|ha
    · exact local_unique (here ha).choose_spec h'
    · exact (remote ha h').elim
  · obtain ⟨_,h'⟩ := here h₀
    rcases h with ha|ha
    · exact local_unique (here ha).choose_spec h'
    · exact (remote ha h').elim
  · rcases h with ha|ha
    · exact (remote h₂ (here ha).choose_spec).elim
    obtain ⟨_,_,a⟩ := ha
    obtain ⟨_,_,b⟩ := h₂
    have eq := congrArg (· % p.count) (bytes.unique a b)
    rw [mod_pair _ ht,mod_pair _ hv] at eq
    exact inj eq

theorem covered {i : ℕ} (h : i < w*p.outputsN) :
    ∃ t : Id p, writes w t (.heap 6 i) := by
  have hw : 0 < w := Nat.pos_of_ne_zero (by intro e;simp [e] at h)
  have h' : i/w < p.target*p.count := Nat.div_lt_of_lt_mul h
  obtain ⟨t,e⟩ := cover (p := p) (Nat.mod_lt (i/w) p.count_pos)
  refine ⟨t,show idx t < p.count by rw [e];exact Nat.mod_lt _ p.count_pos,
    .inr ⟨i/w/p.count,split_lt h',i%w,Nat.mod_lt _ hw,?_⟩⟩
  rw [e,pair_eq,Nat.div_add_mod]

end SigabaNeo.Lattices.GPU.Project

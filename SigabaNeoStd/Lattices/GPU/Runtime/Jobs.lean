import SigabaNeoStd.Lattices.GPU.Runtime.Bus

namespace SigabaNeo.Lattices.GPU.Runtime
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

/-! The ownership of a byte is determined by its logical job. An arbitrary
number of jobs may execute sequentially on each lane. -/

structure Jobs {a : ℕ} (p : Invocation a) where
  owns : ℕ → Loc → Prop
  writable : ∀ i, i < p.work → ∀ l, owns i l →
    (∃ j, l = .heap 6 j) ∨ (∃ j, l = .heap 3 j) ∨ stat l
  separate : ∀ i, i < p.work → ∀ j, j < p.work → ∀ l, owns i l → owns j l → i = j
  cover : ∀ j, j < p.width*p.count → ∃ i < p.work, owns i (.heap 6 j)

variable {a : ℕ} {p : Invocation a} {t u : p.Id} {i j : ℕ} {l : Loc}
  {f : ℕ → ℕ} {status : UInt32} {M N : Mem}

namespace Jobs
variable (g : Jobs p)

def Active (t : p.Id) (i : ℕ) := i < p.work ∧ i % p.step = p.index t

def write (t : p.Id) (l : Loc) := ∃ i, Active t i ∧ g.owns i l
def read (t : p.Id) (l : Loc) := ro 1 l ∨ g.write t l

def Goal (p : Invocation a) (f : ℕ → ℕ) (status : UInt32) (l : Loc) (v : Val) :=
  changed 1 p.call.outputBytes l →
    v = results (fun _ => .leftover) status (fun _ : Fin 1 => (p.output f).encode) l

def Done (f : ℕ → ℕ) (status : UInt32) (t : p.Id) (bound : ℕ) (N : Mem) :=
  ∀ i, Active t i → i < bound → ∀ l, g.owns i l → Goal p f status l (N l)

theorem initial (A : Mem) (f : ℕ → ℕ) (status : UInt32) (t : p.Id) :
    g.Done f status t (p.index t) A := by
  intro i hi lt
  have := (Nat.mod_le i p.step).trans_lt lt
  exact (this.ne hi.2).elim

theorem locate (pos : 0 < p.work) (hi : i < p.work) : ∃ t : p.Id, Active t i := by
  obtain ⟨t,e⟩ := p.covers (Nat.mod_lt i (p.step_pos pos))
  exact ⟨t,hi,e.symm⟩

theorem covers (pos : 0 < p.work) (hj : j < p.width*p.count) :
    ∃ t : p.Id, g.write t (.heap 6 j) := by
  obtain ⟨i,hi,own⟩ := g.cover j hj
  obtain ⟨t,h⟩ := locate pos hi
  exact ⟨t,i,h,own⟩

theorem permission {P : Machine p.Id} (h : g.write t l) :
    Block.writable P 1 l ∧ ¬ro 1 l := by
  obtain ⟨i,hi,hl⟩ := h
  rcases g.writable i hi.1 l hl with ⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨j,_,rfl⟩ <;>
    exact ⟨rfl,by intro no;cases no⟩

theorem unique (hw : g.write t l) (hr : g.read u l) : t = u := by
  rcases hr with hr|hr
  · obtain ⟨i,h,h'⟩ := hw
    rcases g.writable i h.1 l h' with ⟨j,rfl⟩ | ⟨j,rfl⟩ | ⟨j,_,rfl⟩ <;> cases hr
  obtain ⟨i,hi,h⟩ := hw
  obtain ⟨j,hj,k⟩ := hr
  obtain rfl := g.separate _ hi.1 _ hj.1 _ h k
  exact p.injective (hi.2.symm.trans hj.2)

theorem initialAccess (A : Mem) (t : p.Id) : Accesses A A (g.read t) :=
  ⟨fun _ => Or.inl,fun _ _ => rfl⟩

theorem Active.earlier {j : ℕ} (hi : Active t i) (hj : Active t j) (lt : j < i+p.step) (e : j ≠ i) :
    j < i := by
  by_contra! ge
  have ne : j/p.step ≠ i/p.step := by
    intro eq
    have t1 := Nat.mod_add_div j p.step
    rw [eq,hj.2,← hi.2,Nat.mod_add_div] at t1
    exact e t1.symm
  have le : i/p.step ≤ j/p.step := Nat.div_le_div_right ge
  have le' := Nat.mul_le_mul_left p.step (show i/p.step+1 ≤ j/p.step by omega)
  rw [Nat.mul_succ] at le'
  have v := Nat.mod_add_div j p.step
  rw [hj.2,← hi.2] at v
  have := Nat.mod_add_div i p.step
  omega

theorem advance (hi : Active t i) (cur : g.Done f status t i M)
    (hit : ∀ l, g.owns i l → Goal p f status l (N l))
    (frame : ∀ l, ¬g.owns i l → M l = N l) :
    g.Done f status t (i+p.step) N := by
  intro j hj lt loc owns
  by_cases e : j = i
  · subst j;exact hit loc owns
  have b := hi.earlier hj lt e
  rw [← frame loc (fun h => e (g.separate _ hj.1 _ hi.1 loc owns h))]
  exact cur j hj b loc owns

/-- A bijection can describe either a gather or a scatter. -/
def permute (dst : ℕ → ℕ)
    (inj : ∀ {i j}, i < p.work → j < p.work → dst i = dst j → i = j)
    (sur : ∀ j < p.count, ∃ i < p.work, dst i = j) : Jobs p where
  owns i := bytes 6 (p.width * dst i) p.width
  writable _ _ _ h := by obtain ⟨_,_,rfl⟩ := h; exact .inl ⟨_,rfl⟩
  separate i hi j hj _ h k := inj hi hj (bytes.unique h k)
  cover j hj := by
    have pos : 0 < p.width := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hj
    have b : j/p.width < p.count := (Nat.div_lt_iff_lt_mul pos).mpr (by rwa [Nat.mul_comm])
    obtain ⟨i,hi,e⟩ := sur _ b
    exact ⟨i,hi,j%p.width,Nat.mod_lt _ pos,by rw [e,Nat.div_add_mod]⟩

def linear (count : p.work = p.count) : Jobs p :=
  permute id (fun _ _ e => e) (fun j hj => ⟨j,count.symm ▸ hj,rfl⟩)

theorem publish {k : ℕ} {v : ℕ} (hk : k < p.count)
    (value : v % 2^(8*p.width) = (p.output f).get k) (M : Mem) :
    ∀ l, bytes 6 (p.width*k) p.width l → Goal p f status l
        (Word.put M 6 (p.width*k) p.width v l) := by
  rintro _ ⟨b,hb,rfl⟩ _
  refine ((Word.stored M 6 (p.width*k) p.width v).2 b hb).trans ?_
  rw [value,← Buffer.byte (v:=p.output f) hk hb]
  rfl

end Jobs
end SigabaNeo.Lattices.GPU.Runtime

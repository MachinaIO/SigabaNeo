import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WordOrder
import SigabaNeoStd.GPU.PTX.Block.Layout

/-! # Private word arrays of an arbitrary PTX thread -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Depot

open PtxSym PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

structure Frame where
  name : String
  base : ℕ
  words : ℕ

abbrev Threads (n m : ℕ) := Fin n × Fin m

variable {blocks lanes : ℕ} {e : Env Reg Loc}

structure Frame.In (f : Frame) (e : Env Reg Loc) (t : Threads blocks lanes) : Prop where
  room : f.base+4*f.words < 2^64
  locate : ∀ al n, n < 4*f.words → 4 % al = 0 → n % al = 0 →
    e.locate (.sp .local) al (f.base+n) = some (.byte f.name (some (t.1,some t.2)) n)

variable {f g : Frame} {s t : Threads blocks lanes} {a b i j k n v w : ℕ}
  {m M N : Mem} {R : WriteSet} {l : Loc}

/-- Byte `i` of the frame of the thread with CTA `c` and index `p`. -/
def cell (f : Frame) (c p i : ℕ) : Loc := .byte f.name (some (c,some p)) i

/-- Byte `i` of the frame of thread `t`. -/
def byte (f : Frame) (t : Threads blocks lanes) (i : ℕ) : Loc := cell f t.1.val t.2.val i

/-- The four bytes of word `i` of the frame of thread `t`. -/
def field (f : Frame) (t : Threads blocks lanes) (i : ℕ) : WriteSet :=
  fun l => ∃ j < 4, l = byte f t (4*i+j)

/-- The `k` words from word `a` of the frame of thread `t`. -/
def region (f : Frame) (t : Threads blocks lanes) (a k : ℕ) : WriteSet :=
  fun l => ∃ i < k, field f t (a+i) l

/-- The whole frame of thread `t`. -/
def whole (f : Frame) (t : Threads blocks lanes) : WriteSet := region f t 0 f.words

/-- The `k` words from word `a` of the frame in every thread. -/
def band (f : Frame) (a k : ℕ) : WriteSet :=
  fun l => ∃ c p i, 4*a ≤ i ∧ i < 4*a+4*k ∧ l = cell f c p i

/-- A byte of thread-private `.local` memory. -/
def Private (l : Loc) := ∃ name c p i, l = .byte name (some (c,some p)) i

/-! ## Ownership -/

theorem field.region (h : field f t (a+i) l) (hi : i < k) : region f t a k l := ⟨i,hi,h⟩

theorem region.whole (h : region f t a k l) (hk : a+k ≤ f.words) : whole f t l := by
  obtain ⟨i,hi,e⟩ := h
  exact ⟨a+i,by omega,by rwa [Nat.zero_add]⟩

theorem field.whole (h : field f t a l) (ha : a < f.words) : whole f t l :=
  ⟨a,ha,by rwa [Nat.zero_add]⟩

theorem region.band (h : region f t a k l) : band f a k l := by
  obtain ⟨i,hi,j,hj,rfl⟩ := h
  exact ⟨_,_,_,by omega,by omega,rfl⟩

theorem inside (hi : i < k) (hj : j < 4) : region f t a k (byte f t (4*(a+i)+j)) :=
  ⟨i,hi,j,hj,rfl⟩

/-- A byte of two words lies in one frame, one thread and one word. -/
theorem field.unique (hs : field f s a l) (ht : field g t b l) :
    f.name = g.name ∧ s = t ∧ a = b := by
  obtain ⟨p,hp,rfl⟩ := hs
  obtain ⟨q,hq,e⟩ := ht
  obtain ⟨e₁,e₂,e₃⟩ := Loc.byte.inj e
  obtain ⟨e₄,e₅⟩ := Prod.mk.inj (Option.some.inj e₂)
  exact ⟨e₁,Prod.ext (Fin.ext e₄) (Fin.ext (Option.some.inj e₅)),by omega⟩

/-- Distinct words of a frame occupy distinct bytes. -/
theorem apart (ha : field f t a l) (hb : field f t b l) : a = b := (ha.unique hb).2.2

/-- No other thread owns a byte of a word, in this frame or in another. -/
theorem field.thread (hs : field f s a l) (ht : field g t b l) : s = t := (hs.unique ht).2.1

/-- The words of different frames do not share a byte. -/
theorem field.frame (hs : field f s a l) (ne : f.name ≠ g.name) : ¬field g t b l :=
  fun ht => ne (hs.unique ht).1

theorem region.thread {k' : ℕ} (hs : region f s a k l) (ht : region g t b k' l) : s = t := by
  obtain ⟨_,_,p⟩ := hs
  obtain ⟨_,_,q⟩ := ht
  exact p.thread q

theorem region.frame {k' : ℕ} (hs : region f s a k l) (ne : f.name ≠ g.name) :
    ¬region g t b k' l := by
  rintro ⟨_,_,q⟩
  obtain ⟨_,_,p⟩ := hs
  exact p.frame ne q

/-- Arrays of one frame that do not overlap share no byte, in any pair of threads. -/
theorem region.apart {k' : ℕ} (hs : region f s a k l) (far : a+k ≤ b ∨ b+k' ≤ a) :
    ¬region f t b k' l := by
  rintro ⟨q,hq,e⟩
  obtain ⟨p,hp,h⟩ := hs
  have := (h.unique e).2.2
  omega

theorem whole.thread (hs : whole f s l) (ht : whole g t l) : s = t := region.thread hs ht

theorem field.private (h : field f t a l) : Private l := by
  obtain ⟨j,_,rfl⟩ := h
  exact ⟨_,_,_,_,rfl⟩

theorem region.private (h : region f t a k l) : Private l := by
  obtain ⟨_,_,e⟩ := h
  exact e.private

theorem band.private (h : band f a k l) : Private l := by
  obtain ⟨_,_,_,_,_,rfl⟩ := h
  exact ⟨_,_,_,_,rfl⟩

/-- Private memory is no byte of a device allocation. -/
theorem Private.alloc (h : Private l) (q r : ℕ) : l ≠ .heap q r := by
  obtain ⟨_,_,_,_,rfl⟩ := h
  intro e
  cases e

/-- Private memory is no byte of a parameter or of a global variable. -/
theorem Private.param (h : Private l) (name : String) (r : ℕ) : l ≠ .byte name none r := by
  obtain ⟨_,_,_,_,rfl⟩ := h
  intro e
  cases e

/-- Private memory is no byte of the shared memory of a CTA. -/
theorem Private.shared (h : Private l) (name : String) (c r : ℕ) :
    l ≠ .byte name (some (c,none)) r := by
  obtain ⟨_,_,_,_,rfl⟩ := h
  intro e
  cases e

theorem elems (hf : f.In e t) (ha : a < f.words) :
    e.elems (.sp .local) 4 1 (f.base+4*a) =
      some [(List.range 4).map fun j => byte f t (4*a+j)] := by
  refine PtxSym.Block.elems (f := fun j => byte f t (4*a+j)) ?_ ?_
  · exact hf.locate 4 (4*a) (by omega) (by decide) (by omega)
  · intro j hj
    rw [Nat.add_assoc]
    exact hf.locate 1 (4*a+j) (by omega) (by decide) (Nat.mod_one _)

/-! ## Words -/

/-- The memory holds word `w` in word `a` of the frame of thread `t`. -/
def Word (f : Frame) (t : Threads blocks lanes) (a w : ℕ) (M : Mem) :=
  ∀ j < 4, M (byte f t (4*a+j)) = .num (bits w (8*j) 8)

/-- A word depends only on its own bytes. -/
theorem Word.same (h : Word f t a w M) (e : ∀ l, field f t a l → N l = M l) :
    Word f t a w N :=
  fun j hj => (e _ ⟨j,hj,rfl⟩).trans (h j hj)

/-- A load of a word of the frame, from the bytes that the memory holds. -/
theorem get (hf : f.In e t) (ha : a < f.words) (hR : ∀ l, field f t a l → R l) (hw : w < 2^32)
    (hM : Word f t a w M) :
    Load e R M (.sp .local) 4 (f.base+4*a) w :=
  Load.of_map (elems hf ha) (fun j hj => hR _ ⟨j,hj,rfl⟩) hw hM

/-- A store of a word of the frame, from the bytes that the final memory holds. -/
theorem put (hf : f.In e t) (ha : a < f.words) (hN : Word f t a (w % 2^32) N) :
    Store e N (.sp .local) 4 (f.base+4*a) w
      (field f t a) := by
  apply Store.of_map (elems hf ha) _ (fun _ => Iff.rfl)
  · intro j hj
    exact hN j hj
  · intro p q h
    exact Nat.add_left_cancel (Loc.byte.inj h).2.2

/-! ## Arrays -/

/-- The memory holds the `k` words of `v` from word `a` of the frame of thread `t`. -/
def Holds (f : Frame) (t : Threads blocks lanes) (a k v : ℕ) (M : Mem) :=
  ∀ i < k, Word f t (a+i) (Fixed.word v i) M

/-- An array depends only on its own bytes. -/
theorem Holds.same (h : Holds f t a k v M) (e : ∀ l, region f t a k l → N l = M l) :
    Holds f t a k v N :=
  fun i hi j hj => (e _ (inside hi hj)).trans (h i hi j hj)

/-- A shorter array of the same value starts at the same word. -/
theorem Holds.take {k' : ℕ} (h : Holds f t a k v M) (hk : k' ≤ k) : Holds f t a k' v M :=
  fun i hi => h i (by omega)

/-- Each word of an array that the memory holds can be loaded. -/
theorem Holds.load (h : Holds f t a k v M) (hf : f.In e t) (hk : a+k ≤ f.words)
    (hR : ∀ l, region f t a k l → R l) (hi : i < k) :
    Load e R M (.sp .local) 4 (f.base+4*a+4*i)
      (Fixed.word v i) := by
  rw [Nat.add_assoc,← Nat.mul_add]
  exact get hf (by omega) (fun _ e => hR _ ⟨i,hi,e⟩) (Nat.mod_lt _ (by decide)) (h i hi)

/-- Each word of an array that the final memory holds can be stored. -/
theorem Holds.store (h : Holds f t a k v N) (hf : f.In e t) (hk : a+k ≤ f.words) (hi : i < k)
    (hw : w % 2^32 = Fixed.word v i) :
    Store e N (.sp .local) 4 (f.base+4*a+4*i) w
      (field f t (a+i)) := by
  rw [Nat.add_assoc,← Nat.mul_add]
  exact put hf (by omega) (hw ▸ h i hi)

/-! ## The memory that holds an array in every thread -/

/-- The memory `m` with the `k` words of `v c p` from word `a` of the frame of the thread
with CTA `c` and index `p`, for every such thread. -/
def image (f : Frame) (a k : ℕ) (v : ℕ → ℕ → ℕ) (m : Mem) : Mem
  | l@(.byte name (some (c,some p)) i) =>
    if name = f.name ∧ 4*a ≤ i ∧ i < 4*a+4*k then
      .num (bits (Fixed.word (v c p) (i/4-a)) (8*(i%4)) 8)
    else m l
  | l => m l

variable {V : ℕ → ℕ → ℕ}

theorem image_at (hi : i < k) (hj : j < 4) :
    image f a k V m (byte f t (4*(a+i)+j)) =
      .num (bits (Fixed.word (V t.1.val t.2.val) i) (8*j) 8) := by
  simp [image,byte,cell,show 4*a ≤ 4*(a+i)+j by omega,show 4*(a+i)+j < 4*a+4*k by omega,
    show (4*(a+i)+j)/4-a = i by omega,show (4*(a+i)+j)%4 = j by omega]

/-- The extended memory holds the array of every thread. -/
theorem holds (f : Frame) (t : Threads blocks lanes) (a k : ℕ) (V : ℕ → ℕ → ℕ) (m : Mem) :
    Holds f t a k (V t.1.val t.2.val) (image f a k V m) :=
  fun _ hi _ hj => image_at hi hj

/-- Outside the array of every thread the extended memory is the memory it extends. -/
theorem outside (f : Frame) (a k : ℕ) (V : ℕ → ℕ → ℕ) (m : Mem) (l : Loc)
    (e : ¬band f a k l) : image f a k V m l = m l := by
  cases l with
  | byte name idx i =>
    rcases idx with _|⟨c,_|p⟩ <;> try rfl
    simp only [image]
    split
    · rename_i h
      exact False.elim (e ⟨c,p,i,h.2.1,h.2.2,by rw [cell,h.1]⟩)
    · rfl
  | _ => rfl

/-- Only private memory changes. -/
theorem image_public (f : Frame) (a k : ℕ) (V : ℕ → ℕ → ℕ) (m : Mem) (e : ¬Private l) :
    image f a k V m l = m l :=
  outside f a k V m l fun h => e h.private

/-- A band meets the frame of a thread in the array of that thread. -/
theorem band.region (h : band f a k l) (hl : whole g t l) :
    region f t a k l := by
  obtain ⟨c,p,i,h₁,h₂,rfl⟩ := h
  obtain ⟨q,_,r,hr,e⟩ := hl
  obtain ⟨_,e₂,e₃⟩ := Loc.byte.inj e
  refine ⟨i/4-a,by omega,i%4,by omega,?_⟩
  rw [byte,cell,cell,e₂]
  exact congrArg _ (by omega)

/-- Bands of one frame that do not overlap share no byte. -/
theorem band.apart {k' : ℕ} (h : band f a k l) (far : a+k ≤ b ∨ b+k' ≤ a) : ¬band f b k' l := by
  rintro ⟨_,_,q,h₁,h₂,e⟩
  obtain ⟨_,_,p,h₃,h₄,rfl⟩ := h
  have := (Loc.byte.inj e).2.2
  omega

/-- Bands of different frames share no byte. -/
theorem band.frame {k' : ℕ} (h : band f a k l) (ne : f.name ≠ g.name) : ¬band g b k' l := by
  rintro ⟨_,_,_,_,_,e⟩
  obtain ⟨_,_,_,_,_,rfl⟩ := h
  exact ne (Loc.byte.inj e).1

/-- An array survives the extension by a disjoint array of the same frame. -/
theorem Holds.far {k' : ℕ} (h : Holds f t a k v m) (far : a+k ≤ b ∨ b+k' ≤ a)
    (V : ℕ → ℕ → ℕ) : Holds f t a k v (image f b k' V m) := by
  intro i hi j hj
  rw [outside _ _ _ _ _ _ ((inside (t := t) hi hj).band.apart far)]
  exact h i hi j hj

/-- An array survives the extension by an array of another frame. -/
theorem Holds.other {k' : ℕ} (h : Holds f t a k v m) (ne : f.name ≠ g.name)
    (V : ℕ → ℕ → ℕ) : Holds f t a k v (image g b k' V m) := by
  intro i hi j hj
  rw [outside _ _ _ _ _ _ ((inside (t := t) hi hj).band.frame ne)]
  exact h i hi j hj

/-- An array survives any change of memory that is not private. -/
theorem Holds.public (h : Holds f t a k v M) (e : ∀ l, Private l → N l = M l) :
    Holds f t a k v N :=
  h.same fun _ r => e _ r.private

theorem arrays (c : Lex.Site) (hf : f.In e t) {p q : ℕ}
    (left : Holds f t a c.size p M) (right : Holds f t b c.size q M)
    (ha : a+c.size ≤ f.words) (hb : b+c.size ≤ f.words)
    (hR : ∀ l, region f t a c.size l ∨ region f t b c.size l → R l) :
    Lex.Arrays c e R M p q
      (f.base+4*a) (f.base+4*b) := by
  have := hf.room
  exact ⟨by omega,by omega,
    fun _ hi => left.load hf ha (fun _ h => hR _ (.inl h)) hi,
    fun _ hi => right.load hf hb (fun _ h => hR _ (.inr h)) hi⟩


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Depot

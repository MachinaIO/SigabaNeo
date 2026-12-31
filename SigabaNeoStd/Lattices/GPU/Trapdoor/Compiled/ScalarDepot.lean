import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Memory
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WordSites

/-!
# The private local frames of the three scalar call sites

`white_kernel` inlines the scalar sampler once and `gadget_kernel` inlines it twice. Each
copy keeps five word arrays in a 144-byte `.local` variable of its thread: the numerator
in words 0 to 7, the denominator in words 8 to 15, the quotient in words 16 to 23, the
threshold in words 24 to 29 and the coin in words 30 to 35. Word `a` is the four bytes
from `4*a`. The frame of `white_kernel` is `__local_depot1` at 786432. The two frames of
`gadget_kernel` are `__local_depot1` at 1572864 and `__local_depot1@6` at 1835008.

This file gives the bytes of a word of a frame of an arbitrary thread, shows that they
belong to that thread alone, states what a memory must hold for a word or an array to be
read or stored, gives the memory that extends an arbitrary one by an array in every
thread, and derives the operands of the comparison loops.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Scalar.Depot
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- A 144-byte `.local` variable and its address in the `.local` space. -/
structure Frame where
  name : String
  base : ℕ

/-- The frame of the scalar sampler in `white_kernel`. -/
def white : Frame := ⟨"__local_depot1",786432⟩
/-- The frame of the first scalar sampler in `gadget_kernel`. -/
def gadgetA : Frame := ⟨"__local_depot1",1572864⟩
/-- The frame of the second scalar sampler in `gadget_kernel`. -/
def gadgetB : Frame := ⟨"__local_depot1@6",1835008⟩

/-- The number of words of a frame. -/
def words := 36

/-- The first words of the five arrays. -/
def numWord := 0
def denWord := 8
def quoWord := 16
def cutWord := 24
def coinWord := 30

/-- The kernel declares the frame: every aligned byte of it is addressable in every
thread and names the byte of that thread. -/
structure Frame.In (f : Frame) (d : KDecoded) : Prop where
  room : f.base+144 < 2^64
  locate : ∀ c t al n, n < 144 → 4 % al = 0 → n % al = 0 →
    (d.vars 0).locate c t .local al (f.base+n) = some (.byte f.name (some (c,some t)) n)

theorem white_in : white.In white_kernel := by
  have vs : (white_kernel.vars 0).vars.filter (·.space == .local) =
      [⟨"__local_depot1",.local,786432,144,4,[]⟩] := rfl
  refine ⟨by decide,?_⟩
  intro c t al n hn ha hu
  simp [Vars.locate,vs,white,ha,hu,show 786432+n < 786432+144 by omega]

theorem gadgetA_in : gadgetA.In gadget_kernel := by
  have vs : (gadget_kernel.vars 0).vars.filter (·.space == .local) =
      [⟨"__local_depot1",.local,1572864,144,4,[]⟩,
       ⟨"__local_depot1@6",.local,1835008,144,4,[]⟩] := rfl
  refine ⟨by decide,?_⟩
  intro c t al n hn ha hu
  simp [Vars.locate,vs,gadgetA,ha,hu,show 1572864+n < 1572864+144 by omega]

theorem gadgetB_in : gadgetB.In gadget_kernel := by
  have vs : (gadget_kernel.vars 0).vars.filter (·.space == .local) =
      [⟨"__local_depot1",.local,1572864,144,4,[]⟩,
       ⟨"__local_depot1@6",.local,1835008,144,4,[]⟩] := rfl
  refine ⟨by decide,?_⟩
  intro c t al n hn ha hu
  simp [Vars.locate,vs,gadgetB,ha,hu,show ¬1835008+n < 1572864+144 by omega,
    show 1835008+n < 1835008+144 by omega]

/-- The two frames of `gadget_kernel` are different variables. -/
theorem gadget_names : gadgetA.name ≠ gadgetB.name := by decide

variable {lanes x y z : ℕ} {args : List ℕ} {heap : List Alloc} {d : KDecoded}
variable {f g : Frame} {s t : Lanes lanes x y z} {a b i j k n v w : ℕ}
  {m M N : Mem} {R : WriteSet} {l : Loc}

/-- Byte `i` of the frame of the thread with CTA `c` and index `p`. -/
def cell (f : Frame) (c p i : ℕ) : Loc := .byte f.name (some (c,some p)) i

/-- Byte `i` of the frame of thread `t`. -/
def byte (f : Frame) (t : Lanes lanes x y z) (i : ℕ) : Loc := cell f t.1.val t.2.val i

/-- The four bytes of word `i` of the frame of thread `t`. -/
def field (f : Frame) (t : Lanes lanes x y z) (i : ℕ) : WriteSet :=
  fun l => ∃ j < 4, l = byte f t (4*i+j)

/-- The `k` words from word `a` of the frame of thread `t`. -/
def region (f : Frame) (t : Lanes lanes x y z) (a k : ℕ) : WriteSet :=
  fun l => ∃ i < k, field f t (a+i) l

/-- The whole frame of thread `t`. -/
def whole (f : Frame) (t : Lanes lanes x y z) : WriteSet := region f t 0 words

/-- The `k` words from word `a` of the frame in every thread. -/
def band (f : Frame) (a k : ℕ) : WriteSet :=
  fun l => ∃ c p i, 4*a ≤ i ∧ i < 4*a+4*k ∧ l = cell f c p i

/-- A byte of thread-private `.local` memory. -/
def Private (l : Loc) := ∃ name c p i, l = .byte name (some (c,some p)) i

/-! ## Ownership -/

theorem field.region (h : field f t (a+i) l) (hi : i < k) : region f t a k l := ⟨i,hi,h⟩

theorem region.whole (h : region f t a k l) (hk : a+k ≤ words) : whole f t l := by
  obtain ⟨i,hi,e⟩ := h
  exact ⟨a+i,by omega,by rwa [Nat.zero_add]⟩

theorem field.whole (h : field f t a l) (ha : a < words) : whole f t l :=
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

/-- Private memory lies outside every caller buffer. -/
theorem Private.outside (h : Private l) (p : Buffer) : p.outside l := fun _ => h.alloc _ _

/-- A word of a frame is no word of a caller buffer. -/
theorem field.buffer (h : field f t a l) (p : Buffer) (w i : ℕ) : ¬p.field w i l :=
  fun e => Buffer.apart e (h.private.outside p)

/-! ## Addresses -/

/-- Every aligned word of the frame is addressable in every thread. -/
theorem elems (hf : f.In d) (t : Lanes lanes x y z) (ha : a < words) :
    (((shape lanes x y z args heap).prog d).env t).elems (.sp .local) 4 1 (f.base+4*a) =
      some [(List.range 4).map fun j => byte f t (4*a+j)] := by
  refine PtxSym.Block.elems (f := fun j => byte f t (4*a+j)) ?_ ?_
  · exact hf.locate _ _ 4 (4*a) (by unfold words at ha;omega) (by decide) (by omega)
  · intro j hj
    rw [Nat.add_assoc]
    exact hf.locate _ _ 1 (4*a+j) (by unfold words at ha;omega) (by decide) (Nat.mod_one _)

/-! ## Words -/

/-- The memory holds word `w` in word `a` of the frame of thread `t`. -/
def Word (f : Frame) (t : Lanes lanes x y z) (a w : ℕ) (M : Mem) :=
  ∀ j < 4, M (byte f t (4*a+j)) = .num (bits w (8*j) 8)

/-- A word depends only on its own bytes. -/
theorem Word.same (h : Word f t a w M) (e : ∀ l, field f t a l → N l = M l) :
    Word f t a w N :=
  fun j hj => (e _ ⟨j,hj,rfl⟩).trans (h j hj)

/-- A load of a word of the frame, from the bytes that the memory holds. -/
theorem get (hf : f.In d) (ha : a < words) (hR : ∀ l, field f t a l → R l) (hw : w < 2^32)
    (hM : Word f t a w M) :
    Load (((shape lanes x y z args heap).prog d).env t) R M (.sp .local) 4 (f.base+4*a) w :=
  Load.of_map (elems hf t ha) (fun j hj => hR _ ⟨j,hj,rfl⟩) hw hM

/-- A store of a word of the frame, from the bytes that the final memory holds. -/
theorem put (hf : f.In d) (ha : a < words) (hN : Word f t a (w % 2^32) N) :
    Store (((shape lanes x y z args heap).prog d).env t) N (.sp .local) 4 (f.base+4*a) w
      (field f t a) := by
  apply Store.of_map (elems hf t ha) _ (fun _ => Iff.rfl)
  · intro j hj
    exact hN j hj
  · intro p q h
    exact Nat.add_left_cancel (Loc.byte.inj h).2.2

/-! ## Arrays -/

/-- The memory holds the `k` words of `v` from word `a` of the frame of thread `t`. -/
def Holds (f : Frame) (t : Lanes lanes x y z) (a k v : ℕ) (M : Mem) :=
  ∀ i < k, Word f t (a+i) (Fixed.word v i) M

/-- An array depends only on its own bytes. -/
theorem Holds.same (h : Holds f t a k v M) (e : ∀ l, region f t a k l → N l = M l) :
    Holds f t a k v N :=
  fun i hi j hj => (e _ (inside hi hj)).trans (h i hi j hj)

/-- A shorter array of the same value starts at the same word. -/
theorem Holds.take {k' : ℕ} (h : Holds f t a k v M) (hk : k' ≤ k) : Holds f t a k' v M :=
  fun i hi => h i (by omega)

/-- Each word of an array that the memory holds can be loaded. -/
theorem Holds.load (h : Holds f t a k v M) (hf : f.In d) (hk : a+k ≤ words)
    (hR : ∀ l, region f t a k l → R l) (hi : i < k) :
    Load (((shape lanes x y z args heap).prog d).env t) R M (.sp .local) 4 (f.base+4*a+4*i)
      (Fixed.word v i) := by
  rw [Nat.add_assoc,← Nat.mul_add]
  exact get hf (by omega) (fun _ e => hR _ ⟨i,hi,e⟩) (Nat.mod_lt _ (by decide)) (h i hi)

/-- Each word of an array that the final memory holds can be stored. -/
theorem Holds.store (h : Holds f t a k v N) (hf : f.In d) (hk : a+k ≤ words) (hi : i < k)
    (hw : w % 2^32 = Fixed.word v i) :
    Store (((shape lanes x y z args heap).prog d).env t) N (.sp .local) 4 (f.base+4*a+4*i) w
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
theorem holds (f : Frame) (t : Lanes lanes x y z) (a k : ℕ) (V : ℕ → ℕ → ℕ) (m : Mem) :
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

/-! ## The five arrays of the scalar sampler -/

/-- The values of the five arrays in each thread. -/
structure Values where
  num : ℕ → ℕ → ℕ
  den : ℕ → ℕ → ℕ
  quo : ℕ → ℕ → ℕ
  cut : ℕ → ℕ → ℕ
  coin : ℕ → ℕ → ℕ

/-- The memory `m` with the five arrays of the frame in every thread. -/
def full (f : Frame) (V : Values) (m : Mem) : Mem :=
  image f numWord 8 V.num (image f denWord 8 V.den (image f quoWord 8 V.quo
    (image f cutWord 6 V.cut (image f coinWord 6 V.coin m))))

/-- The five arrays that a memory holds in the frame of thread `t`. -/
structure Full (f : Frame) (t : Lanes lanes x y z) (V : Values) (M : Mem) : Prop where
  num : Holds f t numWord 8 (V.num t.1.val t.2.val) M
  den : Holds f t denWord 8 (V.den t.1.val t.2.val) M
  quo : Holds f t quoWord 8 (V.quo t.1.val t.2.val) M
  cut : Holds f t cutWord 6 (V.cut t.1.val t.2.val) M
  coin : Holds f t coinWord 6 (V.coin t.1.val t.2.val) M

theorem full_holds (f : Frame) (t : Lanes lanes x y z) (V : Values) (m : Mem) :
    Full f t V (full f V m) := by
  refine ⟨holds _ _ _ _ _ _, ?_,?_,?_,?_⟩
  · exact (holds _ _ _ _ _ _).far (by decide) _
  · exact ((holds _ _ _ _ _ _).far (by decide) _).far (by decide) _
  · exact (((holds _ _ _ _ _ _).far (by decide) _).far (by decide) _).far (by decide) _
  · exact ((((holds _ _ _ _ _ _).far (by decide) _).far (by decide) _).far (by decide) _).far
      (by decide) _

/-- Outside private memory the five arrays change nothing. -/
theorem full_public (f : Frame) (V : Values) (m : Mem) (e : ¬Private l) :
    full f V m l = m l := by
  unfold full
  rw [image_public _ _ _ _ _ e,image_public _ _ _ _ _ e,image_public _ _ _ _ _ e,
    image_public _ _ _ _ _ e,image_public _ _ _ _ _ e]

/-- Outside the frame in every thread the five arrays change nothing. -/
theorem full_outside (f : Frame) (V : Values) (m : Mem) (e : ¬band f 0 words l) :
    full f V m l = m l := by
  have wide {a k : ℕ} (h : a+k ≤ words) : ¬band f a k l := by
    rintro ⟨c,p,i,h₁,h₂,rfl⟩
    exact e ⟨c,p,i,by omega,by omega,rfl⟩
  unfold full
  rw [outside _ _ _ _ _ _ (wide (by decide)),outside _ _ _ _ _ _ (wide (by decide)),
    outside _ _ _ _ _ _ (wide (by decide)),outside _ _ _ _ _ _ (wide (by decide)),
    outside _ _ _ _ _ _ (wide (by decide))]

/-- The five arrays survive the five arrays of another frame. -/
theorem Full.other {V U : Values} (h : Full f t V m) (ne : f.name ≠ g.name) :
    Full f t V (full g U m) := by
  have keep {a k v : ℕ} (e : Holds f t a k v m) : Holds f t a k v (full g U m) :=
    ((((e.other ne _).other ne _).other ne _).other ne _).other ne _
  exact ⟨keep h.num,keep h.den,keep h.quo,keep h.cut,keep h.coin⟩

/-! ## Operands of the comparison loops -/

/-- A comparison loop reads the arrays from words `a` and `b` of the frame. -/
theorem arrays (c : Lex.Site) (hf : f.In d) {p q : ℕ}
    (left : Holds f t a c.size p M) (right : Holds f t b c.size q M)
    (ha : a+c.size ≤ words) (hb : b+c.size ≤ words)
    (hR : ∀ l, region f t a c.size l ∨ region f t b c.size l → R l) :
    Lex.Arrays c (((shape lanes x y z args heap).prog d).env t) R M p q
      (f.base+4*a) (f.base+4*b) := by
  have := hf.room
  unfold words at ha hb
  exact ⟨by omega,by omega,
    fun _ hi => left.load hf ha (fun _ h => hR _ (.inl h)) hi,
    fun _ hi => right.load hf hb (fun _ h => hR _ (.inr h)) hi⟩

/-- The eight-word loops compare the numerator with the denominator. -/
theorem ratio (c : Lex.Site) (hc : c.size = 8) (hf : f.In d) {p q : ℕ}
    (num : Holds f t numWord 8 p M) (den : Holds f t denWord 8 q M)
    (hR : ∀ l, region f t numWord 8 l ∨ region f t denWord 8 l → R l) :
    Lex.Arrays c (((shape lanes x y z args heap).prog d).env t) R M p q
      f.base (f.base+32) :=
  arrays (a := numWord) (b := denWord) c hf (hc ▸ num) (hc ▸ den) (by rw [hc];decide)
    (by rw [hc];decide) (by rw [hc];exact hR)

/-- The six-word loops compare the coin with the threshold. -/
theorem toss (c : Lex.Site) (hc : c.size = 6) (hf : f.In d) {p q : ℕ}
    (coin : Holds f t coinWord 6 p M) (cut : Holds f t cutWord 6 q M)
    (hR : ∀ l, region f t coinWord 6 l ∨ region f t cutWord 6 l → R l) :
    Lex.Arrays c (((shape lanes x y z args heap).prog d).env t) R M p q
      (f.base+120) (f.base+96) :=
  arrays (a := coinWord) (b := cutWord) c hf (hc ▸ coin) (hc ▸ cut) (by rw [hc];decide)
    (by rw [hc];decide) (by rw [hc];exact hR)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Scalar.Depot

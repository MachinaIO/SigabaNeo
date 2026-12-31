import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillBoundsStack
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WordSites

/-!
# The three six-word comparison arrays in the local frame of decision_refill_kernel

After the two eight-word endpoint arrays, the 136-byte local frame of the leader holds
three arrays of six words: the comparison coin in bytes 64 to 87, the cutoff of the upper
endpoint in bytes 88 to 111 and the cutoff of the lower endpoint in bytes 112 to 135.
Word `k` of the frame is the four bytes from `4*k`, so the arrays start at words 16, 22
and 28. This file states what a memory must hold for an array to be read, gives the
memory that extends an arbitrary one by an array, and derives the operands of the two
comparison loops at instructions 2578 and 4052.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill.Arrays
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Bounds (Stack.name Stack.byte Stack.field Stack.elems Stack.image Stack.both
  Stack.outside Stack.apart)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {σ : Shape} {radix width : ℕ} {key draw work : Buffer} {k : ℕ} {heap : List Alloc}
variable {a b i j v w x y : ℕ} {m M N : Mem} {R : WriteSet} {l : Loc}

/-- The first words of the coin and of the two cutoffs in the frame. -/
def coinWord := 16
def lowWord := 22
def highWord := 28

/-- The addresses that registers 4, 6, 7 and 8 hold. -/
def base := 1572864
def coinAddr := 1572928
def lowAddr := 1572952
def highAddr := 1572976

/-- The six words of the frame from word `a`. -/
def region (a : ℕ) (l : Loc) := ∃ i < 6, Stack.field (a+i) l

/-- The memory holds word `w` in word `a` of the frame. -/
def Word (a w : ℕ) (M : Mem) :=
  ∀ j < 4, M (Stack.byte (4*a+j)) = .num (bits w (8*j) 8)

/-- The memory holds the six words of `v` from word `a` of the frame. -/
def Holds (a v : ℕ) (M : Mem) := ∀ i < 6, Word (a+i) (Fixed.word v i) M

/-- The memory `m` with the six words of `v` from word `a` of the frame. -/
def six (a v : ℕ) (m : Mem) : Mem
  | l@(.byte n (some (0,some 0)) i) =>
    if n = Stack.name ∧ 4*a ≤ i ∧ i < 4*a+24 then
      .num (bits (Fixed.word v (i/4-a)) (8*(i%4)) 8)
    else m l
  | l => m l

/-- A store of a word of the frame, from the bytes that the final memory holds. -/
theorem put (σ : Shape) (radix width : ℕ) (key draw work : Buffer) (k : ℕ) (heap : List Alloc)
    (ha : a < 34)
    (hN : Word a (w % 2^32) N) :
    Store ((σ.machine radix width key draw work k heap).env headLane) N (.sp .local) 4 (base+4*a) w
      (Stack.field a) := by
  apply Store.of_map (Stack.elems σ radix width key draw work k heap ha) _ (fun _ => Iff.rfl)
  · intro j hj
    exact hN j hj
  · intro p q h
    exact Nat.add_left_cancel (Loc.byte.inj h).2.2

/-- A load of a word of the frame, from the bytes that the memory holds. -/
theorem get (σ : Shape) (radix width : ℕ) (key draw work : Buffer) (k : ℕ) (heap : List Alloc)
    (ha : a < 34)
    (hR : ∀ l, Stack.field a l → R l) (hw : w < 2^32) (hM : Word a w M) :
    Load ((σ.machine radix width key draw work k heap).env headLane) R M (.sp .local) 4 (base+4*a) w
        :=
  Load.of_map (Stack.elems σ radix width key draw work k heap ha) (fun j hj => hR _ ⟨j,hj,rfl⟩) hw
      hM

theorem six_at (hi : i < 6) (hj : j < 4) :
    six a v m (Stack.byte (4*(a+i)+j)) = .num (bits (Fixed.word v i) (8*j) 8) := by
  simp [six,Stack.byte,show 4*a ≤ 4*(a+i)+j by omega,show 4*(a+i)+j < 4*a+24 by omega,
    show (4*(a+i)+j)/4-a = i by omega,show (4*(a+i)+j)%4 = j by omega]

/-- The extended memory holds the array. -/
theorem holds (a v : ℕ) (m : Mem) : Holds a v (six a v m) :=
  fun _ hi _ hj => six_at hi hj

theorem covers (h₁ : 4*a ≤ j) (h₂ : j < 4*a+24) : region a (Stack.byte j) :=
  ⟨j/4-a,by omega,j%4,by omega,congrArg Stack.byte (by omega)⟩

/-- Outside the array the extended memory is the memory it extends. -/
theorem outside (a v : ℕ) (m : Mem) (l : Loc) (e : ¬region a l) : six a v m l = m l := by
  cases l with
  | byte n idx i =>
    rcases idx with _|⟨_|_,_|(_|_)⟩ <;> try rfl
    simp only [six]
    split
    · rename_i h
      exact False.elim (e (h.1.symm ▸ covers h.2.1 h.2.2))
    · rfl
  | _ => rfl

/-- Arrays that start six words apart do not share a byte. -/
theorem apart (h : a+6 ≤ b ∨ b+6 ≤ a) (ha : region a l) : ¬region b l := by
  rintro ⟨q,hq,f⟩
  obtain ⟨p,hp,e⟩ := ha
  have := Stack.apart e f
  omega

/-- The arrays lie above the two endpoint arrays. -/
theorem above (h : 16 ≤ a) (ha : region a l) : ¬Stack.both l := by
  obtain ⟨p,hp,e⟩ := ha
  rintro (⟨q,hq,f⟩|⟨q,hq,f⟩)
  · have := Stack.apart e f
    omega
  · have := Stack.apart e f
    omega

theorem inside (hi : i < 6) (hj : j < 4) : region a (Stack.byte (4*(a+i)+j)) :=
  ⟨i,hi,j,hj,rfl⟩

/-- An array survives the extension by a disjoint array. -/
theorem Holds.six (h : Holds a v m) (far : a+6 ≤ b ∨ b+6 ≤ a) (w : ℕ) :
    Holds a v (six b w m) := by
  intro i hi j hj
  rw [outside _ _ _ _ (apart far (inside hi hj))]
  exact h i hi j hj

/-- An array survives the two endpoint arrays. -/
theorem Holds.image (h : Holds a v m) (ha : 16 ≤ a) (x y : ℕ) :
    Holds a v (Stack.image x y m) := by
  intro i hi j hj
  rw [Stack.outside _ _ _ _ (above ha (inside hi hj))]
  exact h i hi j hj

/-- An array depends only on its own bytes. -/
theorem Holds.same (h : Holds a v M) (e : ∀ l, region a l → N l = M l) : Holds a v N :=
  fun i hi j hj => (e _ (inside hi hj)).trans (h i hi j hj)

/-- Each word of an array that the memory holds can be loaded. -/
theorem Holds.load (σ : Shape) (radix width : ℕ) (key draw work : Buffer) (k : ℕ)
    (heap : List Alloc) (h : Holds a v M)
    (ha : a+6 ≤ 34) (hR : ∀ l, region a l → R l) (hi : i < 6) :
    Load ((σ.machine radix width key draw work k heap).env headLane) R M (.sp .local) 4
        (base+4*a+4*i)
      (Fixed.word v i) := by
  rw [Nat.add_assoc,← Nat.mul_add]
  exact get σ radix width key draw work k heap (by omega) (fun _ f => hR _ ⟨i,hi,f⟩)
    (Nat.mod_lt _ (by decide)) (h i hi)

/-- The two exact comparison loops in either shape. -/
def lowSite (σ : Shape) : Lex.Site := ⟨σ.pc 2578,σ.reg 2282,6,false,σ.pc 2593,6,7⟩

def highSite (σ : Shape) : Lex.Site := ⟨σ.pc 4052,σ.reg 3643,6,false,σ.pc 4066,6,8⟩

theorem lowSite_code (σ : Shape) (radix width : ℕ) :
    Lex.Code (lowSite σ) (σ.kernel radix width).body := by
  cases σ <;> exact ⟨by decide,by decide,by decide,rfl,rfl,rfl,(fun h => by cases h),
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem highSite_code (σ : Shape) (radix width : ℕ) :
    Lex.Code (highSite σ) (σ.kernel radix width).body := by
  cases σ <;> exact ⟨by decide,by decide,by decide,rfl,rfl,rfl,(fun h => by cases h),
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The loop at instruction 2578 reads the coin and the cutoff of the upper endpoint. -/
theorem low (σ : Shape) (radix width : ℕ) (key draw work : Buffer) (k : ℕ) (heap : List Alloc)
    (coin : Holds coinWord x M) (cut : Holds lowWord y M)
    (hR : ∀ l, region coinWord l ∨ region lowWord l → R l) :
    Lex.Arrays (lowSite σ) ((σ.machine radix width key draw work k heap).env headLane) R M x y
      coinAddr lowAddr :=
  ⟨by cases σ <;> decide,by cases σ <;> decide,
    fun _ hi => coin.load σ radix width key draw work k heap (by decide) (fun _ h => hR _ (.inl h))
        (by cases σ <;> exact hi),
    fun _ hi => cut.load σ radix width key draw work k heap (by decide) (fun _ h => hR _ (.inr h))
        (by cases σ <;> exact hi)⟩

/-- The loop at instruction 4052 reads the coin and the cutoff of the lower endpoint. -/
theorem high (σ : Shape) (radix width : ℕ) (key draw work : Buffer) (k : ℕ) (heap : List Alloc)
    (coin : Holds coinWord x M) (cut : Holds highWord y M)
    (hR : ∀ l, region coinWord l ∨ region highWord l → R l) :
    Lex.Arrays (highSite σ) ((σ.machine radix width key draw work k heap).env headLane) R M x y
      coinAddr highAddr :=
  ⟨by cases σ <;> decide,by cases σ <;> decide,
    fun _ hi => coin.load σ radix width key draw work k heap (by decide) (fun _ h => hR _ (.inl h))
        (by cases σ <;> exact hi),
    fun _ hi => cut.load σ radix width key draw work k heap (by decide) (fun _ h => hR _ (.inr h))
        (by cases σ <;> exact hi)⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill.Arrays

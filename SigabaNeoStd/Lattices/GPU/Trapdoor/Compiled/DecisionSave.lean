import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionRequest
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionAdd

/-!
# Instructions 671 to 699 of decision_first_kernel

On a tie the leader saves the request for the second decision. It reloads the
coin and workspace pointers, copies the three coin words into `Work::comparison`
and stores the eleven words of the sum and the eight words of the bound from
its registers. Instruction 700 exits.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst.Save
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {key draw work coins : Buffer} {heap : List Alloc} {f : Data} {a : Request}
  {x y i j : ℕ} {p q e : UInt64} {s : Thread} {M : Mem} {l : Loc}

/-- Index of `Work::comparison` in 64-bit words and of `Work::sum` in 32-bit words. -/
def coinIndex := 701096
def sumIndex := 1402198

/-- Bytes read on the tie path: the arguments and the three coin words. -/
def inputs (coins : Buffer) : WriteSet := fun l => argsOnly l ∨ ∃ i < 3, coins.field 8 i l

/-- The 22 stored fields in program order. -/
def stores (work : Buffer) : List WriteSet :=
  [work.field 8 701096,work.field 8 701097,work.field 8 701098,
    work.field 4 1402198,work.field 4 1402199,work.field 4 1402200,work.field 4 1402201,
    work.field 4 1402202,work.field 4 1402203,work.field 4 1402204,work.field 4 1402205,
    work.field 4 1402206,work.field 4 1402207,work.field 4 1402208,work.field 4 1402209,
    work.field 4 1402210,work.field 4 1402211,work.field 4 1402212,work.field 4 1402213,
    work.field 4 1402214,work.field 4 1402215,work.field 4 1402216]

/-- Exactly the bytes at offsets 5608768 to 5608867 of the workspace. -/
def writes (work : Buffer) : WriteSet := written (stores work)

/-- The registers stored by instructions 681 to 699: the eleven words of the sum and
the eight words of the bound. -/
def saved (x y : ℕ) (p q e : UInt64) : List UInt64 :=
  [p,q,u (Fixed.word x 0),u (Fixed.word x 1),u (Fixed.word x 2),u (Fixed.word x 3),
    u (Fixed.word x 4),u (Fixed.word x 5),u (Fixed.word x 6),u (Fixed.word x 7),e,
    u (Fixed.word y 0),u (Fixed.word y 1),u (Fixed.word y 2),u (Fixed.word y 3),
    u (Fixed.word y 4),u (Fixed.word y 5),u (Fixed.word y 6),u (Fixed.word y 7)]

/-- The saved request. Only the bytes in `writes work` are observable. -/
def final (work : Buffer) (a : Request) (x y : ℕ) (p q e : UInt64) : Mem
  | .heap _ b =>
    if b - work.offset < 5608792 then
      .num (bits (a.word ((b-work.offset)/8 - 701096)) (8*((b-work.offset)%8)) 8)
    else
      .num (bits (((saved x y p q e).getD ((b-work.offset)/4 - 1402198) 0).toNat % 2^32)
        (8*((b-work.offset)%4)) 8)
  | _ => .leftover

theorem written_iff (ws : List WriteSet) (l : Loc) : written ws l ↔ ∃ w ∈ ws, w l := by
  induction ws with
  | nil => exact ⟨fun h => h.elim,fun ⟨_,h,_⟩ => absurd h (List.not_mem_nil)⟩
  | cons w ws ih =>
    change w l ∨ written ws l ↔ _
    rw [ih]
    simp only [List.mem_cons,exists_eq_or_imp]

theorem stores_eq (work : Buffer) : stores work =
    (List.range 3).map (fun i => work.field 8 (coinIndex+i)) ++
      (List.range 19).map (fun i => work.field 4 (sumIndex+i)) := rfl

theorem writes_iff (work : Buffer) (l : Loc) : writes work l ↔
    (∃ i < 3, work.field 8 (coinIndex+i) l) ∨ ∃ i < 19, work.field 4 (sumIndex+i) l := by
  rw [writes,written_iff,stores_eq]
  simp only [List.mem_append,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨_,⟨i,hi,rfl⟩|⟨i,hi,rfl⟩,h⟩
    · exact .inl ⟨i,hi,h⟩
    · exact .inr ⟨i,hi,h⟩
  · rintro (⟨i,hi,h⟩|⟨i,hi,h⟩)
    · exact ⟨_,.inl ⟨i,hi,rfl⟩,h⟩
    · exact ⟨_,.inr ⟨i,hi,rfl⟩,h⟩

theorem writes_coin (hi : i < 3) (hl : work.field 8 (coinIndex+i) l) : writes work l :=
  (writes_iff work l).2 (.inl ⟨i,hi,hl⟩)

theorem writes_word (hi : i < 19) (hl : work.field 4 (sumIndex+i) l) : writes work l :=
  (writes_iff work l).2 (.inr ⟨i,hi,hl⟩)

theorem writes_heap (hl : writes work l) : ∃ b, l = .heap work.slot b := by
  rcases (writes_iff work l).1 hl with ⟨_,_,_,_,rfl⟩|⟨_,_,_,_,rfl⟩ <;> exact ⟨_,rfl⟩

theorem writes_free (hd : coins.slot ≠ work.slot) (hl : writes work l) : ¬inputs coins l := by
  obtain ⟨b,rfl⟩ := writes_heap hl
  rintro (k|⟨_,_,_,_,k⟩)
  · exact k
  · exact hd (Loc.heap.inj k).1.symm

theorem atCoin (hi : i < 3) (hj : j < 8) :
    final work a x y p q e (.heap work.slot (work.offset+8*(coinIndex+i)+j)) =
      .num (bits (a.word i) (8*j) 8) := by
  have lt : work.offset+8*(coinIndex+i)+j - work.offset < 5608792 := by
    unfold coinIndex
    omega
  have e₁ : (work.offset+8*(coinIndex+i)+j - work.offset)/8 - 701096 = i := by
    unfold coinIndex
    omega
  have e₂ : (work.offset+8*(coinIndex+i)+j - work.offset)%8 = j := by omega
  simp only [final]
  rw [ite_eq_left lt,e₁,e₂]

theorem atWord (hi : i < 19) (hj : j < 4) :
    final work a x y p q e (.heap work.slot (work.offset+4*(sumIndex+i)+j)) =
      .num (bits (((saved x y p q e).getD i 0).toNat % 2^32) (8*j) 8) := by
  have ge : ¬work.offset+4*(sumIndex+i)+j - work.offset < 5608792 := by
    unfold sumIndex
    omega
  have e₁ : (work.offset+4*(sumIndex+i)+j - work.offset)/4 - 1402198 = i := by
    unfold sumIndex
    omega
  have e₂ : (work.offset+4*(sumIndex+i)+j - work.offset)%4 = j := by omega
  simp only [final]
  rw [ite_eq_right ge,e₁,e₂]

/-- The store of coin word `i` into `Work::comparison`. -/
theorem putCoin (h : Prepared key draw work coins heap f a) (hi : i < 3) :
    Store ((machine key draw work coins heap).env threadZero) (final work a x y p q e)
      (.sp .global) 8 (addPtr work.addr (8*(coinIndex+i))).toNat (u (a.word i)).toNat
      (work.field 8 (coinIndex+i)) := by
  refine Store.of_map (Buffer.address h.target h.admit rfl (.inr rfl)
    (by unfold coinIndex; omega) threadZero) ?_ (fun _ => Iff.rfl) ?_
  · intro a b k
    exact Nat.add_left_cancel (Loc.heap.inj k).2
  · intro j hj
    rw [toNat_ofNat_lt (a.fits i),Nat.mod_eq_of_lt (a.fits i)]
    exact atCoin hi hj

/-- The store of register `i` of `saved` into `Work::sum` or `Work::bound`. -/
theorem putWord (h : Prepared key draw work coins heap f a) (hi : i < 19) :
    Store ((machine key draw work coins heap).env threadZero) (final work a x y p q e)
      (.sp .global) 4 (addPtr work.addr (4*(sumIndex+i))).toNat
      ((saved x y p q e).getD i 0).toNat (work.field 4 (sumIndex+i)) := by
  refine Store.of_map (Buffer.address h.target h.admit rfl (.inl rfl)
    (by unfold sumIndex; omega) threadZero) ?_ (fun _ => Iff.rfl) ?_
  · intro a b k
    exact Nat.add_left_cancel (Loc.heap.inj k).2
  · intro j hj
    exact atWord hi hj

/-- The load of coin word `i`, reading only that word. -/
theorem getCoin (h : Prepared key draw work coins heap f a) (hi : i < 3) :
    Load ((machine key draw work coins heap).env threadZero) (inputs coins)
      (start key draw work coins heap f) (.sp .global) 8
      (addPtr coins.addr (8*i)).toNat (u (a.word i)).toNat :=
  DecisionFirst.readCoin h hi (fun _ k => .inr ⟨i,hi,k⟩)

/-- A tied leader runs instructions 671 to 699 and reaches the exit at 700 having
written the coin, the sum and the bound. -/
theorem saveRun (h : Prepared key draw work coins heap f a)
    (hcoins : Load ((machine key draw work coins heap).env threadZero) argsOnly
      (start key draw work coins heap f) (.sp .param) 8 1048576 (u coins.addr).toNat)
    (hwork : Load ((machine key draw work coins heap).env threadZero) argsOnly
      (start key draw work coins heap f) (.sp .param) 8 786432 (u work.addr).toNat)
    (hs : Abs s 671 (added x y p q e 1572864 1572896)) :
    ∃ z, Lane (machine key draw work coins heap) threadZero (inputs coins)
        (start key draw work coins heap f) (final work a x y p q e) s z (writes work) ∧
      Abs z 700 [] := by
  have hc : ((machine key draw work coins heap).env threadZero).code =
      decision_first_kernel.body := rfl
  have hw : ((machine key draw work coins heap).env threadZero).window = 0 :=
    window (args := [key.addr,draw.addr,work.addr,coins.addr,0]) (heap := heap)
      decision_first_kernel threadZero
  have wide : ∀ l, argsOnly l → inputs coins l := fun _ k => .inl k
  have first : Load ((machine key draw work coins heap).env threadZero) (inputs coins)
      (start key draw work coins heap f) (.sp .global) 8 (u coins.addr).toNat
      (u (a.word 0)).toNat := by
    have r := getCoin h (i := 0) (by decide)
    rw [addPtr,show u (8*0) = (0:UInt64) from rfl,UInt64.add_zero] at r
    exact r
  exact Block.block (P := machine key draw work coins heap) (t := threadZero)
    (R := inputs coins) (M := start key draw work coins heap f)
    (N := final work a x y p q e) hs hc hw 29
    [u coins.addr,u work.addr,u (a.word 0),u (a.word 1),u (a.word 2)] (stores work) [] rfl
    (fun _ k => writes_free h.distinct k)
    ⟨hcoins.transport wide (fun _ _ => rfl),hwork.transport wide (fun _ _ => rfl),
      first,putCoin h (i := 0) (by decide),
      getCoin h (i := 1) (by decide),putCoin h (i := 1) (by decide),
      getCoin h (i := 2) (by decide),putCoin h (i := 2) (by decide),
      putWord h (i := 0) (by decide),putWord h (i := 1) (by decide),
      putWord h (i := 2) (by decide),putWord h (i := 3) (by decide),
      putWord h (i := 4) (by decide),putWord h (i := 5) (by decide),
      putWord h (i := 6) (by decide),putWord h (i := 7) (by decide),
      putWord h (i := 8) (by decide),putWord h (i := 9) (by decide),
      putWord h (i := 10) (by decide),putWord h (i := 11) (by decide),
      putWord h (i := 12) (by decide),putWord h (i := 13) (by decide),
      putWord h (i := 14) (by decide),putWord h (i := 15) (by decide),
      putWord h (i := 16) (by decide),putWord h (i := 17) (by decide),
      putWord h (i := 18) (by decide),trivial⟩

/-! ## Reading the saved request back -/

section Readback

variable (hm : ∀ l, writes work l → M l = final work a x y p q e l)
include hm

/-- Coin word `i` in `Work::comparison`. -/
theorem readCoin (hi : i < 3) : work.initialized M 8 (coinIndex+i) (a.word i) :=
  ⟨a.fits i,fun j hj => by rw [hm _ (writes_coin hi ⟨j,hj,rfl⟩),atCoin hi hj]⟩

/-- Word `i` of the nineteen stored registers, truncated to 32 bits. -/
theorem readWord (hi : i < 19) :
    work.initialized M 4 (sumIndex+i) (((saved x y p q e).getD i 0).toNat % 2^32) :=
  ⟨Nat.mod_lt _ (by decide),fun j hj => by rw [hm _ (writes_word hi ⟨j,hj,rfl⟩),atWord hi hj]⟩

/-- The two leading words of `Work::sum`. -/
theorem readFirst : work.initialized M 4 sumIndex (p.toNat % 2^32) :=
  readWord hm (i := 0) (by decide)

theorem readSecond : work.initialized M 4 (sumIndex+1) (q.toNat % 2^32) :=
  readWord hm (i := 1) (by decide)

/-- Words 2 to 9 of `Work::sum` are the eight words of `x`. -/
theorem readSum (hi : i < 8) : work.initialized M 4 (sumIndex+2+i) (Fixed.word x i) := by
  have r := readWord hm (i := 2+i) (by omega)
  rw [← Nat.add_assoc] at r
  interval_cases i <;> exact word_small x _ ▸ r

/-- The last word of `Work::sum`. -/
theorem readLast : work.initialized M 4 (sumIndex+10) (e.toNat % 2^32) :=
  readWord hm (i := 10) (by decide)

/-- `Work::bound` holds the eight words of `y`. -/
theorem readBound (hi : i < 8) : work.initialized M 4 (sumIndex+11+i) (Fixed.word y i) := by
  have r := readWord hm (i := 11+i) (by omega)
  rw [← Nat.add_assoc] at r
  interval_cases i <;> exact word_small y _ ▸ r

end Readback

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst.Save

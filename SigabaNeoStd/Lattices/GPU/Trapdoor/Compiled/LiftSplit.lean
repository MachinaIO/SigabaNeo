import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.LiftSplitWords
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Immediate
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Read

/-!
# Both parts of every coordinate written by the two-component lift

Each lane loads all eight bytes of its signed coordinate. It writes the
low part to the same word of both residue arrays, then reduces the high
part modulo each prime and writes it one polynomial later.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Lift.Grid.Split
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Recovery Lifting WorkLayout

/-- Words of both residue arrays in physical order. Polynomial `k/2048`
has its low parts in the first row and its high parts in the second. -/
def values (base w : ℕ) (p : ℕ → ℤ) (j : ℕ) : ℕ :=
  let k := if j < pitch base w then j else j-pitch base w
  let x := p (k/2048*1024+k%1024)
  if k/1024%2 = 0 then low base x
  else residue (word (high base x)) (if j < pitch base w then q else aux)

def writes (base w : ℕ) (dst : Buffer) (t : Id w) (l : Loc) :=
  dst.field 4 (slot (index t) 0) l ∨ dst.field 4 (slot (index t) 0+pitch base w) l ∨
  dst.field 4 (slot (index t) 1) l ∨ dst.field 4 (slot (index t) 1+pitch base w) l

variable {base w : ℕ} {src dst : Buffer} {heap : List Alloc} {p : ℕ → ℤ} {i : ℕ}

theorem two (hc : ¬components base = 1) : components base = 2 := by
  unfold components at hc ⊢
  split
  · rename_i h
    exact absurd (ite_eq_left h) hc
  · rfl

/-- Both rows of every polynomial lie in the first residue array. -/
theorem rows (hc : ¬components base = 1) (w : ℕ) : 2*words w ≤ pitch base w := by
  have h := components_le base w
  have e := words_eq w
  rw [two hc] at h
  omega

theorem slot_lt (hi : i < words w) {c : ℕ} (hc : c < 2) : slot i c < 2*words w := by
  have e := words_eq w
  unfold slot
  omega

private theorem inFirst (hr : 2*words w ≤ pitch base w) (hi : i < words w) {c : ℕ}
    (hc : c < 2) :
    values base w p (slot i c) =
      if c = 0 then low base (p i) else residue (word (high base (p i))) q := by
  have hs := slot_lt hi hc
  have e : slot i c/2048*1024+slot i c%1024 = i := by unfold slot; omega
  have r : slot i c/1024%2 = c := by unfold slot; omega
  have inside : slot i c < pitch base w := by omega
  simp only [values,inside,↓reduceIte,e,r]

private theorem inSecond (hi : i < words w) {c : ℕ} (hc : c < 2) :
    values base w p (slot i c+pitch base w) =
      if c = 0 then low base (p i) else residue (word (high base (p i))) aux := by
  have hs := slot_lt hi hc
  have e : slot i c/2048*1024+slot i c%1024 = i := by unfold slot; omega
  have r : slot i c/1024%2 = c := by unfold slot; omega
  have outside : ¬slot i c+pitch base w < pitch base w := by omega
  simp only [values,outside,↓reduceIte,Nat.add_sub_cancel,e,r]

private theorem lane (hw : w ≤ 60) (hr : 2*words w ≤ pitch base w)
    (admit : (launch w src dst heap).Admits (double base w))
    (source : src.Fits heap (8*words w))
    (target : dst.Fits heap (4*(pitch base w+2*words w)))
    (apart : src.slot ≠ dst.slot)
    (data : ∀ i < words w,
      src.initialized ((launch w src dst heap).init (double base w)) 8 i (raw (p i)))
    (t : Id w) :
    Done ((launch w src dst heap).prog (double base w)) t dst.outside
      (writes base w dst) (dst.image 4 (values base w p)) := by
  let P := (launch w src dst heap).prog (double base w)
  let N := dst.image 4 (values base w p)
  let x := p (index t)
  let s := Decision.shift base
  have hs : s ≤ 30 := Decision.shift_le base
  have mask : 2^s-1 < 2^64 := by
    have : 2^s ≤ 2^30 := Nat.pow_le_pow_right (by decide) hs
    omega
  have hb : index t < words w := index_lt t
  have hi : index t < 2^31 := by change index t < (136+w)*1024 at hb; omega
  have h0 := slot_lt hb (by decide : 0 < 2)
  have h1 := slot_lt hb (by decide : 1 < 2)
  have size := pitch_le base hw
  have wide0 : 2*words w ≤ 401408 := by change 2*((136+w)*1024) ≤ _; omega
  have h₀ : Param (4*(136+w)) 1 (double base w) [src.addr,dst.addr] heap t dst.outside
      262144 src.addr :=
    arg0 (a := src) (n₁ := "_ZN6sigaba4mp1211lift_kernelEPKNS0_8ProposalEPNS0_4WorkE_param_0")
      (rest := [param "_ZN6sigaba4mp1211lift_kernelEPKNS0_8ProposalEPNS0_4WorkE_param_1" 1]) t
      (source.ptr admit (by change 0 < 8*((136+w)*1024); omega))
      (fun _ _ _ nh => by cases nh) rfl rfl
  have h₁ : Param (4*(136+w)) 1 (double base w) [src.addr,dst.addr] heap t dst.outside
      524288 dst.addr :=
    arg1 (a := dst) (n₁ := "_ZN6sigaba4mp1211lift_kernelEPKNS0_8ProposalEPNS0_4WorkE_param_0")
      (n₂ := "_ZN6sigaba4mp1211lift_kernelEPKNS0_8ProposalEPNS0_4WorkE_param_1") (rest := []) t
      (target.ptr admit (by change 0 < 4*(pitch base w+2*((136+w)*1024)); omega))
      (fun _ _ _ nh => by cases nh) rfl rfl
  have a := Buffer.load (R := dst.outside) source admit rfl (.inr rfl) (by omega)
    t (fun _ => Buffer.disjoint apart) (data _ hb)
  rw [← toNat_ofNat_lt (raw_lt x),addPtr,← stride (by omega) (by decide : 8 < 2^32),
    ← mad t (by omega)] at a
  have store (j : ℕ) (hj : j < pitch base w+2*words w) :=
    Buffer.store (i := j) target admit rfl (.inl rfl) (by omega) t (values base w p)
  have lowValue : (u (low base x)).toNat = low base x :=
    toNat_ofNat_lt (by have := low_lt base x; omega)
  -- The low part in both arrays.
  have c₀ := store (slot (index t) 0) (by omega)
  have d₀ := store (slot (index t) 0+pitch base w) (by omega)
  rw [inFirst hr hb (by decide),ite_eq_left rfl,← lowValue,addPtr,
    ← stride (by omega) (by decide : 4 < 2^32)] at c₀
  rw [inSecond hb (by decide),ite_eq_left rfl,← lowValue,addPtr,Nat.mul_add 4 (slot (index t) 0),
    show u (4*slot (index t) 0+4*pitch base w) = u (4*slot (index t) 0)+u (4*pitch base w)
      from UInt64.ofNat_add _ _,← UInt64.add_assoc,
    ← stride (by omega) (by decide : 4 < 2^32),← off_eq] at d₀
  -- The reduced high part in both arrays.
  have c₁ := store (slot (index t) 1) (by omega)
  have d₁ := store (slot (index t) 1+pitch base w) (by omega)
  rw [inFirst hr hb (by decide),ite_eq_right (by decide : ¬1 = 0),
    ← reduced base x (by decide : q < 2^32),addPtr,
    ← stride (by omega) (by decide : 4 < 2^32),← upper hi] at c₁
  rw [inSecond hb (by decide),ite_eq_right (by decide : ¬1 = 0),
    ← reduced base x (by decide : aux < 2^32),addPtr,Nat.mul_add 4 (slot (index t) 1),
    show u (4*slot (index t) 1+4*pitch base w) = u (4*slot (index t) 1)+u (4*pitch base w)
      from UInt64.ofNat_add _ _,← UInt64.add_assoc,
    ← stride (by omega) (by decide : 4 < 2^32),← upper hi,← off_eq] at d₁
  have start : Abs (P.env t).start 0 (Compiled.entry t false false) :=
    Compiled.start (d := double base w) (args := [src.addr,dst.addr]) (heap := heap) t
      (by omega) (by decide) rfl
  have code : (P.env t).code = (double base w).body := rfl
  have win : (P.env t).window = 0 :=
    window (args := [src.addr,dst.addr]) (heap := heap) (double base w) t
  have located :
      insert32 (shrw 32 (low32 (u (t.1.val%(4*(136+w)))*256+u t.2.val)) 10)
        (low32 (low32 (u (t.1.val%(4*(136+w)))*256+u t.2.val) &&& 1023)) 11 21 =
        u (slot (index t) 0) := by
    rw [mad t (by omega)]
    exact place hi
  obtain ⟨a₁,run₁,ha₁⟩ := straight (P := P) (t := t) (R := dst.outside)
    (M := P.init) (N := N)
    start code win 15 [u src.addr,u dst.addr,u (raw x)]
    [(5,u dst.addr),(13,u (raw x)),(16,u (slot (index t) 0)),(17,low32 (u (raw x)))] rfl
    ⟨h₀,h₁,a,rfl,rfl,congrArg some located,rfl,trivial⟩
  let lows := [dst.field 4 (slot (index t) 0+pitch base w),dst.field 4 (slot (index t) 0)]
  let highs := [dst.field 4 (slot (index t) 1),dst.field 4 (slot (index t) 1+pitch base w)]
  have freeLow : ∀ l, written lows l → ¬dst.outside l := by
    rintro l (e|e|e)
    · exact Buffer.apart e
    · exact Buffer.apart e
    · exact e.elim
  have freeHigh : ∀ l, written highs l → ¬dst.outside l := by
    rintro l (e|e|e)
    · exact Buffer.apart e
    · exact Buffer.apart e
    · exact e.elim
  obtain ⟨a₂,run₂,ha₂⟩ := block (P := P) (t := t) (R := dst.outside)
    (M := P.init) (N := N)
    ha₁ code win 5 [] lows
    [(5,u dst.addr),(13,u (raw x)),(16,u (slot (index t) 0))] rfl freeLow
    (Immediate.step (k := 2^s-1) (x := low32 (u (raw x))) (v := u (low base x)) mask rfl
      (congrArg some (lowWord base x)) ⟨d₀,c₀,rfl,rfl,rfl,trivial⟩)
  obtain ⟨a₃,run₃,ha₃⟩ := block (P := P) (t := t) (R := dst.outside)
    (M := P.init) (N := N)
    ha₂ code win 12 [] highs [] rfl freeHigh
    (Immediate.step (k := s) (x := u (raw x)) (v := shrw 64 (u (raw x)) (u s)) (by omega) rfl
      rfl ⟨c₁,d₁,trivial⟩)
  have run := (run₁.before run₂).append run₃ freeLow
  have wr : (fun l => written lows l ∨ written highs l) = writes base w dst t := by
    funext l
    simp only [written,blank,writes,lows,highs,or_false]
    exact propext ⟨fun e => by tauto,fun e => by tauto⟩
  rw [wr] at run
  exact done run ha₃ code rfl (fun _ => Or.inl)

theorem execute (hc : ¬components base = 1) (h : Input base w src dst heap p) :
    Completed (machine base w src dst heap) (writes base w dst)
      (dst.image 4 (values base w p)) := by
  have hr := rows hc w
  have e := kernel_double w hc
  have target := h.target
  rw [two hc] at target
  have admit := h.admit
  have data := h.data
  unfold machine at data ⊢
  rw [e] at admit data ⊢
  apply complete (C := (double base w).body) (fun _ => rfl) rfl _ _
    (lane h.width hr admit h.source target h.apart data)
  · rintro _ _ (e|e|e|e) <;> exact Buffer.apart e
  · intro a b _ ha hb
    have ia := slot_lt (index_lt a) (by decide : 0 < 2)
    have ja := slot_lt (index_lt a) (by decide : 1 < 2)
    have ib := slot_lt (index_lt b) (by decide : 0 < 2)
    have jb := slot_lt (index_lt b) (by decide : 1 < 2)
    have := row_bound (by omega) a
    have := row_bound (by omega) b
    apply lane_unique _ (by omega)
    unfold slot at ia ja ib jb
    rcases ha with f|f|f|f <;> rcases hb with g|g|g|g <;> have := Buffer.unique f g <;>
      unfold slot at this <;> omega

/-- Each part is read back from the word that the forward transforms use. -/
theorem read (hc : ¬components base = 1) (h : Input base w src dst heap p) :
    ∃ z, Result (machine base w src dst heap) z ∧ ∀ i < words w,
      dst.initialized z.mem 4 (slot i 0) (low base (p i)) ∧
      dst.initialized z.mem 4 (slot i 0+pitch base w) (low base (p i)) ∧
      dst.initialized z.mem 4 (slot i 1) (residue (word (high base (p i))) q) ∧
      dst.initialized z.mem 4 (slot i 1+pitch base w) (residue (word (high base (p i))) aux) := by
  obtain ⟨z,ho⟩ := execute hc h
  have hr := rows hc w
  refine ⟨z,ho.finished,fun i hi => ?_⟩
  obtain ⟨t,ht⟩ := covers (x := 4*(136+w)) (i := i) (by change i < (136+w)*1024 at hi; omega)
  have small (y : ℤ) (m : ℕ) : residue y m < 2^(8*4) := by
    unfold residue u32
    split <;> omega
  have tiny : low base (p i) < 2^(8*4) := by have := low_lt base (p i); omega
  have r₀ := ho.read (i := slot i 0) (by rw [inFirst hr hi (by decide)]; exact tiny)
    ⟨t,by intro l; rw [writes,ht]; exact Or.inl⟩
  have r₁ := ho.read (i := slot i 0+pitch base w) (by rw [inSecond hi (by decide)]; exact tiny)
    ⟨t,by intro l; rw [writes,ht]; exact fun e => Or.inr (Or.inl e)⟩
  have r₂ := ho.read (i := slot i 1) (by rw [inFirst hr hi (by decide)]; exact small _ _)
    ⟨t,by intro l; rw [writes,ht]; exact fun e => Or.inr (Or.inr (Or.inl e))⟩
  have r₃ := ho.read (i := slot i 1+pitch base w)
    (by rw [inSecond hi (by decide)]; exact small _ _)
    ⟨t,by intro l; rw [writes,ht]; exact fun e => Or.inr (Or.inr (Or.inr e))⟩
  rw [inFirst hr hi (by decide)] at r₀ r₂
  rw [inSecond hi (by decide)] at r₁ r₃
  exact ⟨r₀,r₁,r₂,r₃⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Lift.Grid.Split

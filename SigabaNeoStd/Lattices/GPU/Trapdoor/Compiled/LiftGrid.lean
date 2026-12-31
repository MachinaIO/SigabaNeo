import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.LiftSplit

/-!
# Residues written by lift_kernel for every supported profile

The one-component path loads the low four bytes of each signed 64-bit
proposal coefficient and uses an arithmetic right shift to form both
masks. Together with the two-component path this gives the words of
`Lifting.storedLow` and `Lifting.storedHigh` at the workspace positions
that the forward transforms read, for both residue arrays.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Lift.Grid
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Recovery Lifting WorkLayout
open SigabaNeo.Lattices.Trapdoor.MP12 (ZV)

variable {base w : ℕ} {src dst : Buffer} {heap : List Alloc} {p : ℕ → ℤ}

namespace Whole

/-- Words of both residue arrays in physical order. -/
def values (base w : ℕ) (p : ℕ → ℤ) (j : ℕ) : ℕ :=
  if j < pitch base w then residue (word (p j)) q
  else residue (word (p (j-pitch base w))) aux

def writes (base w : ℕ) (dst : Buffer) (t : Id w) (l : Loc) :=
  dst.field 4 (index t) l ∨ dst.field 4 (index t+pitch base w) l

/-- The low half of a little-endian 64-bit word. -/
private theorem half {M : Mem} {i : ℕ} (h : src.initialized M 8 i ((p i % 2^64).toNat)) :
    src.initialized M 4 (2*i) (u32 (p i)) := by
  refine ⟨by unfold u32; omega,?_⟩
  intro j hj
  rw [show 4*(2*i) = 8*i by omega,h.2 _ (by omega)]
  interval_cases j <;> simp [u32,bits] <;> omega

private theorem lane (hw : w ≤ 60)
    (admit : (launch w src dst heap).Admits (single base w))
    (source : src.Fits heap (8*words w))
    (target : dst.Fits heap (4*(pitch base w+words w)))
    (apart : src.slot ≠ dst.slot)
    (data : ∀ i < words w,
      src.initialized ((launch w src dst heap).init (single base w)) 8 i ((p i % 2^64).toNat))
    (t : Id w) :
    Done ((launch w src dst heap).prog (single base w)) t dst.outside
      (writes base w dst) (dst.image 4 (values base w p)) := by
  let P := (launch w src dst heap).prog (single base w)
  have ew := words_eq w
  have hb : index t < words w := index_lt t
  have hi : index t < 2^32 := by omega
  have fit := proposal_le base w
  have size := pitch_le base hw
  have h₀ : Param (4*(136+w)) 1 (single base w) [src.addr,dst.addr] heap t dst.outside
      262144 src.addr :=
    arg0 (a := src) (n₁ := "_ZN6sigaba4mp1211lift_kernelEPKNS0_8ProposalEPNS0_4WorkE_param_0")
      (rest := [param "_ZN6sigaba4mp1211lift_kernelEPKNS0_8ProposalEPNS0_4WorkE_param_1" 1]) t
      (source.ptr admit (by omega)) (fun _ _ _ nh => by cases nh) rfl rfl
  have h₁ : Param (4*(136+w)) 1 (single base w) [src.addr,dst.addr] heap t dst.outside
      524288 dst.addr :=
    arg1 (a := dst) (n₁ := "_ZN6sigaba4mp1211lift_kernelEPKNS0_8ProposalEPNS0_4WorkE_param_0")
      (n₂ := "_ZN6sigaba4mp1211lift_kernelEPKNS0_8ProposalEPNS0_4WorkE_param_1") (rest := []) t
      (target.ptr admit (by omega)) (fun _ _ _ nh => by cases nh) rfl rfl
  have a := Buffer.load (R := dst.outside) source admit rfl (.inl rfl) (by omega)
    t (fun _ => Buffer.disjoint apart) (half (data _ hb))
  have c := Buffer.store (i := index t) target admit rfl (.inl rfl) (by omega) t
    (values base w p)
  have d := Buffer.store (i := index t+pitch base w) target admit rfl (.inl rfl) (by omega) t
    (values base w p)
  have hn : u32 (p (index t)) < 2^64 := by unfold u32; omega
  rw [← toNat_ofNat_lt hn,show 4*(2*index t) = 8*index t by omega,addPtr,
    ← stride hi (by decide : 8 < 2^32),← mad t hi] at a
  rw [values,ite_eq_left (by omega : index t < pitch base w),← reduced _ (by decide),addPtr,
    ← stride hi (by decide : 4 < 2^32),← mad t hi] at c
  rw [values,ite_eq_right (by omega : ¬index t+pitch base w < pitch base w),Nat.add_sub_cancel,
    ← reduced _ (by decide),Nat.mul_add 4 (index t),addPtr,
    show u (4*index t+4*pitch base w) = u (4*index t)+u (4*pitch base w)
      from UInt64.ofNat_add _ _,
    ← UInt64.add_assoc,← stride hi (by decide : 4 < 2^32),← mad t hi,← off_eq] at d
  have start : Abs (P.env t).start 0 (Compiled.entry t false false) :=
    Compiled.start (d := single base w) (args := [src.addr,dst.addr]) (heap := heap) t
      (by omega) (by decide) rfl
  have code : (P.env t).code = (single base w).body := rfl
  have win : (P.env t).window = 0 :=
    window (args := [src.addr,dst.addr]) (heap := heap) (single base w) t
  let ws := [dst.field 4 (index t),dst.field 4 (index t+pitch base w)]
  have wr : written ws = writes base w dst t := by
    funext l
    simp [written,ws,blank,writes]
  have free : ∀ l, written ws l → ¬dst.outside l := by
    rw [wr]
    exact fun _ e => e.elim Buffer.apart Buffer.apart
  obtain ⟨z,run,hz⟩ := block (P := P) (t := t) (R := dst.outside)
    (M := P.init) (N := dst.image 4 (values base w p))
    start code win 20 [u src.addr,u dst.addr,u (u32 (p (index t)))] ws [] rfl free
    ⟨h₀,h₁,a,c,d,trivial⟩
  rw [wr] at run
  exact done run hz code rfl (fun _ => Or.inl)

theorem execute (hc : components base = 1) (h : Input base w src dst heap p) :
    Completed (machine base w src dst heap) (writes base w dst)
      (dst.image 4 (values base w p)) := by
  have e := kernel_single w hc
  have target := h.target
  rw [hc,Nat.one_mul] at target
  have admit := h.admit
  have data := h.data
  unfold machine at data ⊢
  rw [e] at admit data ⊢
  apply complete (C := (single base w).body) (fun _ => rfl) rfl _ _
    (lane h.width admit h.source target h.apart data)
  · exact fun _ _ e => e.elim Buffer.apart Buffer.apart
  · intro a b _ ha hb
    have := row_bound (by omega) a
    have := row_bound (by omega) b
    have := index_lt a
    have := index_lt b
    have := proposal_le base w
    have := words_eq w
    apply lane_unique _ (by omega)
    rcases ha with f|f <;> rcases hb with g|g <;> have := Buffer.unique f g <;> omega

/-- Both residues of every coordinate after the launch. -/
theorem read (hc : components base = 1) (h : Input base w src dst heap p) :
    ∃ z, Result (machine base w src dst heap) z ∧ ∀ i < words w,
      dst.initialized z.mem 4 i (residue (word (p i)) q) ∧
      dst.initialized z.mem 4 (i+pitch base w) (residue (word (p i)) aux) := by
  obtain ⟨z,ho⟩ := execute hc h
  have fit := proposal_le base w
  have ew := words_eq w
  refine ⟨z,ho.finished,fun i hi => ?_⟩
  obtain ⟨t,ht⟩ := covers (x := 4*(136+w)) (i := i) (by omega)
  have small (y : ℤ) (m : ℕ) : residue y m < 2^(8*4) := by
    unfold residue u32
    split <;> omega
  have inside : values base w p i = residue (word (p i)) q := by
    rw [values,ite_eq_left (by omega : i < pitch base w)]
  have outside : values base w p (i+pitch base w) = residue (word (p i)) aux := by
    rw [values,ite_eq_right (by omega : ¬i+pitch base w < pitch base w),Nat.add_sub_cancel]
  have r₀ := ho.read (i := i) (by rw [inside]; exact small _ _)
    ⟨t,by intro l; rw [writes,ht]; exact Or.inl⟩
  have r₁ := ho.read (i := i+pitch base w) (by rw [outside]; exact small _ _)
    ⟨t,by intro l; rw [writes,ht]; exact Or.inr⟩
  rw [inside] at r₀
  rw [outside] at r₁
  exact ⟨r₀,r₁⟩

end Whole

/-- Word of part `c` of coordinate `i` in the first residue array. A
profile with one component stores the coordinates consecutively. -/
def position (base i c : ℕ) := if components base = 1 then i else Split.slot i c

theorem position_whole (hc : components base = 1) (i c : ℕ) : position base i c = i :=
  ite_eq_left hc

theorem position_split (hc : ¬components base = 1) (i c : ℕ) :
    position base i c = i/1024*2048+1024*c+i%1024 :=
  ite_eq_right hc

/-- The launch of the compiled entry of any supported profile leaves the
stored vectors of the proposal in both residue arrays. Entry `i` of the
proposal is coordinate `e i` of `v`. The second array starts one
workspace stride after the first. -/
theorem stored {m : ℕ} {v : ZV m} {e : Fin (words w) → Fin m}
    (h : Input base w src dst heap p) (hv : ∀ i, p i.val = v (e i)) :
    ∃ z, Result (machine base w src dst heap) z ∧ ∀ i : Fin (words w),
      dst.initialized z.mem 4 (position base i.val 0) (storedLow base q v (e i)).toNat ∧
      dst.initialized z.mem 4 (position base i.val 0+pitch base w)
        (storedLow base aux v (e i)).toNat ∧
      (¬components base = 1 →
        dst.initialized z.mem 4 (position base i.val 1) (storedHigh base q v (e i)).toNat ∧
        dst.initialized z.mem 4 (position base i.val 1+pitch base w)
          (storedHigh base aux v (e i)).toNat) := by
  by_cases hc : components base = 1
  · obtain ⟨z,run,out⟩ := Whole.read hc h
    refine ⟨z,run,fun i => ?_⟩
    obtain ⟨lo,hi⟩ := out i.val i.isLt
    simp only [position_whole hc,storedLow,hc,↓reduceIte,Int.toNat_natCast,← hv]
    exact ⟨lo,hi,fun n => absurd trivial n⟩
  · obtain ⟨z,run,out⟩ := Split.read hc h
    refine ⟨z,run,fun i => ?_⟩
    obtain ⟨l₀,l₁,h₀,h₁⟩ := out i.val i.isLt
    simp only [position,storedLow,storedHigh,hc,↓reduceIte,Int.toNat_natCast,← hv]
    exact ⟨l₀,l₁,fun _ => ⟨h₀,h₁⟩⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Lift.Grid

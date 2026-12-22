import PE.ExpLUT.Practical.PackedRing.Flat
import PE.ExpLUT.Practical.PackedRing.Safety

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
variable {big : Bool} {p c u : ℕ} {x y : Row}

/-- Raw global indexing of the two pass launches. -/
def executeBlock (m : ℕ) (inv high : Bool) (b : ℕ) (x : Row) : Row := fun k =>
  let y := if inv then sharedGS m high b (levels high) x else sharedCT m high b (levels high) x
  if inv && high then mul32 m (y k) (inverse m N) else y k

def launch (big inv high : Bool) (X : Memory) : Memory := fun a =>
  let b := blockOf high a
  let m := tower big (b/16%width big)
  executeBlock m inv high (b%16) (fun j => X (global high b j)) (localOf high a)

def twoPass (big inv : Bool) (X : Memory) :=
  launch big inv inv (launch big inv (!inv) X)

theorem launch_write (inv high : Bool) (X : Memory) (hb : b < c*width big*16)
    (hk : k < 2048) :
    launch big inv high X (global high b k) = executeBlock (tower big (b/16%width big))
      inv high (b%16) (fun j => X (global high b j)) k := by
  obtain ⟨_,h₁,h₂,_⟩ := block_owner high hb hk
  simp only [launch,h₁,h₂]

theorem launch_row (inv high : Bool) (X : Memory) (p : ℕ) (ht : t < width big) (hi : i < N) :
    let o := owner high i
    launch big inv high X (offset big p t i) =
      executeBlock (tower big t) inv high o.1
        (shared high o.1 (fun j => X (offset big p t j))) o.2 := by
  obtain ⟨hb,hk,he⟩ := addr_owner high hi
  let b := (p*width big + t)*16+(owner high i).1
  have hg : b/16 = p*width big + t := by unfold b;omega
  have hr : b%16 = (owner high i).1 := by unfold b;omega
  have hl : b < (p+1)*width big*16 := by unfold b;rw [Nat.succ_mul];omega
  have eq : global high b (owner high i).2 = offset big p t i := by
    rw [global,hg,hr,he];rfl
  dsimp only
  rw [← eq,launch_write inv high X hl hk,hg,hr,mul_comm p,Nat.mul_add_mod,Nat.mod_eq_of_lt ht]
  simp only [global,hg,hr,offset]
  rfl

theorem two_pass_forward (X : Memory) (p : ℕ) (ht : t < width big) (hi : i < N) :
    twoPass big false X (offset big p t i) =
      cudaForward (tower big t) (fun j => X (offset big p t j)) i := by
  let m := tower big t
  let x := fun j => X (offset big p t j)
  let y := fun j => launch big false true X (offset big p t j)
  let b := (owner false i).1
  obtain ⟨hb,hk,he⟩ := addr_owner false hi
  have hu (j) (hj : j < N) : y j = first m x j := launch_row false true X p ht hj
  have hy : Cache false b (shared false b y) (upperCT m 7 x) := by
    intro k hk
    have hj := (owner_addr false hb hk).1
    exact (hu _ hj).trans (first_eq x hj)
  have hx : Cache false b (shared false b (first m x)) (upperCT m 7 x) :=
    fun _ h => first_eq x (owner_addr false hb h).1
  rw [twoPass,launch_row _ _ _ _ ht hi]
  exact (low_ct hb (l := 8) le_rfl hy _ hk).trans (low_ct hb (l := 8) le_rfl hx _ hk).symm

theorem low_block (m : ℕ) (x : Row) (i : ℕ) :
    executeBlock m true false (owner false i).1 (shared false (owner false i).1 x)
      (owner false i).2 = invFirst m x i := by
  simp only [executeBlock,levels,invFirst,ite_true,Bool.and_false,Bool.false_eq_true,ite_false]

theorem high_block (m : ℕ) (x : Row) (i : ℕ) :
    executeBlock m true true (owner true i).1 (shared true (owner true i).1 (invFirst m x))
      (owner true i).2 = cudaInverse m x i := by
  simp only [executeBlock,levels,ite_true,Bool.and_self,cudaInverse]

theorem finish_high (hi : i < N) (hu : ∀ j < N, y j = invFirst m x j) :
    executeBlock m true true (owner true i).1 (shared true (owner true i).1 y)
      (owner true i).2 = cudaInverse m x i := by
  let b := (owner true i).1
  obtain ⟨hb,hk,_⟩ := addr_owner true hi
  have hy : Cache true b (shared true b y) (runGS m (globalLog true 0) x) := by
    intro k hk
    have hj := (owner_addr true hb hk).1
    exact (hu _ hj).trans (inv_first x hj)
  have hx : Cache true b (shared true b (invFirst m x)) (runGS m (globalLog true 0) x) :=
    fun _ h => inv_first x (owner_addr true hb h).1
  have he := (cache_gs hb (l := 7) le_rfl hy _ hk).trans (cache_gs hb (l := 7) le_rfl hx _ hk).symm
  rw [← high_block]
  simp only [executeBlock,levels,ite_true,Bool.and_self]
  exact congrArg (fun a => mul32 m a (inverse m N)) he

theorem two_pass_inverse (X : Memory) (p : ℕ) (ht : t < width big) (hi : i < N) :
    twoPass big true X (offset big p t i) =
      cudaInverse (tower big t) (fun j => X (offset big p t j)) i := by
  rw [twoPass,Bool.not_true,launch_row _ _ _ _ ht hi]
  apply finish_high hi
  intro j hj
  exact (launch_row true false X p ht hj).trans (low_block _ _ _)

theorem two_pass (big inv : Bool) (X : Memory) :
    twoPass big inv X = transform big inv X := by
  funext a
  let p := a/N/width big
  let t := a/N%width big
  have ht : t < width big := Nat.mod_lt _ (by cases big <;> decide)
  have hi : a%N < N := Nat.mod_lt _ (by decide)
  have he : a = offset big p t (a%N) := by
    unfold p t offset
    cases big <;> simp only [width,Bool.false_eq_true,ite_false,ite_true,N] <;> omega
  have h (j) := read_at X p j ht
  have hr : read big X p (tower big t) = (fun j => X (offset big p t j)) := funext h
  conv_lhs => rw [he]
  conv_rhs => rw [he,transform,store_at _ _ ht hi]
  cases inv
  · simp only [two_pass_forward X p ht hi,Bool.false_eq_true,ite_false,ntt,hr]
  · simp only [two_pass_inverse X p ht hi,ite_true,intt,hr]

theorem Enc.launch {X : Memory} {A : Model big} (h : Enc big (read big X p) A) :
    Spectrum big (read big (twoPass big false X) p) A := by rw [two_pass];exact h.batch

theorem Spectrum.launch {X : Memory} {A : Model big} (h : Spectrum big (read big X p) A) :
    Enc big (read big (twoPass big true X) p) A := by rw [two_pass];exact h.batch

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing

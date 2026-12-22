import PE.ExpLUT.Practical.IR.Regions

/-! Bit-level locality of the actual trial loop, CRT reconstruction, integer table and polynomial sampler. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

variable {w v : List Bool}

theorem gather_eq {α ι : Type} [Fintype ι] {a b : ι → Option α} (h : ∀ i, a i = b i) :
    gather a = gather b := congrArg gather (funext h)

theorem search {α : Type} {f g : ℕ → Option α} (l : List ℕ)
    (e : ∀ i ∈ l, f i = g i) : l.findSome? f = l.findSome? g := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.findSome?_cons,List.findSome?_cons,e i (by simp),ih (fun a ha => e _ (by simp [ha]))]

theorem Same.bounded {a : ℕ} (h : Same w v a ub) (modulus : ℕ) :
    FinitePE.bounded w a modulus = FinitePE.bounded v a modulus := by
  unfold FinitePE.bounded
  apply search
  intro i hi
  have j := List.mem_range.mp hi
  have t : Same w v (a+64*i) 64 :=
    h.sub (by omega) (by unfold ub; omega)
  rw [t.slot_eq]

theorem row_end {i j n m : ℕ} (hi : i < m) (hj : j < n) :
    i*n+j+1 ≤ m*n := by
  have t := Nat.mul_le_mul_right n (show i+1 ≤ m from hi)
  rw [Nat.add_mul,Nat.one_mul] at t
  omega

theorem Same.rns {n a : ℕ} {basis : List ℕ}
    (h : Same w v a (basis.length*n*ub)) (q : ℕ) :
    FinitePE.rns n q basis w a = FinitePE.rns n q basis v a := by
  unfold FinitePE.rns
  apply congrArg (fun t => Bind.bind t _)
  apply gather_eq
  intro i
  apply gather_eq
  intro j
  apply Same.bounded
  apply h.sub (by omega)
  have x := Nat.mul_le_mul_right ub (row_end i.isLt j.isLt)
  rw [Nat.add_mul,Nat.one_mul] at x
  omega

theorem Same.gaussian {a : ℕ} (h : Same w v a db) (q : IntegerTable.Parameters) :
    FinitePE.gaussian q w a = FinitePE.gaussian q v a := by
  unfold FinitePE.gaussian
  rw [h.slot_eq]

theorem noise_same (f : Factors) (n q : ℕ) (σ : ℚ) (limit : Option ℕ) (a : ℕ)
    (h : σ ≠ 0 → Same w v a (n*db)) :
    noisePoly f n q σ limit w a = noisePoly f n q σ limit v a := by
  unfold noisePoly
  split
  next => rfl
  next nz =>
    apply gather_eq
    intro j
    have hj := Nat.mul_le_mul_right db (show j.val+1 ≤ n from j.isLt)
    rw [Nat.add_mul,Nat.one_mul] at hj
    have u : Same w v (a+j.val*db) db := (h nz).sub (by omega) (by omega)
    rw [u.gaussian]

end
end AdvancedEncryption.ExpLUT.Practical.IR

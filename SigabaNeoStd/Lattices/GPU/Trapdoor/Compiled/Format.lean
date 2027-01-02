import SigabaNeoStd.Lattices.GPU.Trapdoor.Bounds
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Limits
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Signatures

/-! Bounds on the by-value arguments shared by the two controllers.
The high unused descriptors are zero. None of these proofs needs a bound
on an individual prime beyond its representation in the descriptor. -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Launch

open Shape

set_option exponentiation.threshold 20000
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem views_lt {vs : List ℕ} (h : vs.length ≤ 16) : views vs < 256^768 := by
  refine lt_of_lt_of_le (pack_lt 384 vs) ?_
  rw [show (256:ℕ)^768 = 2^(384*16) by decide]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ h)

theorem batch_lt (s : Shape) (a : Addresses) (size count step : ℕ) (inverse : Bool)
    (ls : List Limb) (h : ls.length ≤ 16) : batch s a size count step inverse ls < 256^2048 := by
  let v := fun (l : Limb) ptr ↦ view s.n size ptr count 1 l.index l.p step
  have src := views_lt (vs := ls.map fun l ↦ v l l.src) (by simpa)
  have dst := views_lt (vs := ls.map fun l ↦ v l l.dst) (by simpa)
  let roots := ls.map fun l ↦ a.key+s.roots l.index inverse
  let table := fun (k : ℕ) ↦ pack 64 (roots.map (· + 8*k))
  have ptr := pack_lt 1024 [table 0,table s.n,table (2*s.n),table (2*s.n+1)]
  rw [show [table 0,table s.n,table (2*s.n),table (2*s.n+1)].length = 4 from rfl] at ptr
  change views (ls.map fun l ↦ v l l.src) + 2^6144 * (views (ls.map fun l ↦ v l l.dst) +
    2^6144 * pack 1024 [table 0,table s.n,table (2*s.n),table (2*s.n+1)]) < _
  omega

variable {κ : Type} {s : Shape} {a : Addresses}
  {sizes : κ → List ℕ} {common : Shared → κ}

def All (sizes : κ → List ℕ) (js : List (Launch κ)) := ∀ j ∈ js, Fits sizes j

@[simp] theorem all_nil : All sizes [] := by simp [All]
@[simp] theorem all_cons {j : Launch κ} {js : List (Launch κ)} :
    All sizes (j::js) ↔ Fits sizes j ∧ All sizes js := List.forall_mem_cons
@[simp] theorem all_append {xs ys : List (Launch κ)} :
    All sizes (xs ++ ys) ↔ All sizes xs ∧ All sizes ys := List.forall_mem_append

theorem all_flatMap {α : Type} {xs : List α} {f : α → List (Launch κ)}
    (h : ∀ i ∈ xs, All sizes (f i)) : All sizes (xs.flatMap f) := by
  intro j hj
  obtain ⟨x,hx,hm⟩ := List.mem_flatMap.mp hj
  exact h x hx j hm

variable (h : s.Valid) (ok : ∀ op, sizes (common op) = op.sizes)
include h ok

theorem transform_fits (a : Addresses) (f : Bool) (size polys step : ℕ) (ls : List Limb)
    (cnt : 0 < ls.length ∧ ls.length ≤ 16) (hp : polys < 2^64) :
    All sizes (transform s a common f size polys step ls) := by
  have hn := h.n_le
  have desc := batch_lt s a size polys step (!f) ls cnt.2
  unfold transform
  apply chunks_all
  intro start rows hs hr hl
  have grid : Grid (1,rows,ls.length) := ⟨show 0 < 1 ∧ 1 < 2^31 by decide,⟨hr,hl⟩,cnt.1,cnt.2.trans (by decide)⟩
  dsimp only
  split
  · refine ⟨grid,?_,?_,?_⟩
    · simp only [Block,Lachesis.PTX.vol]; omega
    · have sig : (if f then Shared.forward else .inverse).sizes = [2048,8,4,4,8,8] := by
        cases f <;> rfl
      simp only [ok,sig,args_cons,args_nil,and_true]
      exact ⟨desc,by decide,by omega,by omega,by omega,by decide⟩
    · dsimp only; omega
  · refine ⟨grid,show Block (256,1,1) by unfold Block; decide,?_,Nat.zero_le _⟩
    simp only [ok,Shared.sizes,args_cons,args_nil,and_true]
    exact ⟨desc,by omega,by omega,by cases f <;> decide⟩

theorem ntt_fits (a : Addresses) (f : Bool) (polys count : ℕ) (src dst : ℕ → ℕ) (first : ℕ)
    (cnt : 0 < count ∧ count ≤ 2) (hp : polys < 2^64) :
    All sizes (ntt s a common f polys count src dst first) :=
  transform_fits h ok _ _ _ _ _ _ (by simp; omega) hp

theorem publicNtt_fits (a : Addresses) (f : Bool) (i : ℕ) (t : Modulus) (ptr polys step : ℕ)
    (hp : polys < 2^64) : All sizes (publicNtt s a common f i t ptr polys step) :=
  transform_fits h ok _ _ _ _ _ _ (by simp) hp

theorem publicDot_fits (i : ℕ) (t : Modulus) (row matrix out rows inner step : ℕ)
    (hr : 0 < rows ∧ rows ≤ 65535) (hi : inner < 2^64) :
    Fits sizes (publicDot s common i t row matrix out rows inner step) := by
  have hn := h.n_le
  have np := h.n_pos
  refine ⟨?_,show Block (64,4,1) by unfold Block; decide,?_,Nat.zero_le _⟩
  · simp only [publicDot,Grid]; omega
  · simp only [publicDot,ok,Shared.sizes,args_cons,args_nil,and_true]
    exact ⟨views_lt (by simp),views_lt (by simp),views_lt (by simp),by decide,hi,by decide,
      by decide,by omega,by omega,by decide,by decide,by decide,t.mu_lt⟩

theorem multiply_fits (count : ℕ) (left right dst : ℕ → ℕ) (rows inner cols : ℕ)
    (op : Op) (tr : Bool) (add : Option (ℕ → ℕ))
    (cnt : 0 < count ∧ count ≤ 2) (hr : rows < 2^32) (hi : inner < 2^32)
    (hc : cols < 2^32) :
    All sizes (multiply s common count left right dst rows inner cols op tr add) := by
  have hn := h.n_le
  have np := h.n_pos
  have hp : rows*cols < 2^64 :=
    lt_of_lt_of_eq (Nat.mul_lt_mul_of_le_of_lt hr.le hc (by decide : 0 < 2^32)) (by decide)
  have operand (ptr : ℕ → ℕ) (r c : ℕ) (tr conj : Bool) :
      views ((List.range count).map fun i ↦
        view s.n 4 (ptr i) r c i (scratch i) 1 tr conj) < 256^768 :=
    views_lt (by simp; omega)
  unfold multiply
  apply chunks_all
  intro start len hs hlen hh
  refine ⟨?_,show Block (64,4,1) by unfold Block; decide,?_,Nat.zero_le _⟩
  · simp only [Grid]; omega
  · simp only [ok,Shared.sizes,args_cons,args_nil,and_true]
    refine ⟨operand ..,operand ..,operand ..,?_,by omega,by omega,by omega,by omega,by omega,
      by omega,by cases add <;> simp,by decide,?_⟩
    · cases add with
      | none => exact show 0 < 256^768 by decide
      | some ptr => exact operand ptr rows cols false false
    · refine lt_of_lt_of_le (pack_lt 128 [s.lower.mu,s.upper.mu]) ?_
      exact show (2:ℕ)^(128*2) ≤ 256^256 by decide

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Launch

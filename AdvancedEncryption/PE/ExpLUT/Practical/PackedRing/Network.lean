import PE.ExpLUT.Practical.PackedRing.Node

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
abbrev Row := ℕ → ℕ
def Fits (m n : ℕ) (x : Row) := ∀ i < n, x i < m
def halves (m d g k : ℕ) (x : Row) (i : ℕ) := splitC m d g (x i) (x (2^k+i))
def lo (m d g k : ℕ) (x : Row) := fun i => (halves m d g k x i).1
def hi (m d g k : ℕ) (x : Row) := fun i => (halves m d g k x i).2

def ct (m : ℕ) : ℕ → ℕ → ℕ → Row → Row
  | 0,_,_,x => x
  | k+1,d,g,x => fun i =>
    if i < 2^k then ct m k (d+1) (2*g) (lo m d g k x) i
    else ct m k (d+1) (2*g+1) (hi m d g k x) (i-2^k)

def gs (m : ℕ) : ℕ → ℕ → ℕ → Row → Row
  | 0,_,_,x => x
  | k+1,d,g,x => fun i =>
    let j := i%2^k
    let u := gs m k (d+1) (2*g) x j
    let v := gs m k (d+1) (2*g+1) (fun t => x (2^k+t)) j
    let z := joinC m d g u v
    if i < 2^k then z.1 else z.2

def evalAt (m n : ℕ) (x : Row) (z : ZMod m) :=
  ∑ i ∈ Finset.range n, (x i:ZMod m) * z^i

theorem eval_double (x : Row) (z : ZMod m) :
    evalAt m (2^(k+1)) x z =
    ∑ i ∈ Finset.range (2^k), ((x i:ZMod m)+x (2^k+i)*z^(2^k))*z^i := by
  rw [evalAt,pow_succ,mul_two,Finset.sum_range_add,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_add];ring

variable {x : Row} {g : ℕ}

theorem Fits.halves (hx : Fits m (2^(k+1)) x) (h : Valid m) (d g : ℕ) (he : i < 2^k) :
    Rep m (lo m d g k x i) ((x i:ZMod m)+x (2^k+i)*(psi m:ZMod m)^exponent d g) ∧
    Rep m (hi m d g k x i) ((x i:ZMod m)-x (2^k+i)*(psi m:ZMod m)^exponent d g) :=
  split_rep h ⟨hx i (by rw [pow_succ];omega),rfl⟩
    ⟨hx (2^k+i) (by rw [pow_succ];omega),rfl⟩ d g

theorem Fits.left (hx : Fits m (2^(k+1)) x) (h : Valid m) (d g : ℕ) :
    Fits m (2^k) (lo m d g k x) := fun _ hi => (hx.halves h d g hi).1.fit

theorem Fits.right (hx : Fits m (2^(k+1)) x) (h : Valid m) (d g : ℕ) :
    Fits m (2^k) (hi m d g k x) := fun _ hi => (hx.halves h d g hi).2.fit

theorem ct_eval (h : Valid m) (hl : d+k=15) (hg : g < 2^d)
    (hx : Fits m (2^k) x) (hs : i < 2^k) :
    Rep m (ct m k d g x i) (evalAt m (2^k) x (rootAt m (2^k*g+i))) := by
  induction k generalizing d g x i with
  | zero =>
    have he : i = 0 := by simpa using hs
    rw [ct,he]
    refine ⟨hx _ (by decide),?_⟩
    simp [evalAt]
  | succ k ih =>
    rw [ct,eval_double]
    rw [pow_succ] at hs
    dsimp only
    split
    · rename_i he
      rw [show 2^(k+1)*g = 2^k*(2*g) by rw [pow_succ,mul_assoc]]
      have hh := ih (d := d+1) (g := 2*g) (by omega) (by rw [pow_succ];omega)
        (hx.left h d g) he
      refine ⟨hh.fit,hh.eq.trans (Finset.sum_congr rfl ?_)⟩
      intro j hj
      rw [(child_power h hl hg he).1,(hx.halves h d g (Finset.mem_range.mp hj)).1.eq]
    · have he : i-2^k < 2^k := by omega
      rw [show 2^(k+1)*g+i = 2^k*(2*g+1)+(i-2^k) by rw [pow_succ,mul_assoc,mul_add,mul_one];omega]
      have hh := ih (d := d+1) (g := 2*g+1) (by omega) (by rw [pow_succ];omega)
        (hx.right h d g) he
      refine ⟨hh.fit,hh.eq.trans (Finset.sum_congr rfl ?_)⟩
      intro j hj
      rw [(child_power h hl hg he).2,(hx.halves h d g (Finset.mem_range.mp hj)).2.eq,
        mul_neg,sub_eq_add_neg]

theorem gs_ct (h : Valid m) (hx : Fits m (2^k) x) (hs : i < 2^k)
    {y : Row} (hy : ∀ j < 2^k, y j = ct m k d g x j) :
    Rep m (gs m k d g y i) ((2:ZMod m)^k * x i) := by
  induction k generalizing d g x i y with
  | zero => rw [gs,hy i hs,ct,pow_zero,one_mul];exact ⟨hx i hs,rfl⟩
  | succ k ih =>
    have hm := Nat.mod_lt i (by positivity : 0 < 2^k)
    have a := ih (d := d+1) (g := 2*g) (y := y) (hx.left h d g) hm (by
      intro j hj;rw [hy _ (by rw [pow_succ];omega),ct];dsimp only;rw [ite_eq_left hj])
    have b := ih (d := d+1) (g := 2*g+1) (y := fun j => y (2^k+j)) (hx.right h d g) hm (by
      intro j hj;rw [hy _ (by rw [pow_succ];omega),ct];dsimp only;rw [ite_eq_right (by omega : ¬2^k+j < 2^k),Nat.add_sub_cancel_left])
    rw [(hx.halves h d g hm).1.eq] at a
    rw [(hx.halves h d g hm).2.eq] at b
    have r := undo h _ a b
    rw [gs,pow_succ' (2:ZMod m)]
    dsimp only
    split
    · rename_i hi; simpa only [Nat.mod_eq_of_lt hi] using r.1
    · have he : 2^k + i%2^k = i := by
        rw [pow_succ] at hs
        rw [Nat.mod_eq_sub_mod (by omega : 2^k ≤ i),Nat.mod_eq_of_lt (show i-2^k<2^k by omega)]
        omega
      simpa only [he] using r.2

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing

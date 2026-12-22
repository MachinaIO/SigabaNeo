import PE.ExpLUT.Practical.CircuitUniformKeyNatural

/-! Signed numerators are represented by the positive and negative parts.
Every variable divisor, including zero, follows Int.tdiv exactly. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.KeyNet
open ExpLUTSaved.Uniform.EncNet ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m q k r u v : ℕ} {α β : Type}

variable {x y : S → ℤ}

structure I (k : ℕ) (G : Ctx S) (x : S → ℤ) where
  pos : Word G (fun t => (x t).toNat)
  neg : Word G (fun t => (-x t).toNat)
  bound : Fits (fun t => (x t).natAbs) k

def sti : Stable (S := S) (I k) :=
  fun _ _ e _ a => ⟨fun i => (a.pos i).inc e,fun i => (a.neg i).inc e,a.bound⟩
def I.expand (a : I k G x) (l : k ≤ n) : I n G x := ⟨a.pos,a.neg,a.bound.pad l⟩
def I.flip (a : I k G x) : I k G (fun t => -x t) :=
  ⟨a.neg,by simpa using a.pos,by simpa using a.bound⟩
theorem I.p (a : I k G x) : Fits (fun t => (x t).toNat) k := fun t => by
  have := a.bound t; dsimp only at *; omega
theorem I.nbound (a : I k G x) : Fits (fun t => (-x t).toNat) k := a.flip.p
def iconst (z : ℤ) (h : z.natAbs < 2^k) : I k G (fun _ => z) := ⟨wc _,wc _,fun _ => h⟩
def iNat {b : S → ℕ} (w : Word G b) (l : Fits b k) :
    I k G (fun t => (b t : ℤ)) := by
  constructor
  · simpa using w
  · simpa using (wc (G := G) 0)
  · simpa using l

def diffI (k : ℕ) := subN k + subN k
def difference {a b : S → ℕ} (x : Word G a) (y : Word G b) (h : Fits a k) (l : Fits b k) :
    Σ H, Plan G H (diffI k) ×' I k H (fun t => (a t : ℤ)-b t) := by
  obtain ⟨_,p,u⟩ := minusNat x y h l
  obtain ⟨_,s,v⟩ := minusNat (y.up p) (x.up p) l h
  refine ⟨_,p.seq s,?_,?_,fun t => ?_⟩
  · convert u.up s using 1; funext t; omega
  · convert v using 1; funext t; omega
  · have := h t; have := l t; dsimp only; omega

def addI (k : ℕ) := (k+1)*5 + (k+1)*5 + diffI (k+1)
def plusI (a : I k G x) (b : I k G y) :
    Σ H, Plan G H (addI k) ×' I (k+1) H (fun t => x t + y t) := by
  obtain ⟨_,p,u⟩ := Net.add a.pos b.pos (a.p.add b.p)
  obtain ⟨_,s,v⟩ := Net.add (a.neg.up p) (b.neg.up p) (a.nbound.add b.nbound)
  obtain ⟨_,r,w⟩ := difference (u.up s) v (a.p.add b.p) (a.nbound.add b.nbound)
  refine ⟨_,(p.seq s).seq r,?_⟩
  convert w using 1; funext t; omega

def binaryI (k u : ℕ) := (u+u+(k+1)*5)+(u+u+(k+1)*5)
private def combine {op : ℕ → ℕ → ℕ} {f : ℤ → ℤ → ℤ}
    (eq : ∀ x y, (f x y).toNat = op x.toNat y.toNat + op (-x).toNat (-y).toNat)
    (neg : ∀ x y, f (-x) y = -f x y)
    (bd : ∀ x y, x.natAbs < 2^n → y.natAbs < 2^m → (f x y).natAbs < 2^k)
    (net : ∀ {D : Ctx S} {a b : S → ℕ}, Word D a → Word D b → Fits a n → Fits b m →
      Σ H, Plan D H u ×' Word H (fun t => op (a t) (b t)))
    (a : I n G x) (b : I m G y) :
    Σ H, Plan G H (binaryI k u) ×' I k H (fun t => f (x t) (y t)) := by
  have pos {D : Ctx S} {v : S → ℤ} (l : I n D v) (r : I m D y) :
      Σ H, Plan D H (u+u+(k+1)*5) ×' Word H (fun t => (f (v t) (y t)).toNat) := by
    obtain ⟨_,p,w⟩ := net l.pos r.pos l.p r.p
    obtain ⟨_,s,z⟩ := net (l.neg.up p) (r.neg.up p) l.nbound r.nbound
    have h : Fits (fun t => op (v t).toNat (y t).toNat + op (-v t).toNat (-y t).toNat)
        (k+1) := by
      intro t
      dsimp only
      rw [←eq,pow_succ]
      have := bd _ _ (l.bound t) (r.bound t)
      omega
    obtain ⟨_,d,j⟩ := Net.add (w.up s) z h
    exact ⟨_,(p.seq s).seq d,by simpa only [eq] using j⟩
  obtain ⟨_,p,w⟩ := pos a b
  obtain ⟨_,s,z⟩ := pos (sti p.sub a.flip) (sti p.sub b)
  exact ⟨_,p.seq s,w.up s,by simpa only [neg] using z,fun t => bd _ _ (a.bound t) (b.bound t)⟩

private theorem splitSign (x : ℤ) : ∃ n : ℕ, x = n ∨ x = -(n:ℤ) :=
  ⟨x.natAbs,by omega⟩

def mulI (n m : ℕ) := binaryI (n+m) (n*((n+m)*8))
def timesI (a : I n G x) (b : I m G y) :
    Σ H, Plan G H (mulI n m) ×' I (n+m) H (fun t => x t * y t) := by
  refine combine (op := Nat.mul) (f := (· * ·)) ?_ neg_mul ?_ Net.mul a b
  · intro x y
    obtain ⟨i,rfl|rfl⟩ := splitSign x <;> obtain ⟨j,rfl|rfl⟩ := splitSign y <;>
      simp [neg_mul,mul_neg] <;> rw [←Int.natCast_mul] <;> omega
  · intro x y h l
    rw [Int.natAbs_mul,pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt h l

def quoI (k : ℕ) := binaryI k (divN k)
def divideI (a : I k G x) (b : I k G y) :
    Σ H, Plan G H (quoI k) ×' I k H (fun t => (x t).tdiv (y t)) := by
  refine combine (op := (· / ·)) (f := Int.tdiv) ?_ Int.neg_tdiv ?_ divNat a b
  · intro x y
    obtain ⟨i,rfl|rfl⟩ := splitSign x <;> obtain ⟨j,rfl|rfl⟩ := splitSign y <;>
      simp only [Int.tdiv_neg,Int.neg_tdiv,← Int.ofNat_tdiv] <;> simp [-Int.natCast_ediv]
  · intro x y l _
    rw [Int.natAbs_tdiv]
    exact (Nat.div_le_self _ _).trans_lt l

def I.shr (a : I n G x) (f : ℕ) : I n G (fun t => (x t).tdiv (2^f)) := by
  have eq (z : ℤ) : (z.tdiv (2^f)).toNat = z.toNat / 2^f := by
    rw [show (2:ℤ)^f = ((2^f:ℕ):ℤ) by push_cast; rfl]
    obtain ⟨i,rfl|rfl⟩ := splitSign z <;> simp only [Int.neg_tdiv,←Int.ofNat_tdiv] <;> simp [-Int.natCast_ediv]
  refine ⟨by simpa only [eq] using a.pos.shr f,?_,fun t => ?_⟩
  · simpa only [←Int.neg_tdiv,eq] using a.neg.shr f
  · dsimp only; rw [Int.natAbs_tdiv]; exact (Nat.div_le_self _ _).trans_lt (a.bound t)

def I.shl (a : I n G x) (f : ℕ) : I (f+n) G (fun t => x t * 2^f) := by
  have eq (z : ℤ) : (z*2^f).toNat = 2^f*z.toNat := by
    obtain ⟨i,rfl|rfl⟩ := splitSign z
    · rw [Int.toNat_mul (by positivity) (by positivity)]
      rw [show (2:ℤ)^f = ((2^f:ℕ):ℤ) by push_cast; rfl,Int.toNat_natCast,Int.toNat_natCast,Nat.mul_comm]
    · have h : 0 ≤ (i:ℤ)*2^f := by positivity
      simp [neg_mul,h]
  refine ⟨by simpa only [eq] using a.pos.shl f,?_,fun t => ?_⟩
  · simpa only [←neg_mul,eq] using a.neg.shl f
  · dsimp only
    rw [Int.natAbs_mul,Int.natAbs_pow,pow_add,Nat.mul_comm]
    exact Nat.mul_lt_mul_of_pos_left (a.bound t) (Nat.two_pow_pos _)

def sqrtI (n f : ℕ) := (f+n)*bitN (f+n) (cmpN (f+n))
def rootI (a : I n G x) (f : ℕ) :
    Σ H, Plan G H (sqrtI n f) ×' I (f+n) H
      (fun t => (FixedPoint.sqrtRaw f (x t).toNat : ℤ)) := by
  have w : Word G (fun t => (x t).toNat*2^f) := by
    simpa only [Nat.mul_comm] using a.pos.shl f
  have l : Fits (fun t => (x t).toNat*2^f) (f+n) :=
    fun t => by dsimp only; rw [pow_add,Nat.mul_comm]; exact Nat.mul_lt_mul_of_pos_left (a.p t) (Nat.two_pow_pos _)
  obtain ⟨_,p,v⟩ := sqrtNat w l
  refine ⟨_,p,?_⟩
  simp only [FixedPoint.sqrtRaw,FixedPoint.isqrt_eq]
  exact iNat v fun t => (Nat.sqrt_le_self _).trans_lt (l t)

end
end ExpLUTSaved.Uniform.KeyNet

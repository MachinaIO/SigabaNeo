import PE.ExpLUT.PublicRow

/-!
# A wire format without masked public digits

Both input and automorphism data carry just the lower digit slices. The
computations below take packed inputs. In particular, the row zero summands in
the products can be evaluated without constructing a full digit matrix.
-/
noncomputable section
namespace AdvancedCryptography.ExpLUT.PublicRow

open SigabaNeo.Lattices Matrix

variable {R : Type*} [CommRing R] {S : Setting R} {Wb J Pos : Type*}

section
variable (S : Setting R) (Wb J Pos : Type*)

structure Public where
  B : Matrix (Fin 2) (BCol Wb S.τ) R
  H : J → Matrix (Fin 2) (Col S.τ) R
  a : Pos → Col S.τ → R
  A0 : Matrix (Fin 2) (Col S.τ) R
  Ain : Pos → Position S.τ → Matrix (Fin 2) (Col S.τ) R
  Aaut : Fin S.b → Position S.τ → Matrix (Fin 2) (Col S.τ) R
  d : Fin 2 → R

structure Payload where
  b : BCol Wb S.τ → R
  h : J → Col S.τ → R
  caut : Fin S.b → Position S.τ → Col S.τ → R
  cinBot : Pos → Col S.τ → R
  cin : Pos → Position S.τ → Col S.τ → R
  c0 : Col S.τ → R
  cm : R

structure Randomness where
  s : R
  eb : BCol Wb S.τ → R
  eh : J → Col S.τ → R
  eaut : Fin S.b → Position S.τ → Col S.τ → R
  ein : Pos → Col S.τ → R
  edin : Pos → Position S.τ → Col S.τ → R
  e0 : Col S.τ → R
  em : R

abbrev Private := Public S Wb J Pos × Matrix Wb (Fin S.τ) R
end

def lower {τ : ℕ} {X : Type*} (f : Dig τ → X) : Position τ → X := fun p => f (1, p)

def pack (p : MPK S Wb J Pos) : Public S Wb J Pos :=
  ⟨p.B, p.H, p.a, p.A0, lower ∘ p.Ain, lower ∘ p.Aaut, p.d⟩

def secret (v : MSK S Wb J Pos) : Private S Wb J Pos := (pack v.mpk, v.T)

def data (c : Ciphertext S Wb J Pos) : Payload S Wb J Pos :=
  ⟨c.b, c.h, lower ∘ c.caut, c.cinBot, lower ∘ c.cin, c.c0, c.cm⟩

def randomness (r : EncCoins S Wb J Pos) : Randomness S Wb J Pos :=
  ⟨r.s, r.eb, r.eh, lower ∘ r.eaut, r.ein, lower ∘ r.edin, r.e0, r.em⟩

def expand (M : HelperMap S J) (p : Public S Wb J Pos) : MPK S Wb J Pos :=
  { B := p.B, H := p.H, a := p.a, A0 := p.A0, d := p.d
    Ain := fun t => matrices (S := S) (p.a t) (p.Ain t ∘ Prod.snd)
    Aaut := fun t => matrices (S := S) (S.E.σ (S.kf t) ∘ p.H (M.inv t) 0)
      (p.Aaut t ∘ Prod.snd) }

def expandSecret (M : HelperMap S J) (v : Private S Wb J Pos) : MSK S Wb J Pos :=
  ⟨expand M v.1, v.2⟩

def restore (c : Payload S Wb J Pos) : Ciphertext S Wb J Pos :=
  { b := c.b, h := c.h, cinBot := c.cinBot, c0 := c.c0, cm := c.cm
    caut := fun t => fill (c.caut t ∘ Prod.snd)
    cin := fun t => fill (c.cin t ∘ Prod.snd) }

theorem pack_expand (M : HelperMap S J) (p : Public S Wb J Pos) : pack (expand M p) = p := rfl

theorem data_restore (c : Payload S Wb J Pos) : data (restore c) = c := rfl

private theorem fill_lower {τ : ℕ} {X : Type*} [Zero X] (f : Dig τ → X) :
    fill (lower f ∘ Prod.snd) = fill f := by
  funext d
  obtain ⟨r, p⟩ := d
  fin_cases r <;> rfl

private theorem matrices_lower (u : Col S.τ → R)
    (f : Dig S.τ → Matrix (Fin 2) (Col S.τ) R) :
    matrices (S := S) u (lower f ∘ Prod.snd) = matrices (S := S) u f := by
  funext d
  obtain ⟨r, p⟩ := d
  fin_cases r <;> rfl

theorem expand_pack (M : HelperMap S J) (p : MPK S Wb J Pos) : expand M (pack p) = key M p := by
  simp only [expand, pack, key, top, Function.comp_apply, matrices_lower]

theorem restore_data (c : Ciphertext S Wb J Pos) : restore (data c) = ct c := by
  simp only [restore, data, ct, Function.comp_apply, fill_lower]

/-- Encryption using only the retained inputs, error coordinates and outputs. -/
def send (M : HelperMap S J) (w : ℕ) (half : R) (p : Public S Wb J Pos)
    (x : Pos → ℕ) (m : R) (r : Randomness S Wb J Pos) : Payload S Wb J Pos :=
  let h := fun k => sec r.s ᵥ* p.H k - sec (S.E.σ (S.idx (M.je k)) r.s) ᵥ* S.G + r.eh k
  let bot := fun t => -(r.s • p.a t) + (S.E.X ^ (w * x t) • sec r.s) ᵥ* S.G + r.ein t
  { b := sec r.s ᵥ* p.B + r.eb
    h := h
    caut := fun t d =>
      let s := sec (S.E.σ (S.kf t) r.s)
      s ᵥ* p.Aaut t d - (digits S (autGC M p.H h t) (1, d) • s) ᵥ* S.G + r.eaut t d
    cinBot := bot
    cin := fun t d => sec r.s ᵥ* p.Ain t d -
      (S.D.d (bot t d.1) d.2 • sec r.s) ᵥ* S.G + r.edin t d
    c0 := sec r.s ᵥ* p.A0 - sec r.s ᵥ* S.G + r.e0
    cm := sec r.s ⬝ᵥ p.d + r.em + half * m }

theorem send_pack (M : HelperMap S J) (w : ℕ) (half : R) (p : MPK S Wb J Pos)
    (x : Pos → ℕ) (m : R) (r : EncCoins S Wb J Pos) :
    send M w half (pack p) x m (randomness r) = data (encrypt M w half p x m r) := rfl

theorem restore_send (M : HelperMap S J) (w : ℕ) (half : R) (p : MPK S Wb J Pos)
    (x : Pos → ℕ) (m : R) (r : EncCoins S Wb J Pos) :
    restore (send M w half (pack p) x m (randomness r)) =
      encrypt M w half (expand M (pack p)) x m (coins r) := by
  rw [send_pack, restore_data, expand_pack, encrypt_project]

/-- The top digit contributes a scalar product with one column of the current public state. -/
theorem mulPK_fused (u : Col S.τ → R) (A : Matrix (Fin 2) (Col S.τ) R)
    (f : Position S.τ → Matrix (Fin 2) (Col S.τ) R) (a : Fin 2) (j : Col S.τ) :
    mulPK S A (matrices (S := S) u (f ∘ Prod.snd)) a j =
      (∑ i, S.D.d (u j) i * A a (0, i)) +
      (∑ i, (f (j, i) * S.ginv A) a (1, i)) := by
  simp [mulPK, Fintype.sum_prod_type, Fin.sum_univ_two, matrices, Matrix.smul_mul, G_mul_ginv]

/-- The top digit multiplies the current ciphertext state with no digit ciphertext term. -/
theorem mulCT_fused (C A : Matrix (Fin 2) (Col S.τ) R) (c : Col S.τ → R)
    (f : Position S.τ → Col S.τ → R) (j : Col S.τ) :
    mulCT S A C (fill (f ∘ Prod.snd)) c j =
      (∑ i, S.D.d (C 0 j) i * c (0, i)) +
      (∑ i, ((f (j, i) ᵥ* S.ginv A) (1, i) + S.D.d (C 1 j) i * c (1, i))) := by
  simp [mulCT, Fintype.sum_prod_type, Fin.sum_univ_two, fill, digits]

theorem count_public (τ : ℕ) :
    Fintype.card (Position τ × Fin 2 × Col τ) = 8 * τ ^ 3 := by
  simp only [Position, Col, Fintype.card_prod, Fintype.card_fin]
  ring

end AdvancedCryptography.ExpLUT.PublicRow

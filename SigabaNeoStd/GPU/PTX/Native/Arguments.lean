import SigabaNeoStd.GPU.PTX.Block.View

namespace PtxSym.Native
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-! By-value CUDA arguments are a single little-endian natural number in
Lachesis. These lemmas handle arrays of descriptors without materializing
a closed integer for each placement. -/

def words : ℕ → (ℕ → UInt64) → ℕ
  | 0, _ => 0
  | n+1, f => (f 0).toNat + 2^64 * words n (fun i => f (i+1))

variable {n i j : ℕ}

theorem words_lt (n : ℕ) (f : ℕ → UInt64) : words n f < 256 ^ (8*n) := by
  induction n generalizing f with
  | zero => simp [words]
  | succ n ih =>
    have := ih (fun i => f (i+1))
    have := (f 0).toNat_lt
    rw [words,Nat.mul_succ,pow_add]
    omega

theorem word_div (f : ℕ → UInt64) (hi : i < n) :
    words n f / 2^(64*i) % 2^64 = (f i).toNat := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      simp [words, Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (f 0).toNat_lt]
    | succ i =>
      rw [Nat.mul_succ,Nat.add_comm (64*i),pow_add,← Nat.div_div_eq_div_mul,words,
        Nat.add_mul_div_left _ _ (by decide : 0 < 2^64),Nat.div_eq_of_lt (f 0).toNat_lt,
        Nat.zero_add]
      exact ih (i := i) (fun j => f (j+1)) (by omega)

theorem word_byte (f : ℕ → UInt64) (hi : i < n) (hj : j < 8) :
    bits (words n f) (8*(8*i+j)) 8 = bits (f i).toNat (8*j) 8 := by
  rw [← word_div f hi,bits,bits,show 8*(8*i+j) = 64*i + 8*j by omega,pow_add,
    ← Nat.div_div_eq_div_mul]
  generalize words n f / 2^(64*i) = x
  interval_cases j <;> norm_num <;> omega

structure Argument (e : Env Reg Loc) (m : Mem) (base size value : ℕ) : Prop where
  get : ∀ (w i : ℕ), 0 < w → 8 % w = 0 → i % w = 0 → i+w ≤ size →
    ∀ v, v < 2^(8*w) →
      (∀ j < w, bits value (8*(i+j)) 8 = bits v (8*j) 8) →
      Load e (ro 1) m (.sp .param) w (base+i) v

variable {base size value : ℕ} {e : Env Reg Loc} {m : Mem} {f : ℕ → UInt64}

theorem Argument.word (a : Argument e m base (8*n) (words n f)) (hi : i < n) :
    Load e (ro 1) m (.sp .param) 8 (base+8*i) (f i).toNat :=
  a.get 8 (8*i) (by decide) (by decide) (by omega) (by omega) _ (f i).toNat_lt
    (fun _ => word_byte f hi)

theorem Argument.dword (a : Argument e m base (8*n) (words n f)) (hi : i < n) :
    Load e (ro 1) m (.sp .param) 4 (base+8*i) (low32 (f i)).toNat := by
  refine a.get 4 (8*i) (by decide) (by decide) (by omega) (by omega) _ ?_ ?_
  · rw [low32_toNat];exact Nat.mod_lt _ (by decide)
  intro j hj
  rw [word_byte f hi (by omega),low32_toNat]
  interval_cases j <;> norm_num [bits] <;> omega

theorem Argument.scalar (a : Argument e m base 8 value) (h : value < 2^64) :
    Load e (ro 1) m (.sp .param) 8 base (u value).toNat := by
  rw [toNat_ofNat_lt h]
  exact a.get 8 0 (by decide) (by decide) (by decide) (by decide) _ h (by simp)

theorem Argument.byte (a : Argument e m base 1 value) (h : value < 256) :
    Load e (ro 1) m (.sp .param) 1 base value :=
  a.get 1 0 (by decide) (by decide) (by decide) (by decide) _ h (by simp)

theorem argument {ℓ : KLaunch} {d : KDecoded} {name : String} {c t : ℕ}
    (find : ((d.params.zip ℓ.args).find? (·.1.name == name)).map Prod.snd = some value)
    (loc : ∀ j al, j < size → 8 % al = 0 → j % al = 0 →
      (d.vars ℓ.dyn).locate c t .param al (base+j) = some (.byte name none j)) :
    Argument (ℓ.env d c t) (ℓ.init d) base size value := by
  obtain ⟨⟨v,x⟩,he,h⟩ := Option.map_eq_some_iff.mp find
  change x = value at h
  subst x
  refine ⟨fun w i hw hal ha hi b hb val => ?_⟩
  have loc' (j al : ℕ) (hj : j < w) (h₁ : 8 % al = 0) (h₂ : (i+j) % al = 0) :
      (ℓ.env d c t).locate (.sp .param) al (base+i+j) = some (.byte name none (i+j)) := by
    rw [Nat.add_assoc]
    exact loc _ _ (by omega) h₁ h₂
  exact Load.of_map (elems (f := fun j => .byte name none (i+j))
    (loc' 0 w hw hal ha) (fun j hj => loc' j _ hj (Nat.mod_one _) (Nat.mod_one _)))
    (fun _ _ => trivial) hb (fun j hj => by simp [KLaunch.init,Loc.init,he,val j hj])

end PtxSym.Native

import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.UniformRegisters

/-!
# The public and secret store addresses

The short residue is written once for each CRT prime. Even a failed
window writes the residue of minus two to both destinations.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open KeyLayout
open Maximum SigabaNeo.Lattices.Trapdoor.MP12.Stream

variable {w : ℕ} {key coins : Buffer} {f : Tape} {heap : List Alloc} {i : ℕ} {T : Type}
  {P : Machine T} {t : T}

theorem mainStore (h : Ready w P t key coins f) (hi : i+3 < 139264) (j : ℕ) (hj : j ≤ 3) :
    Store (P.env t) (key.image 4 (values w f)) (.sp .global)
      4 (off (addPtr key.addr (4*(16400+i))) (4*j)).toNat
      (u (result (left f (i+j))).val).toNat (leftField key (i+j)) := by
  have := offsets w
  have hx := (result (left f (i+j))).isLt
  have st := h.store (16400+(i+j)) (by omega)
  rw [values,ite_eq_left (by omega : 16400+(i+j) < secretLo w),Nat.add_sub_cancel_left] at st
  rw [plus,← Nat.mul_add,Nat.add_assoc,toNat_ofNat_lt (by omega)]
  exact st

def secretValue (p : ℕ) (v : Fin 5) :=
  let k := u v.val
  let neg : UInt64 := if Lachesis.toInt 32 k.toNat < Lachesis.toInt 32 2 then 1 else 0
  low32 ((if neg = 0 then 0 else u p) + low32 (k + 4294967294))

theorem stored (p : ℕ) (hp : p = 2013265921 ∨ p = 1811939329) (v : Fin 5) :
    (secretValue p v).toNat = short p v := by
  rw [secretValue,shift p hp v,toNat_ofNat_lt]
  unfold short Recovery.residue Recovery.u32
  split <;> omega

theorem secretStore (h : Ready w P t key coins f) (hi : i+3 < shortCount w) (j : ℕ) (hj : j ≤ 3) :
    let v := result (secret f (i+j))
    let ptr := addPtr key.addr (4*(secretLo w+i))
    let dst := key.image 4 (values w f)
    Store (P.env t) dst (.sp .global) 4 (off ptr (4*j)).toNat
      (secretValue 2013265921 v).toNat (key.field 4 (secretLo w+(i+j))) ∧
    Store (P.env t) dst (.sp .global) 4 (off ptr (557056*w+4*j)).toNat
      (secretValue 1811939329 v).toNat (key.field 4 (secretHi w+(i+j))) := by
  have := offsets w
  have lo := h.store (secretLo w+(i+j)) (by omega)
  have hi' := h.store (secretHi w+(i+j)) (by omega)
  rw [values,ite_eq_right (by omega : ¬secretLo w+(i+j) < secretLo w),
    ite_eq_left (by omega : secretLo w+(i+j) < secretHi w),Nat.add_sub_cancel_left] at lo
  rw [values,ite_eq_right (by omega : ¬secretHi w+(i+j) < secretLo w),
    ite_eq_right (by omega : ¬secretHi w+(i+j) < secretHi w),Nat.add_sub_cancel_left] at hi'
  dsimp only
  rw [stored _ (.inl rfl),stored _ (.inr rfl),plus,plus,
    show 4*(secretLo w+i)+(557056*w+4*j) = 4*(secretHi w+(i+j)) by omega,
    show 4*(secretLo w+i)+4*j = 4*(secretLo w+(i+j)) by omega]
  exact ⟨lo,hi'⟩

variable {pc pc' : ℕ}

def Saves (w : ℕ) (P : Machine T) (t : T) (key : Buffer) (f : Tape)
    (pc : ℕ) (ρ : SymRegs) (pc' : ℕ) (σ : SymRegs) (W : WriteSet) :=
  ∀ s, Abs s pc ρ →
    ∃ z, Lane P t key.outside P.init (key.image 4 (values w f)) s z W ∧ Abs z pc' σ

theorem saveMain (h : Ready w P t key coins f) (i j r : ℕ)
    (len : (((kernel w).body.drop pc).take 1).length = 1)
    (ok : check (P.env t) key.outside P.init (key.image 4 (values w f))
      (((kernel w).body.drop pc).take 1)
      ((r,u (result (left f (i+j))).val)::pubRegs key coins i) [] [leftField key (i+j)]
      (fun σ => Live σ (pubRegs key coins i)))
    (br : (kernel w).body[pc+1]? = some (none,.bra pc')) :
    Saves w P t key f pc ((r,u (result (left f (i+j))).val)::pubRegs key coins i)
      pc' (pubRegs key coins i) (leftField key (i+j)) := by
  intro s hs
  have free : ∀ l, written [leftField key (i+j)] l → ¬key.outside l := by
    simp only [written,blank,or_false]
    exact fun _ e => Buffer.apart e
  obtain ⟨z,run,hz⟩ := block hs h.code h.win 1 [] [leftField key (i+j)]
    (pubRegs key coins i) len free ok
  obtain ⟨a,last,ha⟩ := Jump.skip (R := key.outside) (M := P.init)
    (N := key.image 4 (values w f)) (ρ := pubRegs key coins i) h.code br z hz
  exact ⟨a,by simpa only [written,blank,or_false] using run.after last free,ha⟩

def limbs (w : ℕ) (key : Buffer) (i : ℕ) :=
  [key.field 4 (secretLo w+i),key.field 4 (secretHi w+i)]

theorem saveSecret (h : Ready w P t key coins f) (i j r : ℕ)
    (len : (((kernel w).body.drop pc).take 8).length = 8)
    (ok : check (P.env t) key.outside P.init (key.image 4 (values w f))
      (((kernel w).body.drop pc).take 8)
      ((r,u (result (secret f (i+j))).val)::secRegs w key coins i) [] (limbs w key (i+j))
      (fun σ => Live σ (secRegs w key coins i))) :
    Saves w P t key f pc ((r,u (result (secret f (i+j))).val)::secRegs w key coins i)
      (pc+8) (secRegs w key coins i) (secretField w key (i+j)) := by
  intro s hs
  have free : ∀ l, written (limbs w key (i+j)) l → ¬key.outside l := by
    simp only [limbs,written,blank,or_false]
    rintro _ (a|a) <;> exact Buffer.apart a
  unfold secretField
  simpa only [written,limbs,blank,or_false] using
    block hs h.code h.win 8 [] (limbs w key (i+j)) (secRegs w key coins i) len free ok

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform

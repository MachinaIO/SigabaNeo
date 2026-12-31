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

open Maximum SigabaNeo.Lattices.Trapdoor.MP12.Stream

variable {key coins : Buffer} {f : Tape} {heap : List Alloc} {i : ℕ} {T : Type}
  {P : Machine T} {t : T}

theorem mainStore (h : Ready P t key coins f) (hi : i+3 < 139264) (j : ℕ) (hj : j ≤ 3) :
    Store (P.env t) (key.image 4 (values f)) (.sp .global)
      4 (off (addPtr key.addr (4*(16400+i))) (4*j)).toNat
      (u (result (left f (i+j))).val).toNat (leftField key (i+j)) := by
  have hx := (result (left f (i+j))).isLt
  have st := h.store (16400+(i+j)) (by omega)
  rw [values,ite_eq_left (by omega : 16400+(i+j) < 187408),Nat.add_sub_cancel_left] at st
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

theorem secretStore (h : Ready P t key coins f) (hi : i+3 < 4317184) (j : ℕ) (hj : j ≤ 3) :
    let v := result (secret f (i+j))
    let ptr := addPtr key.addr (4*(187408+i))
    let dst := key.image 4 (values f)
    Store (P.env t) dst (.sp .global) 4 (off ptr (4*j)).toNat
      (secretValue 2013265921 v).toNat (key.field 4 (187408+(i+j))) ∧
    Store (P.env t) dst (.sp .global) 4 (off ptr (17268736+4*j)).toNat
      (secretValue 1811939329 v).toNat (key.field 4 (4504592+(i+j))) := by
  have lo := h.store (187408+(i+j)) (by omega)
  have hi' := h.store (4504592+(i+j)) (by omega)
  rw [values,ite_eq_right (by omega : ¬187408+(i+j) < 187408),
    ite_eq_left (by omega : 187408+(i+j) < 4504592),Nat.add_sub_cancel_left] at lo
  rw [values,ite_eq_right (by omega : ¬4504592+(i+j) < 187408),
    ite_eq_right (by omega : ¬4504592+(i+j) < 4504592),Nat.add_sub_cancel_left] at hi'
  dsimp only
  rw [stored _ (.inl rfl),stored _ (.inr rfl),plus,plus,
    show 4*(187408+i)+(17268736+4*j) = 4*(4504592+(i+j)) by omega,← Nat.mul_add,Nat.add_assoc]
  exact ⟨lo,hi'⟩

variable {pc pc' : ℕ}

def Saves (P : Machine T) (t : T) (key : Buffer) (f : Tape)
    (pc : ℕ) (ρ : SymRegs) (pc' : ℕ) (σ : SymRegs) (W : WriteSet) :=
  ∀ s, Abs s pc ρ →
    ∃ z, Lane P t key.outside P.init (key.image 4 (values f)) s z W ∧ Abs z pc' σ

theorem saveMain (h : Ready P t key coins f) (i j r : ℕ)
    (len : ((uniform_kernel.body.drop pc).take 1).length = 1)
    (ok : check (P.env t) key.outside P.init (key.image 4 (values f))
      ((uniform_kernel.body.drop pc).take 1)
      ((r,u (result (left f (i+j))).val)::pubRegs key coins i) [] [leftField key (i+j)]
      (fun σ => Live σ (pubRegs key coins i)))
    (br : uniform_kernel.body[pc+1]? = some (none,.bra pc')) :
    Saves P t key f pc ((r,u (result (left f (i+j))).val)::pubRegs key coins i)
      pc' (pubRegs key coins i) (leftField key (i+j)) := by
  intro s hs
  have free : ∀ l, written [leftField key (i+j)] l → ¬key.outside l := by
    simp only [written,blank,or_false]
    exact fun _ e => Buffer.apart e
  obtain ⟨z,run,hz⟩ := block hs h.code h.win 1 [] [leftField key (i+j)]
    (pubRegs key coins i) len free ok
  obtain ⟨a,last,ha⟩ := Jump.skip (R := key.outside) (M := P.init)
    (N := key.image 4 (values f)) (ρ := pubRegs key coins i) h.code br z hz
  exact ⟨a,by simpa only [written,blank,or_false] using run.after last free,ha⟩

def limbs (key : Buffer) (i : ℕ) :=
  [key.field 4 (187408+i),key.field 4 (4504592+i)]

theorem saveSecret (h : Ready P t key coins f) (i j r : ℕ)
    (len : ((uniform_kernel.body.drop pc).take 8).length = 8)
    (ok : check (P.env t) key.outside P.init (key.image 4 (values f))
      ((uniform_kernel.body.drop pc).take 8)
      ((r,u (result (secret f (i+j))).val)::secRegs key coins i) [] (limbs key (i+j))
      (fun σ => Live σ (secRegs key coins i))) :
    Saves P t key f pc ((r,u (result (secret f (i+j))).val)::secRegs key coins i)
      (pc+8) (secRegs key coins i) (secretField key (i+j)) := by
  intro s hs
  have free : ∀ l, written (limbs key (i+j)) l → ¬key.outside l := by
    simp only [limbs,written,blank,or_false]
    rintro _ (a|a) <;> exact Buffer.apart a
  unfold secretField
  simpa only [written,limbs,blank,or_false] using
    block hs h.code h.win 8 [] (limbs key (i+j)) (secRegs key coins i) len free ok

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform

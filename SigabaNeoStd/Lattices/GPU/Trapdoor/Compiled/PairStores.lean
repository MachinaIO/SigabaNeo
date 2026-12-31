import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SharedLaunch

/-!
# One pair of 64-bit global stores for each block result
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


structure Stores (start : ℕ) (e : Env Reg Loc) (N : Mem) (p : Buffer) (i : ℕ)
    (v : ℤ) (a b : UInt64) : Prop where
  first : Store e N (.sp .global) 8 a.toNat (u (lo v)).toNat (p.field 8 (2*(start+i)))
  second : Store e N (.sp .global) 8 b.toNat (u (hi v)).toNat (p.field 8 (2*(start+i)+1))

variable {start : ℕ} {p : Buffer} {N : Mem} {v : Terms}

theorem stores {x y n i : ℕ} {d : KDecoded} {args : List ℕ} {heap : List Alloc}
    (hp : p.Fits heap n) (ha : (grid x y args heap).Admits d)
    (hd : (d.vars 0).vars.filter (·.space == .global) = [])
    (values : backed p N (sums start v)) (hl : 16*(start+i+1) ≤ n)
    (t : Threads x y) (addr : UInt64) (eq : addr = addPtr p.addr (16*i)) :
    Stores start (((grid x y args heap).prog d).env t) N p i (chunks v i)
      (off addr (16*start)) (off addr (16*start+8)) := by
  have a := values.store (i := 2*(start+i)) hp ha hd (by omega) t
  have b := values.store (i := 2*(start+i)+1) hp ha hd (by omega) t
  rw [sums,halves_low,show 8*(2*(start+i)) = 16*i+(16*start) by omega,
    addPtr,show u (16*i+(16*start)) = u (16*i)+u (16*start) from UInt64.ofNat_add _ _,← UInt64.add_assoc] at a
  rw [sums,halves_high,show 8*(2*(start+i)+1) = 16*i+(16*start+8) by omega,
    addPtr,show u (16*i+(16*start+8)) = u (16*i)+u (16*start+8) from UInt64.ofNat_add _ _,← UInt64.add_assoc] at b
  rw [eq,off_eq,off_eq]
  constructor
  · rw [word_lo]
    exact a
  · rw [word_hi]
    exact b

theorem twoWrites (p : Buffer) (i : ℕ) :
    written [p.field 8 (2*i),p.field 8 (2*i+1)] = duo p i := by
  funext l
  simp only [written,blank,or_false,duo]

theorem stop {T : Type} {P : Machine T} {t : T} {R W : WriteSet} {F : Mem}
    {s a : Thread} {pc : ℕ} {ρ : SymRegs} {C : List PInstr}
    (go : Lane P t R N F s a W) (h : Abs a pc ρ) (hc : (P.env t).code = C)
    (he : C[pc]? = some (none,.exit)) :
    ∃ z, Lane P t R N F s z W ∧ z.pc = (P.env t).code.length ∧ z.fault = false := by
  have last : (P.env t).code[a.pc]? = some (none,.exit) := by rw [hc,h.2.1,he]
  have step := go.follow (Lane.exit (R := blank) h.1 last)
    (fun _ h => h.elim) (fun _ _ h => h.elim)
  simp only [blank,or_false] at step
  exact ⟨_,step,rfl,h.1⟩

def ne (i : ℕ) : UInt64 :=
  if (u i).toNat % 2^32 = (0:UInt64).toNat % 2^32 then 0 else 1

theorem ne_eq {i : ℕ} (h : i < 256) : ne i = if i = 0 then 0 else 1 := by
  unfold ne
  rw [toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum

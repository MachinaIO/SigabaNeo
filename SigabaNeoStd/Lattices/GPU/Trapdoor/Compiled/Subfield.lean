import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Region

/-! # Reading an aligned subfield of a word array -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled

open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

variable {M : Mem} {e : Env Reg Loc} {k b w n p i o s v z : ℕ}
  {ℓ : KLaunch} {d : KDecoded} {R : Loc → Prop}

theorem Region.field (h : Region ℓ.allocs k b w n p) (adm : ℓ.Admits d)
    (ord : Ordinary d) (c t : ℕ) (hi : i < n) (hs : 0 < s) (ha : s ∣ w) (ho : s ∣ o)
    (fit : o+s ≤ w) (a : Word.At M k (b+w*i) w v)
    (ok : ∀ l, bytes k (b+w*i) w l → R l) (val : v / 2^(8*o) % 2^(8*s) = z) :
    Load (ℓ.env d c t) R M (.sp .global) s (p+w*i+o) z := by
  obtain ⟨u,slot,rfl,align,len⟩ := h
  have loc : (ℓ.env d c t).elems (.sp .global) s 1 (u.base+b+w*i+o) =
      some [(List.range s).map fun j => .heap k (b+w*i+o+j)] := by
    have le := Nat.mul_le_mul_left w hi
    rw [Nat.mul_succ] at le
    rw [Nat.add_assoc u.base b,Nat.add_assoc u.base]
    apply globalOfNoGlobals (ord.globals _) adm c t slot hs _ (by omega)
    rw [← Nat.add_assoc,← Nat.add_assoc]
    exact Nat.mod_eq_zero_of_dvd (dvd_add (dvd_add (ha.trans (Nat.dvd_of_mod_eq_zero align))
      (dvd_mul_of_dvd_left ha _)) ho)
  refine Load.of_map (f:=fun j => .heap k (b+w*i+o+j)) loc
    (fun j hj => ok _ ⟨o+j,by omega,by rw [Nat.add_assoc]⟩)
    (val ▸ Nat.mod_lt _ (by positivity : 0 < (2:ℕ)^(8*s))) ?_
  intro j hj
  rw [Nat.add_assoc _ o,a.2 _ (by omega),Word.subword hj val]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled

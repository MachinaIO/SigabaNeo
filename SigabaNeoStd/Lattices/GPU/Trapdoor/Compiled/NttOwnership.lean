import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttStageRoots
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttPhases

/-!
# Thread ownership of the staging and output phases

Before the first barrier thread `g` of a block stages four table words and four
coefficients in the shared tile. After the last barrier it writes four
coefficients of the destination row. In both phases the threads own disjoint
words, and together they cover the whole tile and the whole row.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

/-- The eight shared words that thread `g` of block `c` writes before the first barrier. -/
def staging (c g : ℕ) (l : Loc) := written (tableWrites c g) l ∨ written (dataWrites c g) l

variable {c g h y : ℕ} {l : Loc} {v : Buffer}

private theorem slot_cast {i j : ℕ} (e : i = j) (s : slot c i l) : slot c j l := e ▸ s

private theorem field_cast {i j : ℕ} (e : i = j) (s : v.field 4 i l) : v.field 4 j l := e ▸ s

/-- Thread `g` stages the eight words whose index is `g` modulo 256. -/
theorem staging_slots : staging c g l ↔ ∃ k < 8, slot c (g+256*k) l := by
  constructor
  · rintro ((s|s|s|s|s)|(s|s|s|s|s))
    · exact ⟨4,by omega,slot_cast (by omega) s⟩
    · exact ⟨6,by omega,slot_cast (by omega) s⟩
    · exact ⟨5,by omega,slot_cast (by omega) s⟩
    · exact ⟨7,by omega,slot_cast (by omega) s⟩
    · exact s.elim
    · exact ⟨0,by omega,slot_cast (by omega) s⟩
    · exact ⟨1,by omega,slot_cast (by omega) s⟩
    · exact ⟨2,by omega,slot_cast (by omega) s⟩
    · exact ⟨3,by omega,slot_cast (by omega) s⟩
    · exact s.elim
  · rintro ⟨k,hk,s⟩
    interval_cases k
    · exact .inr (.inl (slot_cast (by omega) s))
    · exact .inr (.inr (.inl (slot_cast (by omega) s)))
    · exact .inr (.inr (.inr (.inl (slot_cast (by omega) s))))
    · exact .inr (.inr (.inr (.inr (.inl (slot_cast (by omega) s)))))
    · exact .inl (.inl (slot_cast (by omega) s))
    · exact .inl (.inr (.inr (.inl (slot_cast (by omega) s))))
    · exact .inl (.inr (.inl (slot_cast (by omega) s)))
    · exact .inl (.inr (.inr (.inr (.inl (slot_cast (by omega) s)))))

/-- Two threads of a block never stage the same shared byte. -/
theorem staging_unique (hg : g < 256) (hh : h < 256) (x : staging c g l)
    (y : staging c h l) : g = h := by
  obtain ⟨_,_,s⟩ := staging_slots.mp x
  obtain ⟨_,_,t⟩ := staging_slots.mp y
  have := (slot_unique s t).2
  omega

/-- The threads of a block stage exactly the data bank and the two tables. -/
theorem staging_iff : (∃ g < 256, staging c g l) ↔ (bank c l ∨ tables c l) := by
  constructor
  · rintro ⟨g,hg,x⟩
    obtain ⟨k,hk,s⟩ := staging_slots.mp x
    by_cases b : g+256*k < 1024
    · exact .inl ⟨_,b,s⟩
    · exact .inr ⟨_,by omega,by omega,s⟩
  · have cover : ∀ i < 2048, slot c i l → ∃ g < 256, staging c g l := fun i hi s =>
      ⟨i%256,Nat.mod_lt _ (by decide),
        staging_slots.mpr ⟨i/256,by omega,slot_cast (by omega) s⟩⟩
    rintro (⟨i,hi,s⟩|⟨i,_,hi,s⟩)
    · exact cover i (by omega) s
    · exact cover i hi s

/-- Thread `g` writes the four row words whose index is `g` modulo 256. -/
theorem output_fields :
    written (outputWrites v y g) l ↔ ∃ k < 4, v.field 4 (y*1024+(g+256*k)) l := by
  constructor
  · rintro (s|s|s|s|s)
    · exact ⟨0,by omega,field_cast (by omega) s⟩
    · exact ⟨1,by omega,field_cast (by omega) s⟩
    · exact ⟨2,by omega,field_cast (by omega) s⟩
    · exact ⟨3,by omega,field_cast (by omega) s⟩
    · exact s.elim
  · rintro ⟨k,hk,s⟩
    interval_cases k
    · exact .inl (field_cast (by omega) s)
    · exact .inr (.inl (field_cast (by omega) s))
    · exact .inr (.inr (.inl (field_cast (by omega) s)))
    · exact .inr (.inr (.inr (.inl (field_cast (by omega) s))))

/-- Two threads of a block never write the same byte of the destination row. -/
theorem output_unique (hg : g < 256) (hh : h < 256) (a : written (outputWrites v y g) l)
    (b : written (outputWrites v y h) l) : g = h := by
  obtain ⟨_,_,s⟩ := output_fields.mp a
  obtain ⟨_,_,t⟩ := output_fields.mp b
  have := Buffer.unique s t
  omega

/-- The threads of a block write exactly the bytes of the destination row. -/
theorem output_iff : (∃ g < 256, written (outputWrites v y g) l) ↔ rowBytes v y l := by
  constructor
  · rintro ⟨g,hg,a⟩
    obtain ⟨k,hk,s⟩ := output_fields.mp a
    exact ⟨_,by omega,s⟩
  · rintro ⟨i,hi,s⟩
    exact ⟨i%256,Nat.mod_lt _ (by decide),
      output_fields.mpr ⟨i/256,by omega,field_cast (by omega) s⟩⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt

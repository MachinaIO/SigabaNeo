import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteFilterModel

/-!
# Instructions 54 to 67 and 152 to 155 of white_kernel

Instructions 54 to 59 convert the candidate magnitude in register 50 to the endpoint
words in registers 56 and 57. Instructions 60 to 67 take the two guard paths of
`Double.PTX.test`. Instructions 152 and 153 decide a wide upper endpoint by the prefix
alone. Instructions 154 and 155 prepare the predicate and the mask of the first ballot.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Filter
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open Lachesis.Float SigabaNeo.Lattices.GPU.Trapdoor
open SigabaNeo.Lattices.GPU.Trapdoor.Double SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst (Reach)
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst.FP

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {C : List PInstr} {ρ : SymRegs} {d b p l h v : ℕ} {sh : ℕ}

/-- Registers after the conversion: the two endpoint words above the inputs. -/
def loaded (l h d b p : ℕ) (ρ : SymRegs) : SymRegs := (56,u l)::(57,u h)::inputs d b p ρ

/-- Registers that every arithmetic path keeps: the cleared outcome, the two endpoint
words and the inputs. -/
def base (l h d b p : ℕ) (ρ : SymRegs) : SymRegs := (61,u 0)::loaded l h d b p ρ

/-- Registers on arrival at instruction 154: the outcome above the inputs. -/
def voted (v d b p : ℕ) (ρ : SymRegs) : SymRegs := (61,u v)::inputs d b p ρ

/-- Registers on arrival at the first ballot, instruction 156: the mask in register 146,
the predicate in register 145 and the outcome in register 61, above the inputs. -/
def outcome (v d b p : ℕ) (ρ : SymRegs) : SymRegs :=
  (146,u 4294967295)::(145,u (if v = 2 then 1 else 0))::voted v d b p ρ

/-- Instructions 54 to 59 leave `Double.PTX.white d (22+sh)` in registers 56 and 57. -/
theorem convert (hc : (P.env t).code = C) (K : Code sh C) (hw : (P.env t).window = 0)
    (hs' : sh ≤ 30) (hd : d < 2^64) (hρ : ∀ a ∈ ρ, a.1 < 52 ∨ 146 < a.1)
    (hs : Abs s 54 (inputs d b p ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 60 (loaded (ends sh d).1 (ends sh d).2 d b p ρ) := by
  have w := words hs' hd
  have r : Reach P t R M N s 54 _ := ⟨s,Lane.nil s,hs⟩
  have r := r.next fun _ hy => step hy hc hw (dst := 52) (ws := [d]) (v := fromWord .rm d)
    (K.get rfl) rfl ⟨hd,trivial⟩ rfl w.down rfl w.downLt
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rn) (dst := 53)
    (ws := [fromWord .rm d,scaleWord sh]) (v := lowWord sh d) w.low
    rfl (K.get rfl) (sources_imm rfl (scaleWord_lt sh)) ⟨w.downLt,scaleWord_lt sh,trivial⟩
    rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 54) (ws := [d]) (v := fromWord .rp d)
    (K.get rfl) rfl ⟨hd,trivial⟩ rfl w.up rfl w.upLt
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rn) (dst := 55)
    (ws := [fromWord .rp d,scaleWord sh]) (v := highWord sh d) w.high
    rfl (K.get rfl) (sources_imm rfl (scaleWord_lt sh)) ⟨w.upLt,scaleWord_lt sh,trivial⟩
    rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rm) (dst := 56)
    (ws := [lowWord sh d,lowWord sh d]) (v := (ends sh d).1) w.lower (ends_fst sh d) (K.get rfl) rfl
    ⟨alu_lt _ _ _,alu_lt _ _ _,trivial⟩ rfl
  have r := r.next fun _ hy => flt hy hc hw (o := .mul) (m := .rp) (dst := 57)
    (ws := [highWord sh d,highWord sh d]) (v := (ends sh d).2) w.upper (ends_snd sh d)
    (K.get rfl) rfl
    ⟨alu_lt _ _ _,alu_lt _ _ _,trivial⟩ rfl
  obtain ⟨z,k,hz⟩ := r
  exact ⟨z,k,trim hz [(56,u (ends sh d).1),(57,u (ends sh d).2)] ⟨rfl,rfl,trivial⟩
    (by white_keep) (low hρ)⟩

/-- The last bucket, or a lower endpoint of at least 64, rejects at instruction 64. -/
theorem reject (hc : (P.env t).code = C) (K : Code sh C) (hw : (P.env t).window = 0)
    (hl : l < 2^64) (hb : b < 2^32) (hρ : ∀ a ∈ ρ, a.1 < 52 ∨ 146 < a.1)
    (g : b = 16 ∨ ge64 l = 1) (hs : Abs s 60 (loaded l h d b p ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 154 (voted 0 d b p ρ) := by
  have r : Reach P t R M N s 60 _ := ⟨s,Lane.nil s,hs⟩
  have r := r.next fun _ hy => step hy hc hw (dst := 58) (ws := [b,16])
    (v := if b = 16 then 1 else 0) (K.get rfl) rfl ⟨hb.trans (by decide),by decide,trivial⟩
    rfl rfl (eqTest hb (by decide)) (by split <;> decide)
  have r := r.next fun _ hy => step hy hc hw (dst := 59) (ws := [l,0x4050000000000000])
    (v := ge64 l) (K.get rfl) rfl ⟨hl,by decide,trivial⟩ rfl rfl rfl (fsetp_lt _ _ _)
  have r := r.next fun _ hy => step hy hc hw (dst := 60)
    (ws := [if b = 16 then 1 else 0,ge64 l]) (v := 1) (K.get rfl) rfl
    ⟨by split <;> decide,fsetp_lt _ _ _,trivial⟩ rfl rfl ((orFlag b l).trans (ite_eq_left g))
    (by decide)
  have r := r.next fun _ hy => step hy hc hw (dst := 61) (ws := [0]) (v := 0)
    (K.get rfl) rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => Block.taken hy hc (dest := 154) (v := u 1) (K.get rfl) rfl
    (by decide)
  obtain ⟨z,k,hz⟩ := r
  exact ⟨z,k,trim hz [(61,u 0)] ⟨rfl,trivial⟩ (by white_keep) (low hρ)⟩

/-- An earlier bucket with a smaller lower endpoint falls through to the test of the
upper endpoint. -/
theorem enter (hc : (P.env t).code = C) (K : Code sh C) (hw : (P.env t).window = 0)
    (hl : l < 2^64) (hb : b < 2^32) (hρ : ∀ a ∈ ρ, a.1 < 52 ∨ 146 < a.1)
    (g : ¬(b = 16 ∨ ge64 l = 1)) (hs : Abs s 60 (loaded l h d b p ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 65 (base l h d b p ρ) := by
  have r : Reach P t R M N s 60 _ := ⟨s,Lane.nil s,hs⟩
  have r := r.next fun _ hy => step hy hc hw (dst := 58) (ws := [b,16])
    (v := if b = 16 then 1 else 0) (K.get rfl) rfl ⟨hb.trans (by decide),by decide,trivial⟩
    rfl rfl (eqTest hb (by decide)) (by split <;> decide)
  have r := r.next fun _ hy => step hy hc hw (dst := 59) (ws := [l,0x4050000000000000])
    (v := ge64 l) (K.get rfl) rfl ⟨hl,by decide,trivial⟩ rfl rfl rfl (fsetp_lt _ _ _)
  have r := r.next fun _ hy => step hy hc hw (dst := 60)
    (ws := [if b = 16 then 1 else 0,ge64 l]) (v := 0) (K.get rfl) rfl
    ⟨by split <;> decide,fsetp_lt _ _ _,trivial⟩ rfl rfl ((orFlag b l).trans (ite_eq_right g))
    (by decide)
  have r := r.next fun _ hy => step hy hc hw (dst := 61) (ws := [0]) (v := 0)
    (K.get rfl) rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  have r := r.next fun _ hy => Block.fall hy hc (dest := 154) (K.get rfl) rfl
  obtain ⟨z,k,hz⟩ := r
  exact ⟨z,k,trim hz [(61,u 0),(56,u l),(57,u h)] ⟨rfl,rfl,rfl,trivial⟩
    (by white_keep) (low hρ)⟩

/-- An upper endpoint of at least 64, or an unordered one, decides by the prefix alone. -/
theorem wide (hc : (P.env t).code = C) (K : Code sh C) (hw : (P.env t).window = 0)
    (hh : h < 2^64) (hp : p < 2^32) (hρ : ∀ a ∈ ρ, a.1 < 52 ∨ 146 < a.1)
    (w : lt64 h = 0) (hs : Abs s 65 (base l h d b p ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 154 (voted (if p = 0 then 2 else 0) d b p ρ) := by
  have r : Reach P t R M N s 65 _ := ⟨s,Lane.nil s,hs⟩
  have r := r.next fun _ hy => step hy hc hw (dst := 62) (ws := [h,0x4050000000000000])
    (v := 0) (K.get rfl) rfl ⟨hh,by decide,trivial⟩ rfl rfl w (by decide)
  have r := r.next fun _ hy => Block.fall hy hc (dest := 68) (K.get rfl) rfl
  have r := r.next fun _ hy => Block.branch hy hc (dest := 152) (g := none) (K.get rfl) rfl
  have r := r.next fun _ hy => step hy hc hw (dst := 144) (ws := [p,0])
    (v := if p = 0 then 1 else 0) (K.get rfl) rfl ⟨hp.trans (by decide),by decide,trivial⟩
    rfl rfl (zeroTest hp) (by split <;> decide)
  have r := r.next fun _ hy => step hy hc hw (dst := 61)
    (ws := [2,0,if p = 0 then 1 else 0]) (v := if p = 0 then 2 else 0) (K.get rfl) rfl
    ⟨by decide,by decide,by split <;> decide,trivial⟩ rfl rfl (Sum.DecisionFirst.FP.pick p) (by split <;> decide)
  obtain ⟨z,k,hz⟩ := r
  exact ⟨z,k,trim hz [(61,u (if p = 0 then 2 else 0))] ⟨rfl,trivial⟩ (by white_keep)
    (low hρ)⟩

/-- An upper endpoint below 64 enters the Taylor steps. -/
theorem narrow (hc : (P.env t).code = C) (K : Code sh C) (hw : (P.env t).window = 0)
    (hh : h < 2^64) (hρ : ∀ a ∈ ρ, a.1 < 52 ∨ 146 < a.1)
    (w : lt64 h = 1) (hs : Abs s 65 (base l h d b p ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 68 (base l h d b p ρ) := by
  have r : Reach P t R M N s 65 _ := ⟨s,Lane.nil s,hs⟩
  have r := r.next fun _ hy => step hy hc hw (dst := 62) (ws := [h,0x4050000000000000])
    (v := 1) (K.get rfl) rfl ⟨hh,by decide,trivial⟩ rfl rfl w (by decide)
  have r := r.next fun _ hy => Block.taken hy hc (dest := 68) (v := u 1) (K.get rfl) rfl
    (by decide)
  obtain ⟨z,k,hz⟩ := r
  exact ⟨z,k,trim hz [(61,u 0),(56,u l),(57,u h)] ⟨rfl,rfl,rfl,trivial⟩
    (by white_keep) (low hρ)⟩

/-- Instructions 154 and 155 leave the predicate "the outcome is 2" in register 145 and
the full lane mask in register 146. -/
theorem ballot (hc : (P.env t).code = C) (K : Code sh C) (hw : (P.env t).window = 0)
    (hv : v < 2^32) (hρ : ∀ a ∈ ρ, a.1 < 52 ∨ 146 < a.1)
    (hs : Abs s 154 (voted v d b p ρ)) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 156 (outcome v d b p ρ) := by
  have r : Reach P t R M N s 154 _ := ⟨s,Lane.nil s,hs⟩
  have r := r.next fun _ hy => step hy hc hw (dst := 145) (ws := [v,2])
    (v := if v = 2 then 1 else 0) (K.get rfl) rfl ⟨hv.trans (by decide),by decide,trivial⟩
    rfl rfl (eqTest hv (by decide)) (by split <;> decide)
  have r := r.next fun _ hy => step hy hc hw (dst := 146) (ws := [4294967295])
    (v := 4294967295) (K.get rfl) rfl ⟨by decide,trivial⟩ rfl rfl rfl (by decide)
  obtain ⟨z,k,hz⟩ := r
  exact ⟨z,k,trim hz [(146,u 4294967295),(145,u (if v = 2 then 1 else 0)),(61,u v)]
    ⟨rfl,rfl,rfl,trivial⟩ (by white_keep) (low hρ)⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Filter

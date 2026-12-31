import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttInverseBodySteps
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttInverseControlPass
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttResident

/-!
# The four butterflies of one group of the inverse transform kernel

Instructions 216..237 form the base of group `g`, the shared addresses of its
four positions and the table addresses of the first twiddle. Four butterflies
follow, each with the address words of its twiddle first:

| instructions | layer | lanes | results |
| --- | --- | --- | --- |
| 238..256 | `s` | 0, 1 | `r218`, `r222` |
| 257..283 | `s` | 2, 3 | `r245`, `r249` |
| 284..308 | `s + 1` | 0, 2 | `r270`, `r274` |
| 309..333 | `s + 1` | 1, 3 | `r295`, `r299` |

Every load precedes the four stores 334..337, which write the positions of
lanes 0, 1, 2, 3 from `r270`, `r295`, `r274`, `r299`.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Inverse
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Transform

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

noncomputable section

variable {T : Type} {P : Machine T} {t : T} {M N : Mem} {a : Thread} {ρ : SymRegs}
  {c s g p k : ℕ} [Fact p.Prime] {tab : Table p} {x : ℕ → ZMod p}

local notation "pos" => Ownership.position

/-! ## Registers -/

/-- The registers of a pass that all four butterflies keep: the base in `r185`,
the shared addresses `r187`, `r190`, `r193`, `r195` of lanes 0..3, the positions
`r188` and `r191` of lanes 1 and 2, the group, the twiddle shifts and masks and
the loop registers. -/
def held (s g : ℕ) : SymRegs :=
  [(185,u (pos s g 0)),(187,u (1024+4*pos s g 0)),(188,u (pos s g 1)),
    (190,u (1024+4*pos s g 1)),(191,u (pos s g 2)),(193,u (1024+4*pos s g 2)),
    (195,u (1024+4*pos s g 3)),(164,u g),(168,u (10-(s+2))),(170,u (2^(s+2)-1)),
    (171,u (10-(s+1))),(173,u (2^(s+1)-1)),
    (146,u 256),(147,u s),(148,flag s),(149,u (10-s))]

/-- The shared address of the staged twiddle of lane `k` in layer `s + l`. -/
def power (s l g k : ℕ) : UInt64 := u (1024+4*(1024+Ownership.twiddle s l (pos s g k)))

/-- The shared address of its staged Shoup word. -/
def shoup (s l g k : ℕ) : UInt64 := u (1024+4*(1536+Ownership.twiddle s l (pos s g k)))

/-- Lanes 0 and 1 after layer `s`. -/
def lower (tab : Table p) (x : ℕ → ZMod p) (s g : ℕ) : SymRegs :=
  (218,value (tab.layer false s x) (pos s g 0))::(222,value (tab.layer false s x) (pos s g 1))::
    held s g

/-- All four lanes after layer `s`. -/
def layered (tab : Table p) (x : ℕ → ZMod p) (s g : ℕ) : SymRegs :=
  (245,value (tab.layer false s x) (pos s g 2))::(249,value (tab.layer false s x) (pos s g 3))::
    lower tab x s g

/-- Lanes 0 and 2 after the pass, lanes 1 and 3 after layer `s`. -/
def even (tab : Table p) (x : ℕ → ZMod p) (s g : ℕ) : SymRegs :=
  (270,value (tab.pass false s x) (pos s g 0))::(274,value (tab.pass false s x) (pos s g 2))::
    (249,value (tab.layer false s x) (pos s g 3))::(222,value (tab.layer false s x) (pos s g 1))::
    held s g

/-- All four lanes after the pass. -/
def outputs (tab : Table p) (x : ℕ → ZMod p) (s g : ℕ) : SymRegs :=
  (295,value (tab.pass false s x) (pos s g 1))::(299,value (tab.pass false s x) (pos s g 3))::
    (270,value (tab.pass false s x) (pos s g 0))::(274,value (tab.pass false s x) (pos s g 2))::
    held s g

/-! ## Address words -/

/-- Instructions 216..219. -/
abbrev baseOf (s g : ℕ) : UInt64 := baseWord (u g) (u s) (u (s+2)) (u (2^s-1))

omit [Fact p.Prime] in
theorem baseOf_eq (hs : Ownership.Pass s) (hg : g < 256) : baseOf s g = u (pos s g 0) := by
  have p0 : pos s g 0 = Ownership.base s g := by simp [Ownership.position]
  rw [p0]
  exact baseWord_eq hs hg

/-- The table addresses of a twiddle of layer `s`. -/
theorem table0 (hs : Ownership.Pass s) (hg : g < 256) (hk : k < 4) (h : Ownership.Lower 0 k) :
    tableWord (u 1024) (twiddleWord (u (pos s g k)) (u (2^(s+1)-1)) (u (10-(s+1)))) (u 1024) =
      power s 0 g k ∧
    tableWord (u 1024) (twiddleWord (u (pos s g k)) (u (2^(s+1)-1)) (u (10-(s+1)))) (u 1536) =
      shoup s 0 g k := by
  rw [twiddleWord_zero hs (Ownership.position_lt hs hg hk)]
  exact ⟨tableWord_twiddle hs (.inl rfl) hk h,tableWord_shoup hs (.inl rfl) hk h⟩

/-- The table addresses of a twiddle of layer `s + 1`. -/
theorem table1 (hs : Ownership.Pass s) (hg : g < 256) (hk : k < 4) (h : Ownership.Lower 1 k) :
    tableWord (u 1024) (twiddleWord (u (pos s g k)) (u (2^(s+2)-1)) (u (10-(s+2)))) (u 1024) =
      power s 1 g k ∧
    tableWord (u 1024) (twiddleWord (u (pos s g k)) (u (2^(s+2)-1)) (u (10-(s+2)))) (u 1536) =
      shoup s 1 g k := by
  rw [twiddleWord_one hs (Ownership.position_lt hs hg hk)]
  exact ⟨tableWord_twiddle hs (.inr rfl) hk h,tableWord_shoup hs (.inr rfl) hk h⟩

/-! ## Instructions 216..333 -/

variable {R : WriteSet}

omit [Fact p.Prime] in
/-- Instructions 216..237: the base, the four slots and the first table addresses. -/
theorem addresses (hk : Loaded P t) (hρ : below 145 ρ = true) (hs : Ownership.Pass s)
    (hg : g < 256) (h : Reached P t R M N a 216 (pass s g p ρ)) :
    Reached P t R M N a 238
      (((200,power s 0 g 0)::(203,shoup s 0 g 0)::held s g) ++ kept g p ρ) := by
  have hb := baseOf_eq hs hg
  have p0 : pos s g 0 = Ownership.base s g := by simp [Ownership.position]
  have e187 : slotWord (u 1024) (baseOf s g) = u (1024+4*pos s g 0) := by
    rw [hb,p0,slotWord_base hs hg,p0]
  have e188 : laneWord (u (1*2^s)) (baseOf s g) = u (pos s g 1) := by
    rw [hb,p0,laneWord_eq hs hg (k := 1) (by decide)]
  have e190 : slotWord (slotWord (u 1024) (baseOf s g)) (u (1*2^s)) = u (1024+4*pos s g 1) := by
    rw [hb,p0,slotWord_position hs hg (k := 1) (by decide)]
  have e191 : laneWord (u (2*2^s)) (baseOf s g) = u (pos s g 2) := by
    rw [hb,p0,laneWord_eq hs hg (k := 2) (by decide)]
  have e193 : slotWord (slotWord (u 1024) (baseOf s g)) (u (2*2^s)) = u (1024+4*pos s g 2) := by
    rw [hb,p0,slotWord_position hs hg (k := 2) (by decide)]
  have e195 : slotWord (slotWord (u 1024) (baseOf s g)) (u (3*2^s)) = u (1024+4*pos s g 3) := by
    rw [hb,p0,slotWord_position hs hg (k := 3) (by decide)]
  have et := table0 hs hg (k := 0) (by decide) lower_used.1
  rw [← hb] at et
  refine h.reads (κ := kept g p ρ) hk 22 [] ((200,power s 0 g 0)::(203,shoup s 0 g 0)::held s g)
    rfl ⟨⟨congrArg some et.1,congrArg some et.2,congrArg some hb,congrArg some e187,
      congrArg some e188,congrArg some e190,congrArg some e191,congrArg some e193,
      congrArg some e195,?_⟩,?_⟩ (kept_lt hρ)
  · ntt_kept
  · ntt_frame

/-- Instructions 238..256: lanes 0 and 1 of layer `s`. -/
theorem lanes01 (hk : Loaded P t) (arr : Tile (P.env t) c) (hρ : below 145 ρ = true)
    (hs : Ownership.Pass s) (hg : g < 256) (m : Resident tab false c x M)
    (h : Reached P t (reads c s g) M N a 238
      (((200,power s 0 g 0)::(203,shoup s 0 g 0)::held s g) ++ kept g p ρ)) :
    Reached P t (reads c s g) M N a 257 (lower tab x s g ++ kept g p ρ) := by
  have tb := m.table (g := g) arr hs (.inl rfl) (k := 0) (by decide) lower_used.1
  have e := inverse_pair tab hs (.inl rfl) hg (k := 0) (by decide) lower_used.1 x
  refine h.reads (κ := kept g p ρ) hk 19
    [factor tab false (Ownership.twiddle s 0 (pos s g 0)),value x (pos s g 1),
      quotient tab false (Ownership.twiddle s 0 (pos s g 0)),value x (pos s g 0)]
    (lower tab x s g) rfl
    ⟨tb.1,m.load arr hs hg (k := 1) (by decide),tb.2,m.load arr hs hg (k := 0) (by decide),
      ⟨congrArg some e.1,congrArg some e.2,?_⟩,?_⟩ (kept_lt hρ)
  · ntt_kept
  · ntt_frame

/-- Instructions 257..264: the table addresses of lane 2 in layer `s`. -/
theorem tables2 (hk : Loaded P t) (hρ : below 145 ρ = true) (hs : Ownership.Pass s)
    (hg : g < 256) (h : Reached P t R M N a 257 (lower tab x s g ++ kept g p ρ)) :
    Reached P t R M N a 265
      (((227,power s 0 g 2)::(230,shoup s 0 g 2)::lower tab x s g) ++ kept g p ρ) := by
  have et := table0 hs hg (k := 2) (by decide) lower_used.2.1
  refine h.reads (κ := kept g p ρ) hk 8 []
    ((227,power s 0 g 2)::(230,shoup s 0 g 2)::lower tab x s g) rfl
    ⟨⟨congrArg some et.1,congrArg some et.2,?_⟩,?_⟩ (kept_lt hρ)
  · ntt_kept
  · ntt_frame

/-- Instructions 265..283: lanes 2 and 3 of layer `s`. -/
theorem lanes23 (hk : Loaded P t) (arr : Tile (P.env t) c) (hρ : below 145 ρ = true)
    (hs : Ownership.Pass s) (hg : g < 256) (m : Resident tab false c x M)
    (h : Reached P t (reads c s g) M N a 265
      (((227,power s 0 g 2)::(230,shoup s 0 g 2)::lower tab x s g) ++ kept g p ρ)) :
    Reached P t (reads c s g) M N a 284 (layered tab x s g ++ kept g p ρ) := by
  have tb := m.table (g := g) arr hs (.inl rfl) (k := 2) (by decide) lower_used.2.1
  have e := inverse_pair tab hs (.inl rfl) hg (k := 2) (by decide) lower_used.2.1 x
  refine h.reads (κ := kept g p ρ) hk 19
    [factor tab false (Ownership.twiddle s 0 (pos s g 2)),value x (pos s g 3),
      quotient tab false (Ownership.twiddle s 0 (pos s g 2)),value x (pos s g 2)]
    (layered tab x s g) rfl
    ⟨tb.1,m.load arr hs hg (k := 3) (by decide),tb.2,m.load arr hs hg (k := 2) (by decide),
      ⟨congrArg some e.1,congrArg some e.2,?_⟩,?_⟩ (kept_lt hρ)
  · ntt_kept
  · ntt_frame

/-- Instructions 284..291: the table addresses of lane 0 in layer `s + 1`. -/
theorem tables0 (hk : Loaded P t) (hρ : below 145 ρ = true) (hs : Ownership.Pass s)
    (hg : g < 256) (h : Reached P t R M N a 284 (layered tab x s g ++ kept g p ρ)) :
    Reached P t R M N a 292
      (((254,power s 1 g 0)::(257,shoup s 1 g 0)::layered tab x s g) ++ kept g p ρ) := by
  have et := table1 hs hg (k := 0) (by decide) lower_used.2.2.1
  refine h.reads (κ := kept g p ρ) hk 8 []
    ((254,power s 1 g 0)::(257,shoup s 1 g 0)::layered tab x s g) rfl
    ⟨⟨congrArg some et.1,congrArg some et.2,?_⟩,?_⟩ (kept_lt hρ)
  · ntt_kept
  · ntt_frame

/-- Instructions 292..308: lanes 0 and 2 of layer `s + 1`. -/
theorem lanes02 (hk : Loaded P t) (arr : Tile (P.env t) c) (hρ : below 145 ρ = true)
    (hs : Ownership.Pass s) (hg : g < 256) (m : Resident tab false c x M)
    (h : Reached P t (reads c s g) M N a 292
      (((254,power s 1 g 0)::(257,shoup s 1 g 0)::layered tab x s g) ++ kept g p ρ)) :
    Reached P t (reads c s g) M N a 309 (even tab x s g ++ kept g p ρ) := by
  have tb := m.table (g := g) arr hs (.inr rfl) (k := 0) (by decide) lower_used.2.2.1
  have e := inverse_pair tab hs (.inr rfl) hg (k := 0) (by decide) lower_used.2.2.1
    (tab.layer false s x)
  refine h.reads (κ := kept g p ρ) hk 17
    [factor tab false (Ownership.twiddle s 1 (pos s g 0)),
      quotient tab false (Ownership.twiddle s 1 (pos s g 0))]
    (even tab x s g) rfl
    ⟨tb.1,tb.2,⟨congrArg some e.1,congrArg some e.2,?_⟩,?_⟩ (kept_lt hρ)
  · ntt_kept
  · ntt_frame

/-- Instructions 309..316: the table addresses of lane 1 in layer `s + 1`. -/
theorem tables1 (hk : Loaded P t) (hρ : below 145 ρ = true) (hs : Ownership.Pass s)
    (hg : g < 256) (h : Reached P t R M N a 309 (even tab x s g ++ kept g p ρ)) :
    Reached P t R M N a 317
      (((279,power s 1 g 1)::(282,shoup s 1 g 1)::even tab x s g) ++ kept g p ρ) := by
  have et := table1 hs hg (k := 1) (by decide) lower_used.2.2.2
  refine h.reads (κ := kept g p ρ) hk 8 []
    ((279,power s 1 g 1)::(282,shoup s 1 g 1)::even tab x s g) rfl
    ⟨⟨congrArg some et.1,congrArg some et.2,?_⟩,?_⟩ (kept_lt hρ)
  · ntt_kept
  · ntt_frame

/-- Instructions 317..333: lanes 1 and 3 of layer `s + 1`. -/
theorem lanes13 (hk : Loaded P t) (arr : Tile (P.env t) c) (hρ : below 145 ρ = true)
    (hs : Ownership.Pass s) (hg : g < 256) (m : Resident tab false c x M)
    (h : Reached P t (reads c s g) M N a 317
      (((279,power s 1 g 1)::(282,shoup s 1 g 1)::even tab x s g) ++ kept g p ρ)) :
    Reached P t (reads c s g) M N a 334 (outputs tab x s g ++ kept g p ρ) := by
  have tb := m.table (g := g) arr hs (.inr rfl) (k := 1) (by decide) lower_used.2.2.2
  have e := inverse_pair tab hs (.inr rfl) hg (k := 1) (by decide) lower_used.2.2.2
    (tab.layer false s x)
  refine h.reads (κ := kept g p ρ) hk 17
    [factor tab false (Ownership.twiddle s 1 (pos s g 1)),
      quotient tab false (Ownership.twiddle s 1 (pos s g 1))]
    (outputs tab x s g) rfl
    ⟨tb.1,tb.2,⟨congrArg some e.1,congrArg some e.2,?_⟩,?_⟩ (kept_lt hρ)
  · ntt_kept
  · ntt_frame

/-! ## Instructions 334..337 -/

/-- The four stores write the positions of the group and leave the registers. -/
theorem stores (hk : Loaded P t) (arr : Tile (P.env t) c) (hs : Ownership.Pass s)
    (hg : g < 256) (n : Resident tab false c (tab.pass false s x) N) {b : Thread}
    (h : Abs b 334 (outputs tab x s g ++ kept g p ρ)) :
    ∃ z, Lane P t blank M N b z (written (cells c s g)) ∧
      Abs z 338 (outputs tab x s g ++ kept g p ρ) := by
  obtain ⟨z₀,w₀,h₀⟩ := save (M := M) (low32 (off (u (1024+4*pos s g 0)) 0))
    (value (tab.pass false s x) (pos s g 0)) h hk rfl rfl rfl
    (n.store arr hs hg (k := 0) (by decide))
  obtain ⟨z₁,w₁,h₁⟩ := save (M := M) (low32 (off (u (1024+4*pos s g 1)) 0))
    (value (tab.pass false s x) (pos s g 1)) h₀ hk rfl rfl rfl
    (n.store arr hs hg (k := 1) (by decide))
  obtain ⟨z₂,w₂,h₂⟩ := save (M := M) (low32 (off (u (1024+4*pos s g 2)) 0))
    (value (tab.pass false s x) (pos s g 2)) h₁ hk rfl rfl rfl
    (n.store arr hs hg (k := 2) (by decide))
  obtain ⟨z₃,w₃,h₃⟩ := save (M := M) (low32 (off (u (1024+4*pos s g 3)) 0))
    (value (tab.pass false s x) (pos s g 3)) h₂ hk rfl rfl rfl
    (n.store arr hs hg (k := 3) (by decide))
  have none : ∀ l, blank l → blank l := fun _ h => h
  have apart {W : WriteSet} : ∀ l, W l → ¬ blank l := fun _ _ h => h
  exact ⟨z₃,w₀.follow (w₁.follow (w₂.follow (w₃.follow (Lane.nil (R := blank) z₃) none apart)
    none apart) none apart) none apart,h₃⟩

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Inverse

import PE.ExpLUT.Practical.ColumnRetry

/-! Calendar KeyGen reservations in CUDA word units and their Lean bit offsets. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape

/-- All offsets in the indexed CUDA interface count 64-bit words. -/
def E : ℕ := 8797921738752
def B : ℕ := 7801405440
def C : ℕ := 256 * B
def columnEnd (r : ℕ) := E + 256*r*B
def keyWords (r : ℕ) := columnEnd r + 4*E

def candidateStart (c r : ℕ) := if c = 0 then 0 else columnEnd r + (c-1)*E
def columnBase (r row t : ℕ) := E + (row*r+t)*B

theorem ext_size : Extension.slots calendar * Extension.width = E*64 := by
  rw [Extension.slots,Extension.calendar_slots]
  rfl

theorem col_size : columnBits calendar = B*64 := ColumnRetry.calendar_layout.2.1

theorem total_size (r : ℕ) : ColumnRetry.allocation calendar r = keyWords r * 64 := by
  rw [ColumnRetry.allocation, Extension.tapeBits,ext_size,ColumnRetry.region,col_size,
    keyWords,columnEnd, show calendar.W = 256 by rfl]
  ring

theorem at_column (r row t : ℕ) :
    ColumnRetry.start calendar r row t = columnBase r row t * 64 := by
  rw [ColumnRetry.start,columnBase,ext_size,col_size]
  ring

theorem at_extension (c r slot : ℕ) :
    Extension.offset (Extension.slots calendar) (ColumnRetry.region calendar r) slot c =
      (candidateStart c r + slot*384) * 64 := by
  rw [Extension.offset,candidateStart,ext_size,ColumnRetry.region,col_size,
    show calendar.W = 256 by rfl,show Extension.width = 384*64 by rfl]
  cases c <;> simp [columnEnd] <;> ring

abbrev Addresses (r : ℕ) := (Fin 5 × Fin E) ⊕ (Fin 256 × Fin r × Fin B)

def address {r : ℕ} : Addresses r → ℕ
  | .inl (c,i) => candidateStart c.val r + i.val
  | .inr (row,t,j) => columnBase r row.val t.val + j.val

/-- Equal-sized intervals for distinct columns and attempts. -/
theorem block_lt {r : ℕ} (row : Fin 256) (t : Fin r) : row.val*r+t.val < 256*r :=
  (Nat.add_lt_add_left t.isLt _).trans_le (by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ row.isLt)

theorem inside {r : ℕ} (row : Fin 256) (t : Fin r) (j : Fin B) :
    E ≤ columnBase r row.val t.val + j.val ∧
    columnBase r row.val t.val + j.val < columnEnd r := by
  have h := block_lt row t
  unfold columnBase columnEnd B at *
  omega

theorem between {r : ℕ} (c : Fin 5) (i : Fin E) :
    candidateStart c.val r + i.val < keyWords r ∧
      (candidateStart c.val r + i.val < E ∨
        columnEnd r ≤ candidateStart c.val r + i.val) := by
  unfold candidateStart keyWords columnEnd E B at *
  split <;> omega

theorem bound {r} (a : Addresses r) : address a < keyWords r := by
  rcases a with ⟨c,i⟩|⟨row,t,j⟩
  · exact (between (r := r) c i).1
  · exact (inside row t j).2.trans_le (Nat.le_add_right _ _)

theorem disjoint {r} : Function.Injective (address (r := r)) := by
  rintro (⟨a,i⟩|⟨u,t,j⟩) (⟨b,k⟩|⟨v,w,l⟩) h
  · simp only [address,candidateStart,columnEnd,E,B] at h
    split_ifs at h <;> congr 2 <;> apply Fin.ext <;> unfold E at * <;> omega
  · have h₁ := (between (r := r) a i).2
    have h₂ := inside v w l
    rw [address,address] at h
    omega
  · have h₁ := (between (r := r) b k).2
    have h₂ := inside u t j
    rw [address,address] at h
    omega
  · simp only [address,columnBase,B] at h
    have he : u.val*r+t.val = v.val*r+w.val ∧ j.val = l.val := by
      unfold B at *
      omega
    have hp : (u,t) = (v,w) := by
      apply finProdFinEquiv.injective
      apply Fin.ext
      simpa only [finProdFinEquiv_apply_val,mul_comm,add_comm] using he.1
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
    rw [Fin.ext he.2]

def index (r : ℕ) : Addresses r ≃ Fin (keyWords r) :=
  Equiv.ofBijective (fun a => ⟨address a,bound a⟩)
    (by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun _ _ h => disjoint (congrArg Fin.val h),?_⟩
      rw [Fintype.card_fin (keyWords r)]
      simp only [Addresses,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
        keyWords,columnEnd]
      ring)

/-- No gaps and no aliasing even among unused retry slots. -/
theorem coverage (r n : ℕ) (hn : n < keyWords r) :
    ∃! a : Addresses r, address a = n := by
  obtain ⟨a,h⟩ := (index r).surjective ⟨n,hn⟩
  have e : address a = n := congrArg Fin.val h
  exact ⟨a,e,fun b hb => disjoint (hb.trans e.symm)⟩

theorem observed_retry : columnBase 64 241 0 = 129126799245312 ∧
    columnBase 64 241 1 = 129134600650752 ∧
    columnBase 64 241 0 + B = columnBase 64 241 1 := by decide +kernel

#print axioms at_column
#print axioms at_extension
#print axioms coverage
#print axioms observed_retry

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

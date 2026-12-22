import PE.ExpLUT.Practical.CircuitUniformParse

/-! Load the fixed-width input prefix after the coin tape. Blank input cells become
false, with one extra bit recording whether the input length matched the codec exactly. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.EncNet
open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m q k r u v : ℕ} {α β : Type}

open CoinLoader.Gates Turing

open ExpLUTSaved.EncNet (Frame RawInput padded startStore readAll copy_spec copy_length loaded)
def initial (m n : ℕ) : Ctx (Frame m n) := by
  refine ⟨m+n+1,fun i a =>
    (i < m ∧ a = fun t => t.1.val[i]?.getD false) ∨
    (∃ j, i = m+j ∧ j < n ∧ a = fun t => t.2.val[j]?.getD false) ∨
    (i = m+n ∧ a = fun t => decide (t.2.val.length = n)),
    fun i t => if i < m then t.1.val[i]?.getD false else
      if i < m+n then t.2.val[i-m]?.getD false else decide (t.2.val.length = n),?_⟩
  rintro i a (⟨hi,rfl⟩|⟨j,rfl,hj,rfl⟩|⟨rfl,rfl⟩)
  · simp [hi]
  · simp [hj]
  · simp

def coins : Bus (initial m n) m (fun t => t.1.val) :=
  ⟨fun t => t.1.property,fun i hi => ⟨.cell i,by change i < m+n+1; omega,Or.inl ⟨hi,rfl⟩⟩⟩

def parse {a : FinitePE.Codec α} {W : Ctx (Frame m a.bits) → (Frame m a.bits → α) → Type}
    (h : Parser a W u) :
    Build (initial m a.bits) (u+verifyCost a.bits) W (fun t => a.get t.2.val) := by
  apply h.checked (x := padded) _ ⟨.cell (m+a.bits),Nat.lt_succ_self _,Or.inr (Or.inr ⟨rfl,rfl⟩)⟩
  · intro t ht
    apply List.ext_getElem
    · simp [padded,ht]
    · intro i hi hj
      simp [padded,List.getElem?_eq_getElem hj]
  · refine ⟨by simp [padded],?_⟩
    intro i hi
    refine ⟨.cell (m+i),by change m+i < m+a.bits+1; omega,Or.inr (Or.inl ⟨i,rfl,hi,?_⟩)⟩
    funext t
    simp [padded,hi]

theorem start_spec (h : m+n ≤ r) :
    Layout (initial m n) (startStore h) ∧ ∀ t, (startStore h t).out = [] := by
  have spec (t : Frame m n) := copy_spec h t.2.val t.1.val
  have mem (t : Frame m n) : (startStore h t).mem =
      Function.update (loaded h t.2.val t.1.val).mem ((m+n : ℕ) : ℤ)
        (some (decide (t.2.val.length = n))) := by
    have he : ((loaded h t.2.val t.1.val).acc &&
        t.2.val[(loaded h t.2.val t.1.val).cursor]?.isNone) =
          decide (t.2.val.length = n) := by
      rw [(spec t).1,(spec t).2.2.1]
      apply Bool.eq_iff_iff.mpr
      simp
      omega
    rw [←he]
    simp only [startStore,readAll,List.foldl_append]
    rfl
  constructor
  · intro i a ha _ t
    rcases ha with ⟨hi,rfl⟩|⟨j,rfl,hj,rfl⟩|⟨rfl,rfl⟩
    · rw [mem,Function.update_of_ne (by omega),(spec t).2.2.2.1 i hi,tapeOfList_ofNat]
    · rw [mem,Function.update_of_ne (by omega),(spec t).2.2.2.2 j hj]
      rfl
    · rw [mem,Function.update_self]; rfl
  · intro t
    simp only [startStore,readAll,List.foldl_append,List.foldl_cons,List.foldl_nil,evalGate,update,
      Option.toList_none,List.append_nil]
    exact (spec t).2.1

end
end ExpLUTSaved.Uniform.EncNet

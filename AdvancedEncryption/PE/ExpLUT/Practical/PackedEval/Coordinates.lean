import PE.ExpLUT.Practical.PackedEval.Bounded

namespace AdvancedEncryption.ExpLUT.Practical.PackedEval
open SigabaNeo.Lattices Cslib PackedRing FinitePE
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r t u w : ℕ}

open BlockSampler
variable {big : Bool} {X : Model big} {w : List Bool} {f : Factors}

theorem public_coord (h : Streamed big w a X) (ht : t<width big) (i : Fin N) :
    let m := tower big t
    let z := toWords big X m i
    bounded w ((a+(t*N+i.val)*128)*64) m = some z ∧ z<m := by
  have hr := h.accepted
  simp only [rns,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at hr
  obtain ⟨u,hu,_⟩ := hr
  have hm := (index_tower ht).1
  have hz := gather_at (gather_at hu (position hm)) i
  rw [position_get hm] at hz
  change bounded w (a*64+(index big (tower big t)*N+i.val)*FinitePE.ub) (tower big t) = some _ at hz
  have he := (canonical h.encoded hm i).1
  rw [read_at _ _ _ ht,offset,zero_mul,zero_add,inputWords,
    show (t*N+i.val)/N=t by have := i.isLt;unfold N at *;omega] at he
  rw [(index_tower ht).2] at hz
  rw [hz,Option.getD_some] at he
  dsimp only
  rw [show (a+(t*N+i.val)*128)*64=a*64+(t*N+i.val)*FinitePE.ub by unfold FinitePE.ub;ring,
      ← he]
  exact ⟨hz,bounded_lt hz (valid hm)⟩

def chiParams (f : Factors) : IntegerTable.Parameters :=
  ⟨0,⌊calendar.sigmaChi*IntegerTable.unit⌋₊,f⟩

theorem error_coord (h : noiseAt f w big a = some X) (i : Fin N) :
    ∃ z : ℤ, gaussian (chiParams f) w ((a+i.val*384)*64)=some z ∧
      |z|≤31 ∧ X i = z := by
  rw [noiseAt,noisePoly,ite_eq_right (by decide +kernel : calendar.sigmaChi ≠ 0)] at h
  have hz := gather_at h i
  simp only [bind,Option.bind_eq_some_iff,Option.any] at hz
  obtain ⟨z,hz,he⟩ := hz
  split at he
  · cases he
  · rename_i hh
    refine ⟨z,?_,?_,(Option.some.inj he).symm⟩
    · rw [show (a+i.val*384)*64=a*64+i.val*FinitePE.db by rw [Slots.sizes.2.1];ring]
      exact hz
    · rw [← Int.natCast_natAbs]
      simp only [decide_eq_true_eq] at hh
      omega

theorem error_words (h : noiseAt f w big a = some X) :
    ∃ x : IP, (∀ i, gaussian (chiParams f) w ((a+i.val*384)*64)=some (x i) ∧ |x i|≤31) ∧
      ∀ m ∈ towers big, ∀ i : Fin N, packSigned x m i = put big X m i := by
  choose x hx using error_coord h
  exact ⟨x,fun i => ⟨(hx i).1,(hx i).2.1⟩,
    fun _ hm i => signed_unique (fun j => (hx j).2.1) (fun j => (hx j).2.2) hm i⟩

theorem secret_coord {q : Query} (h : Coins q f w) (i : Fin N) :
    ∃ v : ℕ, bounded w (i.val*128*64) 3=some v ∧ v<3 ∧ q.s i=(v:ℤ)-1 := by
  have hz := h.secret i
  simp only [ternary,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at hz
  obtain ⟨v,hv,he⟩ := hz
  refine ⟨v,?_,ternary_lt hv,?_⟩
  · rw [Nat.mul_assoc];exact hv
  · rw [Int.cast_natCast];exact he.symm

end
end AdvancedEncryption.ExpLUT.Practical.PackedEval

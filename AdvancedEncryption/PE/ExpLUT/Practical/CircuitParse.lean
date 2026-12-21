import PE.ExpLUT.Practical.CircuitRecipe

/-! Compositional inverse circuits for fixed-width codecs. A total candidate
is computed first. Checking its re-encoding rejects every noncanonical word. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.EncNet
open Net RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m q k r u v : ℕ} {α β : Type}

open FinitePE

def Both (W : Ctx S → (S → α) → Prop) (V : Ctx S → (S → β) → Prop)
    (G : Ctx S) (x : S → α × β) :=
  W G (fun t => (x t).1) ∧ V G (fun t => (x t).2)

def Index (G : Ctx S) (x : S → Fin n) := Word G (fun t => (x t).val)

variable {W : Ctx S → (S → α) → Prop} {V : Ctx S → (S → β) → Prop}
theorem sb (a : Stable W) (b : Stable V) : Stable (Both W V) :=
  fun _ _ e _ w => ⟨a e w.1,b e w.2⟩
theorem si : Stable (S := S) (@Index S n) := fun _ _ e _ h j => (h j).inc e
theorem sk : Stable (S := S) Known := fun _ _ e _ h => h.inc e

def Bits (G : Ctx S) (n : ℕ) (x : S → List Bool) :=
  (∀ t, (x t).length = n) ∧ ∀ i, i < n → Known G (fun t => (x t)[i]?.getD false)

theorem Bits.up {x : S → List Bool} (h : Bits G n x) (e : G ⊆ H) :
    Bits H n x := ⟨h.1,fun i hi => (h.2 i hi).inc e⟩
theorem Bits.slice {x : S → List Bool} (h : Bits G n x) (i j : ℕ) (hi : i+j ≤ n) :
    Bits G j (fun t => ((x t).drop i).take j) := by
  refine ⟨fun t => by simp only [List.length_take,List.length_drop,h.1]; omega,?_⟩
  intro a ha
  simpa only [List.getElem?_take,ha,ite_true,List.getElem?_drop] using
    h.2 (i+a) (by omega)

def pre (z : S → α) (D : Ctx α) : Ctx S := {a | ∃ b ∈ D, a = b ∘ z}

theorem pull {A B : Ctx α} (z : S → α) (p : Plan A B u)
    (h : pre z A ⊆ G) : ∃ H, Plan G H u ∧ pre z B ⊆ H := by
  induction p generalizing G with
  | nil => exact ⟨_,.nil,h⟩
  | weaken _ e ih =>
    obtain ⟨_,p,r⟩ := ih h
    exact ⟨_,p.weaken e,r⟩
  | seq _ _ i j =>
    obtain ⟨_,p,w⟩ := i h
    obtain ⟨_,r,o⟩ := j w
    exact ⟨_,p.seq r,o⟩
  | @op D a b ha hb f =>
    have src {x} (hx : Known D x) : Known G (x ∘ z) := by
      rcases hx with e|⟨d,rfl⟩
      · exact Or.inl (h ⟨x,e,rfl⟩)
      · exact kc d
    let p := Plan.op (src ha) (src hb) f
    refine ⟨_,p,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    rcases Set.mem_insert_iff.mp hx with rfl|e
    · exact Set.mem_insert _ _
    · exact p.sub (h ⟨_,e,rfl⟩)

theorem via {D : Ctx α} {a : Sig α} {z : S → α} (h : pre z D ⊆ G)
    (w : Known D a) : Known G (fun t => a (z t)) := by
  rcases w with w|⟨b,rfl⟩
  · exact Or.inl (h ⟨_,w,rfl⟩)
  · exact kc b

theorem Bits.word {x : S → List Bool} (h : Bits G n x) :
    Word G (fun t => Secret.value 0 (x t)) ∧ Net.Fits (fun t => Secret.value 0 (x t)) n := by
  let z (t : S) : Tape n := ⟨x t,h.1 t⟩
  have eq (t : S) : Net.read 0 n (z t).val = Secret.value 0 (x t) := by
    simp [Net.read,slot,z,List.take_of_length_le (h.1 t).le]
  refine ⟨fun j => ?_,fun t => by dsimp only; rw [←eq]; exact read_lt _ _ _ (by rw [(z t).property]; omega)⟩
  have p : pre z (src n) ⊆ G ∪ {a | ∃ d, a = fun _ => d} := by
    rintro _ ⟨_,⟨i,hi,rfl⟩,rfl⟩
    exact h.2 i hi
  have y := via p (read_word 0 n (by omega : 0+n ≤ n) j)
  simp only [eq] at y
  exact y.elim (fun a => a) Or.inr

structure Parser (a : Codec α) (W : Ctx S → (S → α) → Prop) (u : ℕ) : Prop where
  stable : Stable W
  out : ∀ ⦃G y⦄, W G y → Encoded a G y
  inv : ∀ ⦃G x⦄, Bits G a.bits x → ∃ H, Plan G H u ∧ ∃ y, W H y ∧
    ∀ t z, x t = a.code.enc z → y t = z

variable {a : Codec α} {b : Codec β}

theorem Parser.prod (c : Parser a W u) (d : Parser b V v) :
    Parser (a.pair b) (Both W V) (u+v) := by
  refine ⟨sb c.stable d.stable,fun _ _ h => pair (c.out h.1) (d.out h.2),?_⟩
  intro G x h
  change Bits G (a.bits+b.bits) x at h
  obtain ⟨_,p,y,w,e⟩ := c.inv (h.slice 0 a.bits (by omega))
  obtain ⟨_,r,z,o,f⟩ := d.inv ((h.slice a.bits b.bits le_rfl).up p.sub)
  refine ⟨_,p.seq r,fun t => (y t,z t),⟨c.stable r.sub w,o⟩,?_⟩
  intro t i hi
  apply Prod.ext
  · apply e
    rw [hi,List.drop_zero]
    exact a.code.prod_take b.code i
  · apply f
    rw [hi]
    change (((a.code.prod b.code).enc i).drop a.bits).take b.bits = _
    rw [a.code.prod_drop,List.take_of_length_le (b.code.length _).le]

theorem Parser.vec (c : Parser a W u) (n : ℕ) :
    Parser (a.vec n) (Vec n W) (n*u) := by
  refine ⟨sv _ c.stable,fun _ _ h => encodeVec fun i => c.out (h i),?_⟩
  intro G x h
  have len : (a.vec n).bits = n*a.bits := by
    change (List.finRange n).length*a.bits = _
    rw [List.length_finRange]
  rw [len] at h
  let P (i : Fin n) (K : Ctx S) := ∃ y, W K y ∧
    ∀ t (z : Fin n → α), x t = (a.vec n).code.enc z → y t = z i
  have step (i : Fin n) (K : Ctx S) (e : G ⊆ K) : ∃ L, Plan K L u ∧ P i L := by
    have hi := Nat.mul_le_mul_right a.bits i.isLt
    rw [Nat.succ_mul] at hi
    obtain ⟨_,p,y,w,j⟩ := c.inv ((h.slice _ _ hi).up e)
    refine ⟨_,p,y,w,fun t z eq => j t _ ?_⟩
    rw [eq]
    have fl : i.val < (Enum.list (α := Fin n)).length := by
      change i.val < (List.finRange n).length
      simp
    have E := a.code.fun_block z i.val fl
    have ee : (Enum.list (α := Fin n))[i.val] = i := by
      change (List.finRange n)[i.val] = _
      simp
    rw [ee] at E
    exact E
  have many (l : Finset (Fin n)) :
      ∃ K, Plan G K (l.card*u) ∧ ∀ i ∈ l, P i K := by
    induction l using Finset.induction_on with
    | empty => exact ⟨_,Plan.nil.weaken (Nat.zero_le _),by simp⟩
    | @insert i l hi ih =>
      obtain ⟨_,p,w⟩ := ih
      obtain ⟨_,r,v⟩ := step i _ p.sub
      rw [Finset.card_insert_of_notMem hi,Nat.succ_mul]
      refine ⟨_,p.seq r,fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|e
      · exact v
      obtain ⟨z,k,d⟩ := w j e
      exact ⟨z,c.stable r.sub k,d⟩
  obtain ⟨_,p,w⟩ := many Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at p
  choose y d e using fun i => w i (Finset.mem_univ i)
  exact ⟨_,p,fun t i => y i t,d,fun t z he => funext fun i => e i t z he⟩

theorem packed {x : S → ℕ} (w : Word G x) (k : ℕ) :
    ∃ os : List (Sig S), (∀ i ∈ os, Known G i) ∧
      ∀ t, os.map (fun f => f t) = SigabaNeo.Tape.Reject.msbBits k (x t) := by
  refine ⟨Noise.Packed x k,?_,fun t => (Noise.packed_eq x k t).trans (CDT.msb_actual _ _)⟩
  intro i hi
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
  exact w j

theorem scalar (hp : 0 < q) (hq : q ≤ 2^k) :
    Parser (S := S) (Codec.poly n q k hp hq) (Vec n Z) (n*(k*modStep k)) := by
  let : NeZero q := ⟨hp.ne'⟩
  unfold Codec.poly
  apply Parser.vec
  refine ⟨sz,fun _ _ w => packed w k,?_⟩
  intro G x h
  change Bits G k x at h
  obtain ⟨_,p,w⟩ := RingNet.cast hq h.word.1 h.word.2
  refine ⟨_,p,_,w,?_⟩
  intro t z e
  change x t = SigabaNeo.Tape.Reject.msbBits k z.val at e
  simp only [e,← CDT.msb_actual,CDT.value_msb k z.val ((ZMod.val_lt _).trans_le hq),
    ZMod.natCast_zmod_val]

theorem indexParser (hn : 0 < n) :
    Parser (S := S) (finCode n) Index (n*modStep n) := by
  refine ⟨si,fun _ _ w => packed w n,?_⟩
  intro G x h
  change Bits G n x at h
  obtain ⟨_,p,w⟩ := reduce n hn n.lt_two_pow_self.le h.word.1 h.word.2
  refine ⟨_,p,fun t => ⟨_,Nat.mod_lt (Secret.value 0 (x t)) hn⟩,w,?_⟩
  intro t z e
  change x t = SigabaNeo.Tape.Reject.msbBits n z.val at e
  apply Fin.ext
  simp only [e,← CDT.msb_actual,CDT.value_msb n z.val (z.isLt.trans n.lt_two_pow_self),
    Nat.mod_eq_of_lt z.isLt]

theorem bitParser : Parser (S := S) bit Known 0 := by
  refine ⟨sk,fun _ y h => ⟨[y],by simp [h],fun _ => rfl⟩,?_⟩
  intro G x h
  refine ⟨_,.nil,_,h.2 0 (by exact Nat.zero_lt_one),?_⟩
  intro t z e
  change x t = [z] at e
  simp [e]

end
end ExpLUTSaved.EncNet

namespace ExpLUTSaved.EncNet
open Net RingNet FinitePE
noncomputable section
variable {S : Type} {G : Ctx S} {n m u : ℕ} {α : Type}
variable {W : Ctx S → (S → α) → Prop} {a : Codec α}

theorem bitsOfEnc {y : S → α} (h : Encoded a G y) :
    Bits G a.bits (fun t => a.code.enc (y t)) := by
  obtain ⟨os,w,e⟩ := h
  refine ⟨fun _ => a.code.length _,fun i hi => ?_⟩
  by_cases hs : i < os.length
  · have d := w _ (List.getElem_mem hs)
    convert d using 1
    funext t
    dsimp only
    rw [← e,List.getElem?_map,List.getElem?_eq_getElem hs]
    rfl
  · convert kc false using 1
    funext t
    dsimp only
    rw [← e,List.getElem?_map,List.getElem?_eq_none (by omega)]
    rfl

def verifyCost (n : ℕ) := n*1 + n + 1
theorem compare {x y : S → List Bool} (a : Bits G n x) (b : Bits G n y)
    {flag : Sig S} (c : Known G flag) :
    ∃ H, Plan G H (verifyCost n) ∧
      Known H (fun t => flag t && decide (x t = y t)) := by
  let q (t : S) (i : Fin n) :=
    decide ((x t)[i.val]?.getD false = (y t)[i.val]?.getD false)
  obtain ⟨_,p,w⟩ := vector sk (u := 1) (x := q) (G := G)
    (fun i _ e => gate ((a.2 _ i.isLt).inc e) ((b.2 _ i.isLt).inc e) (fun u v => decide (u=v)))
  obtain ⟨_,r,k⟩ := allFlags (a := q) w
  obtain ⟨_,s,o⟩ := gate (c.up (p.seq r)) k (· && ·)
  refine ⟨_,(p.seq r).seq s,?_⟩
  convert o using 1
  funext t
  have h : (∀ i, q t i) ↔ x t = y t := by
    constructor
    · intro e
      apply List.ext_getElem ((a.1 t).trans (b.1 t).symm)
      intro i hi hj
      have hh := e ⟨i,hi.trans_eq (a.1 t)⟩
      simpa [q,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] using hh
    · intro e i
      simp [q,e]
  simp only [h]

theorem Parser.checked (c : Parser a W u) {x y : S → List Bool} (h : Bits G a.bits x)
    (flag : Known G (fun t => decide ((y t).length = a.bits)))
    (eq : ∀ t, (y t).length = a.bits → x t = y t) :
    Build G (u+verifyCost a.bits) W (fun t => a.get (y t)) := by
  obtain ⟨_,p,z,w,e⟩ := c.inv h
  obtain ⟨_,r,k⟩ := compare (h.up p.sub) (bitsOfEnc (c.out w)) (flag.up p)
  have ok (t : S) (hs : (a.get (y t)).isSome) :
      (y t).length = a.bits ∧ x t = a.code.enc (z t) ∧ a.get (y t) = some (z t) := by
    obtain ⟨v,hv⟩ : ∃ v, a.code.enc v = y t := by
      by_contra hn
      simp [Codec.get,hn] at hs
    have hl : (y t).length = a.bits := hv ▸ a.code.length v
    have he := (eq t hl).trans hv.symm
    rw [e t v he]
    exact ⟨hl,he,by rw [← hv,Codec.get_enc]⟩
  refine ⟨_,p.seq r,?_,z,c.stable r.sub w,fun t ht => (ok t ht).2.2⟩
  convert k using 1
  funext t
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro ht
    exact ⟨(ok t ht).1,(ok t ht).2.1⟩
  · rintro ⟨hl,hv⟩
    rw [←eq t hl,hv,Codec.get_enc]
    rfl

end
end ExpLUTSaved.EncNet

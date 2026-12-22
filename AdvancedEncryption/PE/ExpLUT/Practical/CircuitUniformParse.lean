import PE.ExpLUT.Practical.CircuitUniformEncode

/-! Compositional inverse circuits for fixed-width codecs. A total candidate
is computed first. Checking its re-encoding rejects every noncanonical word. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.EncNet
open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m q k r u v : ℕ} {α β : Type}

open FinitePE

def Both (W : Ctx S → (S → α) → Type) (V : Ctx S → (S → β) → Type)
    (G : Ctx S) (x : S → α × β) :=
  W G (fun t => (x t).1) ×' V G (fun t => (x t).2)

def Index (G : Ctx S) (x : S → Fin n) := Word G (fun t => (x t).val)

variable {W : Ctx S → (S → α) → Type} {V : Ctx S → (S → β) → Type}
def sb (a : Stable W) (b : Stable V) : Stable (Both W V) :=
  fun _ _ e _ w => ⟨a e w.1,b e w.2⟩
def si : Stable (S := S) (@Index S n) := fun _ _ e _ h j => (h j).inc e
def sk : Stable (S := S) Known := fun _ _ e _ h => h.inc e

def Bits (G : Ctx S) (n : ℕ) (x : S → List Bool) :=
  (∀ t, (x t).length = n) ×' ∀ i, i < n → Known G (fun t => (x t)[i]?.getD false)

def Bits.up {x : S → List Bool} (h : Bits G n x) (e : G ≼ₛ H) :
    Bits H n x := ⟨h.1,fun i hi => (h.2 i hi).inc e⟩
def Bits.slice {x : S → List Bool} (h : Bits G n x) (i j : ℕ) (hi : i+j ≤ n) :
    Bits G j (fun t => ((x t).drop i).take j) := by
  refine ⟨fun t => by simp only [List.length_take,List.length_drop,h.1]; omega,?_⟩
  intro a ha
  simpa only [List.getElem?_take,ha,ite_true,List.getElem?_drop] using
    h.2 (i+a) (by omega)

def Bits.word {x : S → List Bool} (h : Bits G n x) :
    Word G (fun t => Secret.value 0 (x t)) ×' Net.Fits (fun t => Secret.value 0 (x t)) n := by
  have eq (t : S) : ExpLUTSaved.Net.read 0 n (x t) = Secret.value 0 (x t) := by
    simp [ExpLUTSaved.Net.read,slot,List.take_of_length_le (h.1 t).le]
  refine ⟨?_,fun t => by dsimp only; rw [←eq]; exact ExpLUTSaved.Net.read_lt _ _ _ (by rw [h.1 t]; omega)⟩
  have w := Net.Bus.word (G := G) (m := n) (coin := x) h 0 n (by omega)
  simpa only [eq] using w

structure Parser (a : Codec α) (W : Ctx S → (S → α) → Type) (u : ℕ) where
  stable : Stable W
  out : ∀ ⦃G y⦄, W G y → Encoded a G y
  inv : ∀ ⦃G x⦄, Bits G a.bits x → Σ H, Plan G H u ×' Σ y, W H y ×'
    ∀ t z, x t = a.code.enc z → y t = z

variable {a : Codec α} {b : Codec β}

def Parser.prod (c : Parser a W u) (d : Parser b V v) :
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

def Parser.vec (c : Parser a W u) (n : ℕ) :
    Parser (a.vec n) (Vec n W) (n*u) := by
  refine ⟨sv _ c.stable,fun _ _ h => encodeVec fun i => c.out (h i),?_⟩
  intro G x h
  have len : (a.vec n).bits = n*a.bits := by
    change (List.finRange n).length*a.bits = _
    rw [List.length_finRange]
  rw [len] at h
  let P (i : Fin n) (K : Ctx S) := Σ y, W K y ×'
    ∀ t (z : Fin n → α), x t = (a.vec n).code.enc z → y t = z i
  have step (i : Fin n) (K : Ctx S) (e : G ≼ₛ K) : Σ L, Plan K L u ×' P i L := by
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
  have stable : ∀ i, ∀ ⦃D H⦄, D ≼ₛ H → P i D → P i H := by
    rintro _ _ _ e ⟨y,w,h⟩
    exact ⟨_,c.stable e w,h⟩
  obtain ⟨_,p,w⟩ := many P stable step
  exact ⟨_,p,fun t i => (w i).1 t,fun i => (w i).2.1,
    fun t z he => funext fun i => (w i).2.2 t z he⟩

def scalar (hp : 0 < q) (hq : q ≤ 2^k) :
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

def indexParser (hn : 0 < n) :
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

def bitParser : Parser (S := S) bit Known 0 := by
  refine ⟨sk,fun _ y h => ⟨[⟨y,h⟩],fun _ => rfl⟩,?_⟩
  intro G x h
  refine ⟨_,.nil,_,h.2 0 (by exact Nat.zero_lt_one),?_⟩
  intro t z e
  change x t = [z] at e
  simp [e]

end
end ExpLUTSaved.Uniform.EncNet

namespace ExpLUTSaved.Uniform.EncNet
open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet FinitePE
section
variable {S : Type} {G : Ctx S} {n m u : ℕ} {α : Type}
variable {W : Ctx S → (S → α) → Type} {a : Codec α}

def bitsOfEnc {y : S → α} (h : Encoded a G y) :
    Bits G a.bits (fun t => a.code.enc (y t)) := by
  obtain ⟨os,e⟩ := h
  refine ⟨fun _ => a.code.length _,fun i hi => ?_⟩
  by_cases hs : i < os.length
  · have d := os[i].2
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
def compare {x y : S → List Bool} (a : Bits G n x) (b : Bits G n y)
    {flag : Sig S} (c : Known G flag) :
    Σ H, Plan G H (verifyCost n) ×'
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

def Parser.checked (c : Parser a W u) {x y : S → List Bool} (h : Bits G a.bits x)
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
end ExpLUTSaved.Uniform.EncNet

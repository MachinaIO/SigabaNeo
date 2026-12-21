import PE.ExpLUT.Practical.Correctness.Generated

/-! The encoded wiring of the protocol. An abort cannot be parsed as a shorter
valid public key, key or ciphertext. Truncation to the public-key prefix of
the Setup response discards exactly the secret field. -/
namespace AdvancedEncryption.ExpLUT.Practical.Correctness
open Cslib SigabaNeo.Lattices Compact PreimageSampling FinitePE
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000
variable {p : Params}

open BlockSampler SigabaNeo.Encode

variable {f : Factors} (H : Fits p) (body : KeyBody p f) (F : FinitePE.BP p)
  (x : Attr p) (b : Bool)

def protocol : Core p where
  setup := FinitePE.stage unitCode (masterCode H) (setupBits p) fun _ => FinitePE.setup p f
  keyGen := FinitePE.stage ((masterCode H).pair (bpCode p)) (keyCode H) body.bits
    fun a => body.run a.2 a.1.1 a.1.2
  enc := FinitePE.stage ((pkCode H).pair (attrCode p)) (ctCode H) (encBits p)
    fun a => enc f a.2.1 a.2.2 a.1
  dec := FinitePE.stage ((decCode H).pair (bpCode p)) bit 0
    fun a _ => some (decrypt H a.1.1 a.2 a.1.2.1 a.1.2.2)
  deterministic := rfl

theorem valid : (wiring H F x b).Valid (protocol H body) := by
  constructor
  · exact le_rfl
  · intro a ha
    change (a ++ (bpCode p).code.enc F).length ≤ (masterCode H).bits + (bpCode p).bits
    rw [List.length_append, FixedEnc.length]
    exact Nat.add_le_add_right (Stage.length_of_mem_law _ ha) _
  · intro a _
    change ((a.take (pkCode H).bits) ++ (attrCode p).code.enc (x,b)).length ≤
      (pkCode H).bits + (attrCode p).bits
    rw [List.length_append, FixedEnc.length]
    exact Nat.add_le_add_right (List.length_take_le _ _) _
  · intro a _ k hk t ht
    change ((a.take (pkCode H).bits ++ (k ++ t)) ++ (bpCode p).code.enc F).length ≤
      (pkCode H).bits + ((keyCode H).bits + (ctCode H).bits) + (bpCode p).bits
    rw [List.length_append, List.length_append, List.length_append, FixedEnc.length]
    exact Nat.add_le_add_right (Nat.add_le_add (List.length_take_le _ _)
      (Nat.add_le_add (Stage.length_of_mem_law _ hk) (Stage.length_of_mem_law _ ht))) _

theorem short_stage {α β : Type} (a : Codec α) (c : Codec β) (n : ℕ)
    (g : α → List Bool → Option β) (v w : List Bool) (h : v.length < a.bits) :
    (FinitePE.stage a c n g).eval v w = [] := by
  have empty : a.get v = none := by
    unfold Codec.get
    apply dite_eq_right
    rintro ⟨y,rfl⟩
    exact h.ne (a.code.length _)
  simp only [FinitePE.stage, empty]
  rfl

theorem vec_pos {α : Type} {n : ℕ} {a : Codec α} (hn : 0 < n) (ha : 0 < a.bits) :
    0 < (a.vec n).bits := by
  change 0 < (List.finRange n).length * a.bits
  rw [List.length_finRange]
  exact Nat.mul_pos hn ha

theorem codes_pos : 0 < (pkCode H).bits ∧ 0 < (keyCode H).bits ∧ 0 < (ctCode H).bits := by
  have hq := List.length_pos_iff.mpr H.alg.2.1.1
  have hw : 0 < (wide H).bits := by
    change 0 < (List.finRange p.n).length * (128*p.qPrimes.length)
    rw [List.length_finRange]
    exact Nat.mul_pos H.hn (Nat.mul_pos (by decide) hq)
  have hn : 0 < (narrow H).bits := by
    change 0 < (List.finRange p.n).length * (64*p.qPrimes.length)
    rw [List.length_finRange]
    exact Nat.mul_pos H.hn (Nat.mul_pos (by decide) hq)
  have ha := vec_pos (show 0 < p.mB from Nat.add_pos_right p.mBar (tau_pos H.alg)) hw
  have hl : 0 < p.keyLength := Nat.add_pos_right (outputStart p) (m_pos H.alg)
  exact ⟨Nat.add_pos_left (vec_pos (by decide : 0 < 2) ha) _, vec_pos hl hn,
    Nat.add_pos_left ha _⟩

theorem master_pos : 0 < (masterCode H).bits :=
  Nat.add_pos_left (codes_pos H).1 _

theorem master_take (K : PK p) (T : Trap p) :
    ((masterCode H).code.enc (K,T)).take (pkCode H).bits = (pkCode H).code.enc K :=
  FixedEnc.prod_take (pkCode H).code _ (K,T)

theorem key_eval (K : PK p) (T : Trap p) (u : List Bool) :
    (protocol H body).keyGen.eval ((wiring H F x b).keyInput ((masterCode H).code.enc (K,T))) u =
      (keyCode H).put (body.run F K T u) :=
  stage_eval ((masterCode H).pair (bpCode p)) (keyCode H) body.bits
    (fun a => body.run a.2 a.1.1 a.1.2) ((K,T),F) u

theorem enc_eval (K : PK p) (T : Trap p) (v : List Bool) :
    (protocol H body).enc.eval ((wiring H F x b).encInput ((masterCode H).code.enc (K,T))) v =
      (ctCode H).put (enc f x b K v) := by
  simp only [wiring, master_take]
  exact stage_eval ((pkCode H).pair (attrCode p)) (ctCode H) (encBits p)
    (fun a => enc f a.2.1 a.2.2 a.1) (K,x,b) v

theorem dec_eval (K : PK p) (T : Trap p) (k : Key p) (C : CT p) :
    (protocol H body).dec.eval ((wiring H F x b).decInput
      ((masterCode H).code.enc (K,T)) ((keyCode H).code.enc k) ((ctCode H).code.enc C)) [] =
      [decrypt H K F k C] := by
  simp only [wiring, master_take]
  exact stage_eval ((decCode H).pair (bpCode p)) bit 0
    (fun a _ => some (decrypt H a.1.1 a.2 a.1.2.1 a.1.2.2)) ((K,k,C),F) []

theorem dec_missing (a k t : List Bool)
    (hk : k.length ≤ (keyCode H).bits) (ht : t.length ≤ (ctCode H).bits)
    (bad : a = [] ∨ k = [] ∨ t = []) :
    (protocol H body).dec.eval ((wiring H F x b).decInput a k t) [] = [] := by
  apply short_stage
  change ((a.take (pkCode H).bits ++ (k ++ t)) ++ (bpCode p).code.enc F).length <
    (pkCode H).bits + ((keyCode H).bits + (ctCode H).bits) + (bpCode p).bits
  rw [List.length_append, List.length_append, List.length_append, FixedEnc.length]
  obtain ⟨ha,hk',ht'⟩ := codes_pos H
  have hl := List.length_take_le (pkCode H).bits a
  rcases bad with rfl | rfl | rfl <;> simp only [List.take_nil, List.length_nil] at * <;> omega

#print axioms valid
#print axioms codes_pos
#print axioms dec_missing
end
end AdvancedEncryption.ExpLUT.Practical.Correctness

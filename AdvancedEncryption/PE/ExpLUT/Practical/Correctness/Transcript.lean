import PE.ExpLUT.Practical.Correctness.Wire

/-! Complete transcripts for every logical tape and for padded physical replay.
The key and encryption stages both follow Setup. Encryption still runs if
KeyGen aborts. No decryption witnesses are handed to the machine. -/
namespace AdvancedEncryption.ExpLUT.Practical.Correctness
open Cslib SigabaNeo.Lattices Compact PreimageSampling FinitePE
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000
variable {p : Params}

open BlockSampler SigabaNeo.Encode Cslib.Probability
variable {f : Factors} (H : Fits p) (body : KeyBody p f) (F : FinitePE.BP p)
  (x : Attr p) (b : Bool)

/-- A prediction that uses no evaluation or decryption on the ciphertext.
It retains both intermediate messages even if just one stage aborts. -/
def report (A : Option (PK p × Trap p)) (k : Option (Key p)) (c : Option (CT p)) :
    Core.Transcript :=
  ((masterCode H).put A, (keyCode H).put k, (ctCode H).put c,
    if k.isSome && c.isSome then [b] else [])

def predict (A : Option (PK p × Trap p)) (u v : List Bool) : Core.Transcript :=
  report H b A (A.bind fun z => body.run F z.1 z.2 u) (A.bind fun z => enc f x b z.1 v)

def play (a : List Bool) (u v : List Bool) : Core.Transcript :=
  let C := protocol H body
  let w := wiring H F x b
  let key := C.keyGen.eval (w.keyInput a) u
  let ct := C.enc.eval (w.encInput a) v
  (a, key, ct, C.dec.eval (w.decInput a key ct) [])

theorem no_master (u v : List Bool) :
    play H body F x b [] u v = ([],[],[],[]) := by
  have hk : (protocol H body).keyGen.eval ((wiring H F x b).keyInput []) u = [] := by
    apply short_stage
    change ([] ++ (bpCode p).code.enc F).length < (masterCode H).bits + (bpCode p).bits
    rw [List.nil_append, FixedEnc.length]
    exact Nat.lt_add_of_pos_left (master_pos H)
  have hc : (protocol H body).enc.eval ((wiring H F x b).encInput []) v = [] := by
    apply short_stage
    simp only [wiring, List.take_nil, List.nil_append, FixedEnc.length]
    change (attrCode p).bits < (pkCode H).bits + (attrCode p).bits
    exact Nat.lt_add_of_pos_left (codes_pos H).1
  dsimp only [play]
  rw [hk,hc,dec_missing H body F x b [] [] [] (Nat.zero_le _) (Nat.zero_le _) (.inl rfl)]

theorem decode_report (margin : Safe p) (auth : F.result x = 0)
    (K : PK p) (T : Trap p) (v : List Bool) (key : Option (Key p)) (ct : Option (CT p))
    (hk : ∀ k, key = some k → GeneratedKey.Sound K F k) (hc : enc f x b K v = ct) :
    (protocol H body).dec.eval ((wiring H F x b).decInput
      ((masterCode H).code.enc (K,T)) ((keyCode H).put key) ((ctCode H).put ct)) [] =
      if key.isSome && ct.isSome then [b] else [] := by
  have bad := dec_missing H body F x b ((masterCode H).code.enc (K,T)) _ _
    ((keyCode H).length_put key) ((ctCode H).length_put ct)
  cases key with
  | none => exact bad (.inr (.inl rfl))
  | some k =>
    cases ct with
    | none => exact bad (.inr (.inr rfl))
    | some c =>
      exact (dec_eval H body F x b K T k c).trans
        (congrArg (fun z => [z]) (decrypt_generated H f F x b margin auth v (hk k rfl) hc))

theorem at_master (margin : Safe p) (auth : F.result x = 0)
    (w u v : List Bool) (A : Option (PK p × Trap p)) (hs : FinitePE.setup p f w = A) :
    play H body F x b ((masterCode H).put A) u v = predict H body F x b A u v := by
  cases A with
  | none => exact no_master H body F x b u v
  | some z =>
    obtain ⟨K,T⟩ := z
    change play H body F x b ((masterCode H).code.enc (K,T)) u v = _
    dsimp only [play]
    rw [key_eval, enc_eval, decode_report H body F x b margin auth K T v _
      (enc f x b K v) (fun k => body.sound F K T w u k hs) rfl]
    rfl

def expected (tape : List Bool) : Core.Transcript :=
  let A := FinitePE.setup p f (tape.take (setupBits p))
  let rest := tape.drop (setupBits p)
  predict H body F x b A (rest.take body.bits) (rest.drop body.bits)

/-- All encoded fields, including aborts, on an arbitrary joint tape. -/
theorem transcript (margin : Safe p) (auth : F.result x = 0) (tape : List Bool) :
    (protocol H body).transcript (wiring H F x b) tape = expected H body F x b tape := by
  let w := tape.take (setupBits p)
  let rest := tape.drop (setupBits p)
  have e : (protocol H body).setup.eval [] w = (masterCode H).put (FinitePE.setup p f w) :=
    stage_eval unitCode (masterCode H) (setupBits p) (fun _ => FinitePE.setup p f) () w
  change play H body F x b ((protocol H body).setup.eval [] w)
    (rest.take body.bits) (rest.drop body.bits) = _
  rw [e]
  exact at_master H body F x b margin auth w _ _ _ rfl

theorem joint (margin : Safe p) (auth : F.result x = 0) :
    (protocol H body).tmJoint (wiring H F x b) =
      (BitString.uniformList (protocol H body).tapeLength).map (expected H body F x b) := by
  rw [Core.tmJoint_tape _ _ (valid H body F x b)]
  exact congrArg (fun g => (BitString.uniformList _).map g)
    (funext (transcript H body F x b margin auth))

theorem saved (margin : Safe p) (auth : F.result x = 0)
    (tape ps pk pe pd : List Bool) (ht : tape.length = (protocol H body).tapeLength)
    (hs : ps.length = (masterCode H).bits + 2)
    (hk : pk.length = (masterCode H).bits + (bpCode p).bits + (keyCode H).bits + 2)
    (he : pe.length = (pkCode H).bits + (attrCode p).bits + (ctCode H).bits + 2)
    (hd : pd.length = (decCode H).bits + (bpCode p).bits + 1 + 2) :
    (protocol H body).tmTranscript (wiring H F x b) tape ps pk pe pd =
      pure (true, expected H body F x b tape) := by
  have ze : ps.length = 0 + (masterCode H).bits + 2 := by simpa using hs
  rw [Core.joint_fixed _ _ (valid H body F x b) _ _ _ _ _ ht ze hk he hd,
    transcript H body F x b margin auth]

#print axioms no_master
#print axioms decode_report
#print axioms transcript
#print axioms joint
#print axioms saved
end
end AdvancedEncryption.ExpLUT.Practical.Correctness

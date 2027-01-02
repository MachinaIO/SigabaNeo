import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Verdict

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND.Judge
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Store Compiled Compiled.Sum PtxSym
variable {C : Context} {r : C.Input} (p : Decide.Plan) (u : Buffers)

def flag (a : Ram C) (status : NatWire C) :=
  Ram.storeWord u (freeze u a) 3 p.s.drawStatus 4 status

theorem flag_eq (a : Ram C) (st : NatWire C) (r : C.Input) :
    view u ((flag p u a st).bits r) = u.save (p.flag (a.read r).memory (st.read r)) := by
  rw [flag,Ram.storeWord_eq rfl]
  exact save_eq _ _ _ (Ram.put_eq (Ram.memory _ _) _ _ _ _)

def remember (a : Ram C) :=
  if p.mode = .first then a.paint 3 p.baseCoin 8 (fun j ↦ decide (j < 3)) (comparison p a)
  else a

theorem remember_eq (a : Ram C) (r : C.Input) :
    (remember p a).read r = observe (p.remember (Sample.inputs p (a.read r)) (a.read r).memory) := by
  unfold remember Decide.Plan.remember
  split
  · rw [Ram.paint_eq (Ram.memory _ _)]
    simp only [comparison_eq]
  · exact Ram.memory ..

def save (a : Ram C) (x y : NatWire C) :=
  let b := (remember p a).paint 3 p.baseSum 4 (fun j ↦ decide (j < 11)) (word x)
  let c := b.paint 3 p.baseTail 4 (fun j ↦ decide (j < 8)) (word y)
  flag p u c (lit 5)

theorem save_eq' (a : Ram C) (x y : NatWire C) (r : C.Input) :
    view u ((save p u a x y).bits r) =
      u.save (p.save (Sample.inputs p (a.read r)) (x.read r) (y.read r) (a.read r).memory) := by
  rw [save,flag,Ram.storeWord_eq rfl]
  apply save_eq
  rw [Ram.put_eq (Ram.paint_eq (Ram.paint_eq (remember_eq p a r) _ _ _ _ _) _ _ _ _ _)]
  simp only [word_eq,read_lit,Decide.Plan.save,Decide.Plan.flag]

def endImage (a : Ram C) (x y : NatWire C) (z : Word C 2) :=
  let st := mux (Screening.refused z) (lit 4) (lit 0)
  Word.choose (Screening.tie z) (save p u a x y) (flag p u a st)

theorem endImage_eq (a : Ram C) (x y : NatWire C) {z : Word C 2} {q : Option Bool}
    (he : z.bits r = Gates.Binary.code q) :
    view u ((endImage p u a x y z).bits r) = u.save
      (p.endImage (Sample.inputs p (a.read r)) (x.read r) (y.read r) (a.read r).memory q) := by
  rw [endImage,Word.bits_choose,Screening.tie_eq he]
  cases q with
  | none => exact save_eq' ..
  | some b =>
    rw [ite_eq_right (by simp),flag_eq,read_mux,Screening.refused_eq he,read_lit,read_lit]
    cases b <;> rfl

def storeDecision (a : Ram C) (x y : NatWire C) (z : Word C 2) :=
  let key := a.word 7 p.s.keyStatus 4
  let locked := (Flag.lit (decide (p.mode = .first))).and (key.eq (lit 0)).inv
  let active := (a.word 3 p.s.drawStatus 4).eq (lit p.mode.expected)
  Word.choose locked (flag p u a key)
    (Word.choose active (endImage p u a x y z) (freeze u a))

theorem storeDecision_eq (a : Ram C) (x y : NatWire C) {z : Word C 2}
    (hx : x.read r = p.total (Sample.inputs p (a.read r)))
    (hy : y.read r = p.tail (Sample.inputs p (a.read r)) (x.read r))
    (he : z.bits r = Gates.Binary.code (p.outcome (Sample.inputs p (a.read r)) (x.read r))) :
    view u ((storeDecision p u a x y z).bits r) =
      u.save (p.image (Sample.inputs p (a.read r)) (a.read r).memory) := by
  have hk : (a.word 7 p.s.keyStatus 4).read r = (Sample.inputs p (a.read r)).keyFlag :=
    Ram.read_word ..
  have hd : (a.word 3 p.s.drawStatus 4).read r = (Sample.inputs p (a.read r)).drawFlag :=
    Ram.read_word ..
  simp only [storeDecision,Word.bits_choose,Flag.test_and,Flag.test_lit,Flag.test_inv,
    test_eq,hk,hd,read_lit,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
    decide_eq_false_iff_not,Decide.Plan.image,Decide.Plan.selected,ne_eq]
  split
  · rw [flag_eq,hk]
  split
  · rw [endImage_eq p u a x y he,hy,hx]
  · exact save_eq _ _ _ (Ram.memory _ _)

def record (a : Frame u C) (x : Word C 352) (y : Word C 256) :=
  let q := outcome p (wires u a) (ofWord x) (ofWord y)
  (a.cat (x.cat y)).share q fun b z ↦
    let d := Word.lower (Store.offset u 9) (352+256) b
    storeDecision p u (wires u (Word.upper (Store.offset u 9) (352+256) b))
      (ofWord (Word.upper 352 256 d)) (ofWord (Word.lower 352 256 d)) z

theorem record_eq (a : Frame u C) (x : Word C 352) (y : Word C 256) (r : C.Input)
    (hx : (x.bits r).toNat = p.total (Sample.inputs p (view u (a.bits r))))
    (hy : (y.bits r).toNat = p.tail (Sample.inputs p (view u (a.bits r))) (x.bits r).toNat) :
    view u ((record p u a x y).bits r) =
      u.save (p.image (Sample.inputs p (view u (a.bits r))) (view u (a.bits r)).memory) := by
  unfold record
  apply shared _ _ _ _ (fun v ↦ view u v = _)
  intro D d b z hb hz
  rw [Word.bits_cat,Word.bits_cat] at hb
  obtain ⟨ba,xy⟩ := Word.split_bits hb
  obtain ⟨bx,by'⟩ := Word.split_bits xy
  rw [outcome_eq _ _ _ _ _ (by rw [read_wires,read_ofWord,read_ofWord,hy]),
    read_wires,read_ofWord] at hz
  have h := storeDecision_eq p u
    (wires u (Word.upper (Store.offset u 9) (352+256) b))
    (ofWord (Word.upper 352 256 (Word.lower (Store.offset u 9) (352+256) b)))
    (ofWord (Word.lower 352 256 (Word.lower (Store.offset u 9) (352+256) b)))
    (z:=z) (r:=d) (by rw [read_wires,ba,read_ofWord,bx,hx])
    (by rw [read_wires,ba,read_ofWord,read_ofWord,bx,by',hy])
    (by rw [read_wires,ba,read_ofWord,bx]; exact hz)
  rw [read_wires,ba] at h
  exact h

def kernel : Kernel u (fun b ↦ u.save (p.image (Sample.inputs p b) b.memory)) where
  gates _ a := a.share (total p (wires u a)) fun b x ↦
    (b.cat x).share (tail p (wires u b) (ofWord x)) fun t y ↦
      record p u (Word.upper (Store.offset u 9) 352 t) (Word.lower (Store.offset u 9) 352 t) y
  correct _ a r := by
    apply shared _ _ _ _ (fun w ↦ view u w =
      u.save (p.image (Sample.inputs p (view u (a.bits r))) (view u (a.bits r)).memory))
    intro D s b x hb hx
    apply shared _ _ _ _ (fun w ↦ view u w = _)
    intro E d t y ht hy
    rw [Word.bits_cat] at ht
    obtain ⟨l,m⟩ := Word.split_bits ht
    rw [record_eq, l,hb]
    · rw [l,m,hb,hx,total_eq,read_wires]
    · rw [l,m,hy,tail_eq,read_wires,read_ofWord]

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.Judge

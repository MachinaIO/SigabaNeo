import PE.RingBTVW.GrowingBP
import SigabaNeoStd.Lattices.Homomorphic.BoolBuild
import SigabaNeoStd.Lattices.Homomorphic.Depth

/-! Compiling byte tables to shared NAND gates. At each layer one output wire is
materialized per state and all predecessors read that bank of wires. -/

namespace AdvancedEncryption.RingBTVW.LayerProgram
set_option maxRecDepth 4096

open SigabaNeo.Lattices SLP PE.BranchingProgram

private abbrev Source {ι : Type} (p : SLP ι) := {w : Wire ι // Valid p w}

private def extend {ι} {p q : SLP ι} (e : Ext p q) (w : Source p) : Source q :=
  ⟨w.val, w.property.ext e⟩

private structure Emitted {ι : Type} (p : SLP ι) (cost : ℕ) (v : (ι → Bool) → Bool) where
  code : SLP ι
  ext : Ext p code
  length : code.length = p.length + cost
  result : Source code
  value : ∀ x, bv x code result.val = v x

private def lookupCost : ℕ → ℕ
  | 0 => 0
  | n+1 => 2*lookupCost n + 4

private def lookup {ι : Type} (bits : List ι) (p : SLP ι)
    (leaf : List Bool → Source p) :
    Emitted p (lookupCost bits.length) (fun x => bv x p (leaf (bits.map x)).val) :=
  match bits with
  | [] => ⟨p, Ext.refl _, by simp [lookupCost], leaf [], fun _ => rfl⟩
  | b :: tail =>
    let hi := lookup tail p (fun bs => leaf (true::bs))
    let lo := lookup tail hi.code (fun bs => extend hi.ext (leaf (false::bs)))
    let m := muxW lo.code (.input b) hi.result.val lo.result.val
    have spec (x : ι → Bool) := muxW_spec x lo.code (.input b) hi.result.val lo.result.val
      trivial (hi.result.property.ext lo.ext) lo.result.property
    { code := m.1
      ext := hi.ext.trans (lo.ext.trans (spec (fun _ => false)).ext)
      length := by
        have hl : m.1.length = lo.code.length+4 := by simp [m, muxW, notW, addNand]
        rw [hl, lo.length, hi.length]
        simp [lookupCost]; omega
      result := ⟨m.2, (spec (fun _ => false)).valid⟩
      value := by
        intro x
        rw [(spec x).value, bv_ext x lo.ext hi.result.property, hi.value, lo.value]
        change (if x b then _ else bv x hi.code _) = _
        dsimp only [extend]
        rw [bv_ext x hi.ext (leaf (false :: tail.map x)).property]
        simp only [List.map_cons]
        cases x b <;> rfl }

private structure Bank {ι : Type} (k : ℕ) (f : Fin k → (ι → Bool) → Bool) where
  code : SLP ι
  wires : Fin k → Source code
  value : ∀ z x, bv x code (wires z).val = f z x

/-- Append one same-size circuit per state and retain a reference to every output. -/
private def rows {ι : Type} (p : SLP ι) (c : ℕ) (k : ℕ) (f : Fin k → (ι → Bool) → Bool)
    (build : ∀ z q, Ext p q → Emitted q c (f z)) :
    {bk : Bank k f // Ext p bk.code ∧ bk.code.length = p.length+k*c} :=
  match k with
  | 0 => ⟨⟨p, Fin.elim0, fun z => z.elim0⟩, Ext.refl _, by simp⟩
  | j+1 =>
    let old := rows p c j (fun i => f i.castSucc) (fun i => build i.castSucc)
    let new := build (Fin.last j) old.val.code old.property.1
    let wires := Fin.lastCases new.result (fun i => extend new.ext (old.val.wires i))
    ⟨⟨new.code, wires, by
        intro i; refine Fin.lastCases (fun x => ?_) (fun i x => ?_) i
        · simpa [wires] using new.value x
        · simpa [wires, extend, bv_ext x new.ext (old.val.wires i).property]
            using old.val.value i x⟩,
      old.property.1.trans new.ext, by rw [new.length, old.property.2]; ring⟩

abbrev Input (n : ℕ) := Fin (n*8)

def inputBits {n} (x : Growing.Attribute n) (i : Input n) : Bool :=
  GrowingBP.inputBits x (finProdFinEquiv.symm i)

theorem input_encoding {n} (x : Growing.Attribute n) :
    List.ofFn (inputBits x) = Growing.encAttribute n x := by
  rw [List.ofFn_mul, ← GrowingBP.inputBits_encoding]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have h : (⟨i.val*8+j.val, by omega⟩ : Fin (n*8)) = finProdFinEquiv (i,j) :=
    Fin.ext (by change i.val*8+j.val = j.val+8*i.val; omega)
  simp only [h, inputBits, Equiv.symm_apply_apply]

private def byte (bs : List Bool) : Symbol w8 := ⟨ofBits bs % 256, Nat.mod_lt _ (by decide)⟩

private def bits {n} (i : Fin n) := List.ofFn fun j : Fin 8 => finProdFinEquiv (i,j)

private def readByte {n} (x : Input n → Bool) (i : Fin n) := byte ((bits i).map x)

private theorem read_input {n} (x : Growing.Attribute n) (i : Fin n) :
    readByte (inputBits x) i = x i := by
  apply Fin.ext
  change ofBits ((List.ofFn _).map _) % 256 = _
  rw [List.map_ofFn]
  change ofBits (List.ofFn fun j : Fin 8 => GrowingBP.inputBits x (finProdFinEquiv.symm (finProdFinEquiv (i,j)))) % 256 = _
  simp only [Equiv.symm_apply_apply]
  change ofBits (symBits (x i)) % 256 = _
  rw [ofBits_symBits (x i)]
  exact Nat.mod_eq_of_lt (x i).isLt

private def select {n} (p : SLP (Input n)) (i : Fin n) (leaf : Symbol w8 → Source p) :
    Emitted p 1020 (fun x => bv x p (leaf (readByte x i)).val) := by
  have h : lookupCost (bits i).length = 1020 := by simp [bits]; decide
  let r := lookup (bits i) p (fun bs => leaf (byte bs))
  exact ⟨r.code, r.ext, r.length.trans (congrArg (p.length + ·) h), r.result, r.value⟩

/-- Emit the byte multiplexers for all predecessor states, sharing the next layer. -/
private def layer {n S} {f : Fin S → (Input n → Bool) → Bool}
    (old : Bank S f) (i : Fin n) (step : Fin S → Symbol w8 → Fin S) :
    {new : Bank S (fun z x => f (step z (readByte x i)) x) //
      new.code.length = old.code.length+S*1020} := by
  let build (z : Fin S) (q : SLP (Input n)) (e : Ext old.code q) :=
    select q i (fun a => extend e (old.wires (step z a)))
  let out := rows old.code 1020 S (fun z x => f (step z (readByte x i)) x)
    (fun z q e => { build z q e with
      value := fun x => ((build z q e).value x).trans
        ((bv_ext x e (old.wires _).property).trans (old.value _ x)) })
  exact ⟨out.val, out.property.2⟩

private def finalLayer {n S} (i : Fin n) (out : Fin S → Symbol w8 → Bool) :
    {bk : Bank S (fun z x => out z (readByte x i)) // bk.code.length = 1+S*1020} := by
  let p := (notW ([] : SLP (Input n)) .one)
  let source (b : Bool) : Source p.1 :=
    if b then ⟨.one, trivial⟩ else ⟨p.2, (notW_spec (fun _ => false) [] .one trivial).valid⟩
  have hs (b : Bool) (x : Input n → Bool) : bv x p.1 (source b).val = b := by
    cases b with
    | true => rfl
    | false => exact (notW_spec x [] .one trivial).value
  let bk := rows p.1 1020 S (fun z x => out z (readByte x i)) fun z q e =>
    let sel := select q i fun a => extend e (source (out z a))
    { sel with
      value := fun x => (sel.value x).trans ((bv_ext x e (source _).property).trans (hs _ x)) }
  exact ⟨bk.val, bk.property.2⟩

private def layers {n S} (t : ℕ) (pos : Fin t → Fin n)
    (step : Fin t → Fin S → Symbol w8 → Fin S) {f : Fin S → (Input n → Bool) → Bool}
    (last : Bank S f) :
    {bk : Bank S (fun z x =>
      f (Fin.foldl t (fun s i => step i s (readByte x (pos i))) z) x) //
      bk.code.length = last.code.length+t*(S*1020)} :=
  match t with
  | 0 => ⟨last, by simp⟩
  | t+1 => by
    let tail := layers t (fun j => pos j.succ) (fun j => step j.succ) last
    let hd := layer tail.val (pos 0) (step 0)
    refine ⟨hd.val, ?_⟩
    rw [hd.property, tail.property]; ring

private def bitProgram {ι : Type} : Bool → SLP ι × Wire ι
  | true => ([], .one)
  | false => notW [] .one

/-- Code and output wire in the SLP format consumed by both homomorphic evaluators. -/
def compile {S : ℕ} (hS : 0 < S) : (n : ℕ) → Growing.Program S n →
    SLP (Input n) × Wire (Input n)
  | 0, b => bitProgram b
  | t+1, F =>
    let last := finalLayer (Fin.last t) F.out
    let bk := layers t Fin.castSucc F.step last.val
    (bk.val.code, (bk.val.wires ⟨0, hS⟩).val)

theorem empty_length {S} (hS : 0 < S) (F : Growing.Program S 0) :
    (compile hS 0 F).1.length ≤ 1 := by cases F <;> simp [compile, bitProgram, SLP.notW, SLP.addNand]

theorem compile_length {S : ℕ} (hS : 0 < S) (t : ℕ) (F : Growing.Program S (t+1)) :
    (compile hS (t+1) F).1.length = 1+(t+1)*(S*1020) := by
  unfold compile
  rw [(layers ..).property, (finalLayer ..).property]; ring

theorem compile_eval {S} (hS : 0 < S) (n : ℕ) (F : Growing.Program S n)
    (x : Growing.Attribute n) :
    SLP.evalBool (inputBits x) (compile hS n F).1 (compile hS n F).2 =
      Growing.output hS n F x := by
  cases n with
  | zero =>
    change bv _ _ _ = (F : Bool)
    unfold compile
    generalize (F : Bool) = b
    cases b <;> rfl
  | succ t =>
    unfold compile
    change bv _ _ _ = _
    rw [(layers ..).val.value]
    simp only [read_input]
    rfl

/-! ### The gates of `compile` in closed form

Each layer of a compiled program is a block of `S * 1020` gates which depends only on the
layer's transition (`compile_code`): this is how a table word is compiled row by row. -/

/-- The gates `lookup` appends after `len` gates, and its result wire. -/
def lookupG {ι : Type} : List ι → ℕ → (List Bool → Wire ι) → SLP ι × Wire ι
  | [], _, leaf => ([], leaf [])
  | b :: tail, len, leaf =>
    let hi := lookupG tail len (fun bs => leaf (true :: bs))
    let lo := lookupG tail (len + hi.1.length) (fun bs => leaf (false :: bs))
    let base := len + hi.1.length + lo.1.length
    (hi.1 ++ lo.1 ++ [⟨.one, .input b⟩, ⟨.input b, hi.2⟩, ⟨.gate base, lo.2⟩,
      ⟨.gate (base+1), .gate (base+2)⟩], .gate (base+3))

theorem lookupG_length {ι : Type} (bits : List ι) (len : ℕ) (leaf : List Bool → Wire ι) :
    (lookupG bits len leaf).1.length = lookupCost bits.length := by
  induction bits generalizing len leaf with
  | nil => rfl
  | cons b tail ih =>
    simp only [lookupG, List.length_append, ih, List.length_cons, List.length_nil, lookupCost]
    omega

private theorem muxW_eq {ι : Type} (q : SLP ι) (s a c : Wire ι) :
    muxW q s a c = (q ++ [⟨.one, s⟩, ⟨s, a⟩, ⟨.gate q.length, c⟩,
      ⟨.gate (q.length+1), .gate (q.length+2)⟩], .gate (q.length+3)) := by
  simp [muxW, notW, addNand]

private theorem lookup_closed {ι : Type} (bits : List ι) (p : SLP ι)
    (leaf : List Bool → Source p) :
    (lookup bits p leaf).code = p ++ (lookupG bits p.length fun bs => (leaf bs).val).1 ∧
      (lookup bits p leaf).result.val = (lookupG bits p.length fun bs => (leaf bs).val).2 := by
  induction bits generalizing p with
  | nil => exact ⟨by simp [lookup, lookupG], rfl⟩
  | cons b tail ih =>
    let hi := lookup tail p (fun bs => leaf (true :: bs))
    let lo := lookup tail hi.code (fun bs => extend hi.ext (leaf (false :: bs)))
    obtain ⟨hc, hr⟩ := ih p (fun bs => leaf (true :: bs))
    obtain ⟨lc, lr⟩ := ih hi.code (fun bs => extend hi.ext (leaf (false :: bs)))
    have hl : hi.code.length = p.length + (lookupG tail p.length fun bs => (leaf (true :: bs)).val).1.length := by
      change hi.code = _ at hc
      rw [hc, List.length_append]
    change (muxW lo.code (.input b) hi.result.val lo.result.val).1 = _ ∧
      (muxW lo.code (.input b) hi.result.val lo.result.val).2 = _
    rw [muxW_eq]
    change lo.code = _ at lc
    change lo.result.val = _ at lr
    change hi.code = _ at hc
    change hi.result.val = _ at hr
    simp only [extend] at lc lr
    rw [lr, hr, lc, hc]
    simp [lookupG, List.append_assoc, Nat.add_assoc]

private theorem select_closed {n : ℕ} (p : SLP (Input n)) (i : Fin n) (leaf : Symbol w8 → Source p) :
    (select p i leaf).code = p ++ (lookupG (bits i) p.length fun bs => (leaf (byte bs)).val).1 ∧
      (select p i leaf).result.val = (lookupG (bits i) p.length fun bs => (leaf (byte bs)).val).2 :=
  lookup_closed (bits i) p (fun bs => leaf (byte bs))

private theorem bits_length {n : ℕ} (i : Fin n) : (bits i).length = 8 := by simp [bits]

private theorem lookupG_bits {n : ℕ} (i : Fin n) (len : ℕ) (leaf : List Bool → Wire (Input n)) :
    (lookupG (bits i) len leaf).1.length = 1020 ∧ (lookupG (bits i) len leaf).2 = .gate (len + 1019) := by
  have h : lookupCost 8 = 1020 := by decide
  refine ⟨by rw [lookupG_length, bits_length, h], ?_⟩
  obtain ⟨b, tail, eq⟩ : ∃ b tail, bits i = b :: tail := by
    cases hb : bits i with
    | nil => have := bits_length i; rw [hb] at this; simp at this
    | cons b tail => exact ⟨b, tail, rfl⟩
  have lt : tail.length = 7 := by have := bits_length i; rw [eq] at this; simpa using this
  have h7 : lookupCost 7 = 508 := by decide
  rw [eq]
  simp only [lookupG, lookupG_length, lt, h7]

private theorem rows_closed {ι : Type} (p : SLP ι) (c : ℕ) : ∀ (k : ℕ)
    (f : Fin k → (ι → Bool) → Bool) (build : ∀ z q, Ext p q → Emitted q c (f z))
    (G : Fin k → ℕ → SLP ι) (R : Fin k → ℕ → Wire ι),
    (∀ z q e, (build z q e).code = q ++ G z q.length ∧ (build z q e).result.val = R z q.length) →
    (rows p c k f build).val.code = p ++ (List.finRange k).flatMap (fun z => G z (p.length + z.val * c)) ∧
      ∀ z, ((rows p c k f build).val.wires z).val = R z (p.length + z.val * c)
  | 0, _, _, _, _, _ => ⟨by simp [rows], fun z => z.elim0⟩
  | j+1, f, build, G, R, hb => by
    have ih := rows_closed p c j (fun i => f i.castSucc) (fun i => build i.castSucc)
      (fun i => G i.castSucc) (fun i => R i.castSucc) (fun z q e => hb z.castSucc q e)
    let old := rows p c j (fun i => f i.castSucc) (fun i => build i.castSucc)
    have len : old.val.code.length = p.length + j*c := old.property.2
    have hn := hb (Fin.last j) old.val.code old.property.1
    constructor
    · change (build (Fin.last j) old.val.code old.property.1).code = _
      rw [hn.1, len, ih.1, List.finRange_succ_last, List.flatMap_append, List.flatMap_map,
        List.append_assoc]
      simp
    · intro z
      refine Fin.lastCases ?_ (fun i => ?_) z
      · change ((Fin.lastCases _ _ (Fin.last j) : Source _)).val = _
        rw [Fin.lastCases_last, hn.2, len]
        simp
      · change ((Fin.lastCases _ _ (Fin.castSucc i) : Source _)).val = _
        rw [Fin.lastCases_castSucc]
        exact ih.2 i

/-- The gates of one transition layer appended after `len` gates, reading the bank `old`. -/
def layerG {n S : ℕ} (len : ℕ) (old : Fin S → Wire (Input n)) (i : Fin n)
    (step : Fin S → Symbol w8 → Fin S) : SLP (Input n) :=
  (List.finRange S).flatMap fun z =>
    (lookupG (bits i) (len + z.val * 1020) fun bs => old (step z (byte bs))).1

theorem layerG_length {n S : ℕ} (len : ℕ) (old : Fin S → Wire (Input n)) (i : Fin n)
    (step : Fin S → Symbol w8 → Fin S) : (layerG len old i step).length = S * 1020 := by
  simp [layerG, List.length_flatMap, (lookupG_bits ..).1]

attribute [local irreducible] lookupG lookupCost in
private theorem layer_closed {n S : ℕ} {f : Fin S → (Input n → Bool) → Bool}
    (old : Bank S f) (i : Fin n) (step : Fin S → Symbol w8 → Fin S) :
    (layer old i step).val.code = old.code ++ layerG old.code.length (fun z => (old.wires z).val) i step ∧
      ∀ z, ((layer old i step).val.wires z).val = .gate (old.code.length + z.val * 1020 + 1019) := by
  let G := fun (z : Fin S) len => (lookupG (bits i) len fun bs => (old.wires (step z (byte bs))).val).1
  let R := fun (z : Fin S) len => (lookupG (bits i) len fun bs => (old.wires (step z (byte bs))).val).2
  have hb : ∀ z q (e : Ext old.code q),
      (select q i (fun a => extend e (old.wires (step z a)))).code = q ++ G z q.length ∧
      (select q i (fun a => extend e (old.wires (step z a)))).result.val = R z q.length :=
    fun z q e => select_closed q i _
  have h := rows_closed old.code 1020 S (fun z x => f (step z (readByte x i)) x)
    (fun z q e => { select q i (fun a => extend e (old.wires (step z a))) with
      value := fun x => ((select q i (fun a => extend e (old.wires (step z a)))).value x).trans
        ((bv_ext x e (old.wires _).property).trans (old.value _ x)) })
    G R hb
  unfold layer
  exact ⟨h.1, fun z => (h.2 z).trans (lookupG_bits ..).2⟩

/-- The gates of the output layer. -/
def finalG {n S : ℕ} (i : Fin n) (out : Fin S → Symbol w8 → Bool) : SLP (Input n) :=
  ⟨.one, .one⟩ :: (List.finRange S).flatMap fun z =>
    (lookupG (bits i) (1 + z.val * 1020) fun bs => if out z (byte bs) then .one else .gate 0).1

private theorem finalLayer_closed {n S : ℕ} (i : Fin n) (out : Fin S → Symbol w8 → Bool) :
    (finalLayer i out).val.code = finalG i out ∧
      ∀ z, ((finalLayer i out).val.wires z).val = .gate (1 + z.val * 1020 + 1019) := by
  let G := fun (z : Fin S) len =>
    (lookupG (bits i) len fun bs => if out z (byte bs) then (.one : Wire (Input n)) else .gate 0).1
  let R := fun (z : Fin S) len =>
    (lookupG (bits i) len fun bs => if out z (byte bs) then (.one : Wire (Input n)) else .gate 0).2
  have hb (b : Bool) : ((if b then ⟨.one, trivial⟩ else ⟨(notW ([] : SLP (Input n)) .one).2,
      (notW_spec (fun _ => false) [] .one trivial).valid⟩ : Source (notW ([] : SLP (Input n)) .one).1)).val =
      if b then .one else .gate 0 := by cases b <;> rfl
  dsimp only [finalLayer]
  refine ⟨((rows_closed _ _ _ _ _ G R ?_).1).trans ?_,
    fun z => ((rows_closed _ _ _ _ _ G R ?_).2 z).trans ?_⟩
  · intro z q e
    have := select_closed q i (fun a => extend e (if out z a then ⟨.one, trivial⟩ else
      ⟨(notW ([] : SLP (Input n)) .one).2, (notW_spec (fun _ => false) [] .one trivial).valid⟩))
    simp only [extend, hb] at this
    exact this
  · rfl
  · intro z q e
    have := select_closed q i (fun a => extend e (if out z a then ⟨.one, trivial⟩ else
      ⟨(notW ([] : SLP (Input n)) .one).2, (notW_spec (fun _ => false) [] .one trivial).valid⟩))
    simp only [extend, hb] at this
    exact this
  · exact (lookupG_bits ..).2

/-- The old bank read by layer `j` of `t` transition layers, compiled after `ℓ` gates. -/
def bankWire {n : ℕ} (S ℓ t j : ℕ) (z : Fin S) : Wire (Input n) :=
  .gate (ℓ + (t - 1 - j)*(S*1020) + z.val*1020 + 1019)

/-- The block of layer `j` of `t` transition layers, compiled after `ℓ` gates. -/
def layerBlock {n S : ℕ} (ℓ t j : ℕ) (i : Fin n) (step : Fin S → Symbol w8 → Fin S) :
    SLP (Input n) :=
  layerG (ℓ + (t - j)*(S*1020)) (bankWire S ℓ t j) i step

attribute [local irreducible] lookupG lookupCost layerG in
private theorem layers_closed {n S : ℕ} : ∀ (t : ℕ) (pos : Fin t → Fin n)
    (step : Fin t → Fin S → Symbol w8 → Fin S) {f : Fin S → (Input n → Bool) → Bool}
    (last : Bank S f) (ℓ : ℕ), last.code.length = ℓ + S*1020 →
    (∀ z, (last.wires z).val = .gate (ℓ + z.val*1020 + 1019)) →
    (layers t pos step last).val.code = last.code ++ (List.finRange t).reverse.flatMap (fun j =>
        layerBlock ℓ t j.val (pos j) (step j)) ∧
      ∀ z, ((layers t pos step last).val.wires z).val = .gate (ℓ + t*(S*1020) + z.val*1020 + 1019)
  | 0, pos, step, f, last, ℓ, hl, hw => ⟨by simp [layers], fun z => by simpa [layers] using hw z⟩
  | t+1, pos, step, f, last, ℓ, hl, hw => by
    obtain ⟨ic, iw⟩ := layers_closed t (fun j => pos j.succ) (fun j => step j.succ) last ℓ hl hw
    let tail := layers t (fun j => pos j.succ) (fun j => step j.succ) last
    have tl : tail.val.code.length = ℓ + S*1020 + t*(S*1020) := by
      rw [tail.property, hl]
    obtain ⟨lc, lw⟩ := layer_closed tail.val (pos 0) (step 0)
    have wires_eq : (fun z => (tail.val.wires z).val) = bankWire S ℓ (t+1) 0 := by
      funext z
      rw [iw z, bankWire]
      congr 2
    constructor
    · change (layer tail.val (pos 0) (step 0)).val.code = _
      rw [lc, wires_eq, tl, ic, List.finRange_succ, List.reverse_cons, List.flatMap_append,
        ← List.map_reverse, List.flatMap_map, List.append_assoc]
      congr 1
      simp only [List.flatMap_singleton, layerBlock]
      congr 1
      · apply List.flatMap_congr
        intro j _
        simp only [layerBlock, Fin.val_succ]
        have e2 : bankWire (n := n) S ℓ (t+1) (j.val+1) = bankWire S ℓ t j.val := by
          funext z
          simp only [bankWire]
          rw [show t + 1 - 1 - (j.val + 1) = t - 1 - j.val by omega]
        rw [show t + 1 - (j.val + 1) = t - j.val by omega, e2]
      · simp only [Fin.val_zero, Nat.sub_zero]
        congr 1
        ring
    · intro z
      change ((layer tail.val (pos 0) (step 0)).val.wires z).val = _
      rw [lw, tl]
      congr 1
      ring

attribute [local irreducible] lookupG lookupCost layerG in
/-- A compiled program: the output layer, then one block per transition layer, the last first. -/
theorem compile_code {S : ℕ} (hS : 0 < S) (t : ℕ) (F : Growing.Program S (t+1)) :
    (compile hS (t+1) F).1 = finalG (Fin.last t) F.out ++
      (List.finRange t).reverse.flatMap (fun j => layerBlock 1 t j.val j.castSucc (F.step j)) ∧
      (compile hS (t+1) F).2 = .gate (1 + t*(S*1020) + 1019) := by
  let last := finalLayer (Fin.last t) F.out
  obtain ⟨fc, fw⟩ := finalLayer_closed (Fin.last t) F.out
  have fl : last.val.code.length = 1 + S*1020 := last.property
  obtain ⟨c, w⟩ := layers_closed t Fin.castSucc F.step last.val 1 fl fw
  refine ⟨?_, ?_⟩
  · change (layers t Fin.castSucc F.step last.val).val.code = _
    rw [c]
    change last.val.code ++ _ = _
    rw [fc]
  · change ((layers t Fin.castSucc F.step last.val).val.wires ⟨0, hS⟩).val = _
    rw [w]
    simp

theorem finalG_length {n S : ℕ} (i : Fin n) (out : Fin S → Symbol w8 → Bool) :
    (finalG i out).length = 1 + S * 1020 := by
  simp [finalG, List.length_flatMap, (lookupG_bits ..).1]; omega

theorem layerBlock_length {n S : ℕ} (ℓ t j : ℕ) (i : Fin n) (step : Fin S → Symbol w8 → Fin S) :
    (layerBlock ℓ t j i step).length = S * 1020 := layerG_length ..

end AdvancedEncryption.RingBTVW.LayerProgram

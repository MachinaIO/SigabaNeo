import PE.ExpLUT.RunEncBody
import PE.ExpLUT.RunDecBad

/-!
# Running `enc`: the parsing of the input

`headStmt`: on the input word `encIn S κ mpk x μ`, `encHead` writes the key into `mpk`, the
attribute bytes into `xb`, the message bit into `mu` and `1` into `one`, and leaves the other
buffers of ring elements and the output buffers zero.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch.EncRun

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim
open AdvancedCryptography.PE.BranchingProgram

/-! ### A call with two inputs and three outputs -/

section Call23

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m)

/-- **A call with two inputs and three outputs**, read and written in bounds. -/
theorem run_call_2_3 {op : Op} {ps : List Size} {r0 r1 q1 q2 q3 : Ref} {s : Store}
    {env : String → ℕ} {p0 p1 : Port} {Y1 Y2 Y3 : List ℕ} {a0 a1 b1 b2 b3 : Array ℕ}
    {B1 B2 B3 : Buffer}
    (hin : op.component.inputs = [p0, p1]) (hout : op.component.outputs.length = 3)
    (ha0 : s.lookup r0.buf = some a0)
    (hi0 : r0.idx.eval κ env + p0.count.eval 0 (op.component.env (pvOf κ env ps)) ≤ a0.size)
    (hw0 : ∀ x ∈ (a0.toList.drop (r0.idx.eval κ env)).take
        (p0.count.eval 0 (op.component.env (pvOf κ env ps))),
      x < 2 ^ p0.width.eval 0 (op.component.env (pvOf κ env ps)))
    (ha1 : s.lookup r1.buf = some a1)
    (hi1 : r1.idx.eval κ env + p1.count.eval 0 (op.component.env (pvOf κ env ps)) ≤ a1.size)
    (hw1 : ∀ x ∈ (a1.toList.drop (r1.idx.eval κ env)).take
        (p1.count.eval 0 (op.component.env (pvOf κ env ps))),
      x < 2 ^ p1.width.eval 0 (op.component.env (pvOf κ env ps)))
    (hreq : op.component.require (pvOf κ env ps)
        [(a0.toList.drop (r0.idx.eval κ env)).take (p0.count.eval 0 (op.component.env (pvOf κ env ps))),
         (a1.toList.drop (r1.idx.eval κ env)).take (p1.count.eval 0 (op.component.env (pvOf κ env ps)))]
        = true)
    (hY : ∀ cs, op.component.meaning (pvOf κ env ps)
        [(a0.toList.drop (r0.idx.eval κ env)).take (p0.count.eval 0 (op.component.env (pvOf κ env ps))),
         (a1.toList.drop (r1.idx.eval κ env)).take (p1.count.eval 0 (op.component.env (pvOf κ env ps)))]
        cs = [Y1, Y2, Y3])
    (h12 : q2.buf ≠ q1.buf) (h13 : q3.buf ≠ q1.buf) (h23 : q3.buf ≠ q2.buf)
    (hb1 : s.lookup q1.buf = some b1) (hB1 : impl.buffer? q1.buf = some B1)
    (hj1 : q1.idx.eval κ env + Y1.length ≤ b1.size) (hv1 : ∀ y ∈ Y1, y < 2 ^ B1.width.eval κ env)
    (hb2 : s.lookup q2.buf = some b2) (hB2 : impl.buffer? q2.buf = some B2)
    (hj2 : q2.idx.eval κ env + Y2.length ≤ b2.size) (hv2 : ∀ y ∈ Y2, y < 2 ^ B2.width.eval κ env)
    (hb3 : s.lookup q3.buf = some b3) (hB3 : impl.buffer? q3.buf = some B3)
    (hj3 : q3.idx.eval κ env + Y3.length ≤ b3.size) (hv3 : ∀ y ∈ Y3, y < 2 ^ B3.width.eval κ env) :
    Node.run impl κ H (.call op ps [r0, r1] [q1, q2, q3]) env s =
      H.coins (op.component.randAt (pvOf κ env ps)) >>= fun _ =>
        pure (((s.put q1.buf (wr b1 (q1.idx.eval κ env) Y1)).put q2.buf
          (wr b2 (q2.idx.eval κ env) Y2)).put q3.buf (wr b3 (q3.idx.eval κ env) Y3)) := by
  rw [Node.run]
  simp only [pvOf] at hreq hY hi0 hw0 hi1 hw1
  have hall0 : ((a0.toList.drop (r0.idx.eval κ env)).take
      (p0.count.eval 0 (op.component.env (ps.map fun e => e.eval κ env)))).all
      (fun x => decide (x < 2 ^ p0.width.eval 0 (op.component.env (ps.map fun e => e.eval κ env))))
      = true := by simpa using hw0
  have hall1 : ((a1.toList.drop (r1.idx.eval κ env)).take
      (p1.count.eval 0 (op.component.env (ps.map fun e => e.eval κ env)))).all
      (fun x => decide (x < 2 ^ p1.width.eval 0 (op.component.env (ps.map fun e => e.eval κ env))))
      = true := by simpa using hw1
  simp only [hin, hout, pvOf, List.length_cons, List.length_nil, List.length_singleton, and_self,
    guardM, decide_true, ite_true, LawfulFailure.pure_eq, pure_bind, List.zip_cons_cons,
    List.zip_nil_left, List.mapM_cons, List.mapM_nil, readRef_eq κ ha0 hi0, readRef_eq κ ha1 hi1,
    bind_pure, List.all_cons, List.all_nil, hall0, hall1, Bool.and_true, Bool.true_and, hreq, hY,
    List.foldlM_cons, List.foldlM_nil]
  congr 1
  funext cs
  rw [writeRef_eq impl κ hb1 hB1 hj1 hv1]
  simp only [LawfulFailure.pure_eq, pure_bind]
  rw [writeRef_eq impl κ (by rw [lookup_put_ne' _ _ _ _ h12]; exact hb2) hB2 hj2 hv2]
  simp only [LawfulFailure.pure_eq, pure_bind]
  rw [writeRef_eq impl κ (by rw [lookup_put_ne' _ _ _ _ h23, lookup_put_ne' _ _ _ _ h13]; exact hb3)
    hB3 hj3 hv3]
  simp only [LawfulFailure.pure_eq]

end Call23

/-! ### The parsing calls -/

section Steps

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (κ S : ℕ) (H : Handler m) (hH0 : H.coins 0 = pure [])

theorem idx00 (env : String → ℕ) : ({ base := 0, terms := [] } : Index).eval κ env = 0 := rfl

include hH0 in
/-- **A `Field` call** reading the input word `w` and finding the field `f` of `M` bits. -/
theorem run_field {ps : List Size} {n j M : ℕ} {L1 : Size} {b1 : String} {s : Store} {w f : List Bool}
    {a1 a2 a3 : Array ℕ}
    (hps : pvOf κ (envG S κ) ps = [envG S κ "Ein", envG S κ "Wl", n, j, M, 1])
    (hw : s.lookup "ein" = some (chunks (envG S κ "Ein") 1 w).toArray)
    (hl : s.lookup "xlen" = some #[min w.length (envG S κ "Ein" * 1) % 2 ^ envG S κ "Wl"])
    (hwl : w.length ≤ envG S κ "Ein")
    (hf : field? n j M 1 w = some f) (hfl : f.length = M)
    (hb1 : s.lookup b1 = some a1) (hB1 : (explutCircuit S).buffer? b1 = some ⟨b1, L1, 1⟩)
    (hz1 : M ≤ a1.size) (h1f : b1 ≠ "flen") (h1o : b1 ≠ "fok")
    (ha2 : s.lookup "flen" = some a2) (hz2 : a2.size = 1)
    (ha3 : s.lookup "fok" = some a3) (hz3 : a3.size = 1) :
    Node.run (explutCircuit S) κ H (.call ⟨Field, Field.tm⟩ ps
        [{ buf := "ein", idx := { base := 0, terms := [] } },
          { buf := "xlen", idx := { base := 0, terms := [] } }]
        [{ buf := b1, idx := { base := 0, terms := [] } },
          { buf := "flen", idx := { base := 0, terms := [] } },
          { buf := "fok", idx := { base := 0, terms := [] } }]) (envG S κ) s =
      pure (((s.put b1 (wr a1 0 (bitsToNats f))).put "flen"
        (wr a2 0 [f.length % 2 ^ envG S κ "Wl"])).put "fok" (wr a3 0 [1])) := by
  have hc0 : (pt "w" "L" 1).count.eval 0 (Field.env (pvOf κ (envG S κ) ps)) = envG S κ "Ein" := by
    rw [hps]; rfl
  have hw0 : (pt "w" "L" 1).width.eval 0 (Field.env (pvOf κ (envG S κ) ps)) = 1 := by
    rw [hps]; rfl
  have hc1 : (pt "l" 1 "Wl").count.eval 0 (Field.env (pvOf κ (envG S κ) ps)) = 1 := by
    rw [hps]; rfl
  have hw1 : (pt "l" 1 "Wl").width.eval 0 (Field.env (pvOf κ (envG S κ) ps)) = envG S κ "Wl" := by
    rw [hps]; rfl
  have hr0 : ((chunks (envG S κ "Ein") 1 w).toArray.toList.drop
      (({ buf := "ein", idx := { base := 0, terms := [] } } : Ref).idx.eval κ (envG S κ))).take
      ((pt "w" "L" 1).count.eval 0 (Field.env (pvOf κ (envG S κ) ps))) =
      chunks (envG S κ "Ein") 1 w := by
    rw [hc0]; simp [idx00]
  have hr1 : ((#[min w.length (envG S κ "Ein" * 1) % 2 ^ envG S κ "Wl"] : Array ℕ).toList.drop
      (({ buf := "xlen", idx := { base := 0, terms := [] } } : Ref).idx.eval κ (envG S κ))).take
      ((pt "l" 1 "Wl").count.eval 0 (Field.env (pvOf κ (envG S κ) ps))) =
      [min w.length (envG S κ "Ein" * 1) % 2 ^ envG S κ "Wl"] := by
    rw [hc1]; simp [idx00]
  have hmean : ∀ cs, Field.meaning (pvOf κ (envG S κ) ps)
      [chunks (envG S κ "Ein") 1 w, [min w.length (envG S κ "Ein" * 1) % 2 ^ envG S κ "Wl"]] cs =
      [bitsToNats f, [f.length % 2 ^ envG S κ "Wl"], [1]] := by
    intro cs
    rw [hps, field_meaning, List.headD_cons, fieldWord _ _ (lt_two_pow_Wl S κ _ (by omega)),
      List.take_of_length_le hwl, hf]
    simp only [fieldOut]
    rw [fit_of_length (by rw [length_bitsToNats, hfl])]
  have := run_call_2_3 (explutCircuit S) κ H (op := ⟨Field, Field.tm⟩) (ps := ps)
    (r0 := { buf := "ein", idx := { base := 0, terms := [] } })
    (r1 := { buf := "xlen", idx := { base := 0, terms := [] } })
    (q1 := { buf := b1, idx := { base := 0, terms := [] } })
    (q2 := { buf := "flen", idx := { base := 0, terms := [] } })
    (q3 := { buf := "fok", idx := { base := 0, terms := [] } }) (s := s) (env := envG S κ)
    (p0 := pt "w" "L" 1) (p1 := pt "l" 1 "Wl")
    (Y1 := bitsToNats f) (Y2 := [f.length % 2 ^ envG S κ "Wl"]) (Y3 := [1])
    (B1 := ⟨b1, L1, 1⟩) (B2 := ⟨"flen", 1, "Wl"⟩) (B3 := ⟨"fok", 1, 1⟩) rfl rfl hw
    (by rw [hc0]; simp [idx00])
    (by rw [hr0, hw0]; exact fun x hx => lt_of_mem_chunks hx) hl
    (by rw [hc1]; simp [idx00])
    (by rw [hr1, hw1]; intro x hx; simp at hx; subst hx; exact Nat.mod_lt _ (Nat.two_pow_pos _))
    rfl (fun cs => by rw [hr0, hr1]; exact hmean cs)
    (by simpa using h1f.symm) (by simpa using h1o.symm) (by decide)
    hb1 hB1 (by simp [idx00, hfl, hz1])
    (fun y hy => by
      simp only [bitsToNats, List.mem_map] at hy
      obtain ⟨b, -, rfl⟩ := hy
      cases b <;> simp [Size.eval])
    ha2 (bufsf_flen S) (by simp [idx00, hz2])
    (fun y hy => by simp at hy; subst hy; exact Nat.mod_lt _ (Nat.two_pow_pos _))
    ha3 (bufsf_fok S) (by simp [idx00, hz3])
    (fun y hy => by simp at hy; subst hy; simp [Size.eval])
  have hr : Field.randAt (pvOf κ (envG S κ) ps) = 0 := by rw [hps]; rfl
  rw [this, hr, hH0]
  simp only [idx00, LawfulFailure.pure_eq, pure_bind]

include hH0 in
/-- **A `Pack` call** of `n` words of `w` bits. -/
theorem run_pack {ps : List Size} {n w : ℕ} {b0 bo : String} {B : Buffer} {s : Store}
    {a0 a : Array ℕ} (hps : pvOf κ (envG S κ) ps = [n, w])
    (ha0 : s.lookup b0 = some a0) (hz0 : n * w ≤ a0.size) (hlt0 : ∀ x ∈ a0.toList, x < 2)
    (ha : s.lookup bo = some a) (hB : (explutCircuit S).buffer? bo = some B)
    (hBw : B.width.eval κ (envG S κ) = w) (hz : n ≤ a.size) :
    Node.run (explutCircuit S) κ H (.call ⟨Pack, Pack.tm⟩ ps
        [{ buf := b0, idx := { base := 0, terms := [] } }]
        [{ buf := bo, idx := { base := 0, terms := [] } }]) (envG S κ) s =
      pure (s.put bo (wr a 0 (chunks n w (natsToBits (a0.toList.take (n * w)))))) := by
  have hc0 : (pt "x" (.mul "n" "w") 1).count.eval 0 (Pack.env (pvOf κ (envG S κ) ps)) = n * w := by
    rw [hps]; rfl
  have hr0 : (a0.toList.drop
      (({ buf := b0, idx := { base := 0, terms := [] } } : Ref).idx.eval κ (envG S κ))).take
      ((pt "x" (.mul "n" "w") 1).count.eval 0 (Pack.env (pvOf κ (envG S κ) ps))) =
      a0.toList.take (n * w) := by
    rw [hc0]; simp [idx00]
  have := run_call_1_1 (explutCircuit S) κ H (op := ⟨Pack, Pack.tm⟩) (ps := ps)
    (r0 := { buf := b0, idx := { base := 0, terms := [] } })
    (r := { buf := bo, idx := { base := 0, terms := [] } }) (s := s) (env := envG S κ)
    (p0 := pt "x" (.mul "n" "w") 1)
    (Y := fun _ => chunks n w (natsToBits (a0.toList.take (n * w)))) (a0 := a0) (a := a)
    (b := B) rfl rfl ha0 (by rw [hc0]; simp [idx00, hz0])
    (by
      rw [hr0]
      have : (pt "x" (.mul "n" "w") 1).width.eval 0 (Pack.env (pvOf κ (envG S κ) ps)) = 1 := by
        rw [hps]; rfl
      rw [this]
      exact fun x hx => by simpa using hlt0 x (List.mem_of_mem_take hx)) rfl
    (fun cs => by rw [hr0, hps]; rfl) ha hB
    (fun cs => by simp [idx00, hz])
    (fun cs y hy => by rw [hBw]; exact lt_of_mem_chunks hy)
  have hr : Pack.randAt (pvOf κ (envG S κ) ps) = 0 := by rw [hps]; rfl
  rw [this, hr, hH0]
  simp only [idx00, LawfulFailure.pure_eq, pure_bind]

/-! ### Lookups after writes -/

theorem lookup_put_map (s : Store) (b c : String) (a : Array ℕ) :
    (s.put b a).lookup c = if c = b then (s.lookup c).map (fun _ => a) else s.lookup c := by
  induction s with
  | nil => simp [Store.put]
  | cons p s ih =>
    obtain ⟨d, v⟩ := p
    simp only [Store.put, List.map_cons] at ih ⊢
    by_cases hd : d = b <;> by_cases hc : c = d
    · subst hd hc; simp [List.lookup]
    · subst hd
      have h1 : (c == d) = false := by simpa using hc
      simp only [ite_true, List.lookup, h1, ih, hc, ite_false]
    · have h1 : (c == d) = true := by simpa using hc
      subst hc
      simp [List.lookup, hd]
    · have h1 : (c == d) = false := by simpa using hc
      simp only [hd, ite_false, List.lookup, h1, ih]

/-! ### The words of the input -/

theorem symbolBits_w8 (a : Symbol w8) : symbolBits w8 a = Component.bitsBE 8 a.val := by
  apply List.ext_getElem (by simp [symbolBits, Component.bitsBE, w8])
  intro i h1 h2
  simp only [symbolBits, Component.bitsBE, List.getElem_ofFn, List.getElem_reverse, List.getElem_map,
    List.getElem_range, List.length_map, List.length_range]
  rfl

theorem encAttribute_eq {κ : ℕ} (x : Growing.Attribute κ) :
    Growing.encAttribute κ x = unchunk 8 ((List.ofFn x).map Fin.val) := by
  show (List.ofFn x).flatMap (symbolBits w8) = ((List.ofFn x).map Fin.val).flatMap (Component.bitsBE 8)
  rw [List.flatMap_map]
  congr 1

theorem chunks_attr {κ : ℕ} (x : Growing.Attribute κ) :
    chunks κ 8 (Growing.encAttribute κ x) = (List.ofFn x).map Fin.val := by
  rw [encAttribute_eq]
  refine chunks_unchunk κ 8 _ (by simp) fun v hv => ?_
  simp only [List.mem_map, List.mem_ofFn] at hv
  obtain ⟨a, -, rfl⟩ := hv
  exact a.isLt

theorem attr_byte {κ : ℕ} (x : Growing.Attribute κ) {t : ℕ} (ht : t < κ) :
    (((List.ofFn x).map Fin.val).drop t).take 1 = [attrV κ x t] := by
  rw [List.drop_eq_getElem_cons (by simpa using ht)]
  simp [attrV, ht]

theorem length_attr {κ : ℕ} (x : Growing.Attribute κ) : (Growing.encAttribute κ x).length = 8 * κ :=
  Growing.attribute_length x

theorem length_encIn (S κ : ℕ) (mpk : MPKt (dims S κ) κ) (x : Growing.Attribute κ) (μ : Bool) :
    (encIn S κ mpk x μ).length ≤ envG S κ "Ein" := by
  simp only [encIn, given, encodeTuple_cons, encodeTuple_nil, List.append_nil, List.length_append,
    length_frameBits, List.length_replicate, List.length_nil, length_mpkWord, length_attr,
    List.length_singleton]
  rw [env_Ein, env_Lg, env_Lx]
  omega

theorem take_wr_zero (a : Array ℕ) (Y : List ℕ) : (wr a 0 Y).toList.take Y.length = Y := by
  simp [wr]

theorem getD_range (D : Dims) (l : List (Rg D)) :
    (List.range l.length).map (fun r => l.getD r 0) = l := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- The key read from its word. -/
theorem chunks_mpk (D : Dims) {κ : ℕ} (mpk : MPKt D κ) (n : ℕ) (hn : n = nMPK D κ) :
    chunks (n * D.N) D.K (mpkWord D mpk) = rlist D.N D.K n (fun r => (mpkList mpk).getD r 0) := by
  rw [rlist_eq, hn, ← length_mpkList mpk, getD_range, mpkWord, ringsWord]
  refine chunks_unchunk _ _ _ (by simp [List.length_flatMap]) fun v hv => ?_
  obtain ⟨a, -, ha⟩ := List.mem_flatMap.mp hv
  exact coefsOf_lt D a v ha

theorem sz_eval (S κ : ℕ) (b : RB) :
    b.sz.eval κ (envG S κ) = b.len (dims S κ) κ * (dims S κ).N := by
  cases b <;> simp [RB.sz, RB.len, Size.eval, envE_N, envE_P, envE_Cc, envE_BC, envE_C2, envE_M4,
    envE_G4, envE_CD]

theorem bitsToNats_one (μ : Bool) : bitsToNats [μ] = [if μ then 1 else 0] := by
  cases μ <;> rfl

include hH0 in
/-- `run_field` with the length and the bit written over one-element buffers. -/
theorem run_field' {ps : List Size} {n j M : ℕ} {L1 : Size} {b1 : String} {s : Store}
    {w f : List Bool} (a1 : Array ℕ)
    (hps : pvOf κ (envG S κ) ps = [envG S κ "Ein", envG S κ "Wl", n, j, M, 1])
    (hw : s.lookup "ein" = some (chunks (envG S κ "Ein") 1 w).toArray)
    (hl : s.lookup "xlen" = some #[min w.length (envG S κ "Ein" * 1) % 2 ^ envG S κ "Wl"])
    (hwl : w.length ≤ envG S κ "Ein")
    (hf : field? n j M 1 w = some f) (hfl : f.length = M)
    (hb1 : s.lookup b1 = some a1) (hB1 : (explutCircuit S).buffer? b1 = some ⟨b1, L1, 1⟩)
    (hz1 : M ≤ a1.size) (h1f : b1 ≠ "flen") (h1o : b1 ≠ "fok")
    (ha2 : ∃ a2, s.lookup "flen" = some a2 ∧ a2.size = 1)
    (ha3 : ∃ a3, s.lookup "fok" = some a3 ∧ a3.size = 1) :
    Node.run (explutCircuit S) κ H (.call ⟨Field, Field.tm⟩ ps
        [{ buf := "ein", idx := { base := 0, terms := [] } },
          { buf := "xlen", idx := { base := 0, terms := [] } }]
        [{ buf := b1, idx := { base := 0, terms := [] } },
          { buf := "flen", idx := { base := 0, terms := [] } },
          { buf := "fok", idx := { base := 0, terms := [] } }]) (envG S κ) s =
      pure (((s.put b1 (wr a1 0 (bitsToNats f))).put "flen"
        #[f.length % 2 ^ envG S κ "Wl"]).put "fok" #[1]) := by
  obtain ⟨a2, ha2, hz2⟩ := ha2
  obtain ⟨a3, ha3, hz3⟩ := ha3
  rw [run_field κ S H hH0 hps hw hl hwl hf hfl hb1 hB1 hz1 h1f h1o ha2 hz2 ha3 hz3,
    wr_all a2 _ (by simp [hz2]), wr_all a3 _ (by simp [hz3])]

include hH0 in
/-- `run_pack` over a buffer of `n` elements. -/
theorem run_pack' {ps : List Size} {n w : ℕ} {b0 bo : String} {B : Buffer} {s : Store}
    (a0 : Array ℕ) (hps : pvOf κ (envG S κ) ps = [n, w])
    (ha0 : s.lookup b0 = some a0) (hz0 : n * w ≤ a0.size) (hlt0 : ∀ x ∈ a0.toList, x < 2)
    (ha : ∃ a, s.lookup bo = some a ∧ a.size = n) (hB : (explutCircuit S).buffer? bo = some B)
    (hBw : B.width.eval κ (envG S κ) = w) :
    Node.run (explutCircuit S) κ H (.call ⟨Pack, Pack.tm⟩ ps
        [{ buf := b0, idx := { base := 0, terms := [] } }]
        [{ buf := bo, idx := { base := 0, terms := [] } }]) (envG S κ) s =
      pure (s.put bo (chunks n w (natsToBits (a0.toList.take (n * w)))).toArray) := by
  obtain ⟨a, ha, hz⟩ := ha
  rw [run_pack κ S H hH0 hps ha0 hz0 hlt0 ha hB hBw (by omega), wr_all a _ (by simp [hz])]

include hH0 in
/-- `MonoMul` of the zero bit: the ring element `1`. -/
theorem run_monoMul1 {N K : ℕ} (hN : envG S κ "N" = N) (hK : envG S κ "K" = K)
    {s : Store} (hz : s.lookup "zbit" = some #[0]) (ha : ∃ a, s.lookup "one" = some a ∧ a.size = N) :
    Node.run (explutCircuit S) κ H (.call ⟨MonoMul, MonoMul.tm⟩ ["N", "K", 1, 0]
        [{ buf := "zbit", idx := { base := 0, terms := [] } }]
        [{ buf := "one", idx := { base := 0, terms := [] } }]) (envG S κ) s =
      pure (s.put "one" (rcoefs N K 1).toArray) := by
  obtain ⟨a, ha, hb⟩ := ha
  have hpv : pvOf κ (envG S κ) ["N", "K", 1, 0] = [N, K, 1, 0] := by
    simp [pvOf, Size.eval, hN, hK]
  have hread : ((#[0] : Array ℕ).toList.drop
      (({ buf := "zbit", idx := { base := 0, terms := [] } } : Ref).idx.eval κ (envG S κ))).take
      ((pt "x" 1 "E").count.eval 0 (MonoMul.env (pvOf κ (envG S κ) ["N", "K", 1, 0]))) = [0] := by
    rw [hpv]; rfl
  have := run_call_1_1 (explutCircuit S) κ H (op := ⟨MonoMul, MonoMul.tm⟩) (ps := ["N", "K", 1, 0])
    (r0 := { buf := "zbit", idx := { base := 0, terms := [] } })
    (r := { buf := "one", idx := { base := 0, terms := [] } }) (s := s) (env := envG S κ)
    (p0 := pt "x" 1 "E") (Y := fun _ => rcoefs N K 1) (a0 := #[0]) (a := a)
    (b := ⟨"one", "N", "K"⟩) rfl rfl hz
    (by rw [hpv]; rfl)
    (by rw [hread]; intro x hx; simp at hx; subst hx; positivity) rfl
    (fun cs => by
      rw [hread, hpv]
      show [rcoefs N K (monoX N ^ (0 * elem [[0]] 0))] = [rcoefs N K 1]
      rw [Nat.zero_mul]
      rfl) ha (bufsf_one S)
    (fun cs => by simp [idx00, hb])
    (fun cs y hy => by simpa [Size.eval, hK] using rcoefs_lt_sf _ _ _ y hy)
  have hr : MonoMul.randAt (pvOf κ (envG S κ) ["N", "K", 1, 0]) = 0 := by rw [hpv]; rfl
  rw [this, hr, hH0]
  simp only [idx00, LawfulFailure.pure_eq, pure_bind]
  rw [wr_all a _ (by simp [hb])]

/-- The copy of the message bit. -/
theorem run_copyMu {s : Store} {y : ℕ} (hy : y < 2) (h0 : s.lookup "wU" = some #[y])
    (ha : ∃ a, s.lookup "mu" = some a ∧ a.size = 1) :
    (Node.run (explutCircuit S) κ H
        (.copy { buf := "mu", idx := { base := 0, terms := [] } }
          { buf := "wU", idx := { base := 0, terms := [] } } 1) (envG S κ) s : m Store) =
      pure (s.put "mu" #[y]) := by
  obtain ⟨a, ha, hb⟩ := ha
  have := run_copy (explutCircuit S) κ H (d := { buf := "mu", idx := { base := 0, terms := [] } })
    (src := { buf := "wU", idx := { base := 0, terms := [] } }) (c := 1) (s := s) (env := envG S κ)
    (a0 := #[y]) (a := a) (b := ⟨"mu", 1, 1⟩) h0 (by simp [idx00]) ha (bufsf_mu S)
    (by simp [idx00, hb]) (by simp [idx00, Size.eval]; omega)
  rw [this]
  simp only [idx00, size_eval_lit]
  rw [wr_all a _ (by simp [hb])]
  rfl

end Steps

theorem bitsToNats_lt (w : List Bool) : ∀ y ∈ bitsToNats w, y < 2 := by
  intro y hy
  simp only [bitsToNats, List.mem_map] at hy
  obtain ⟨b, -, rfl⟩ := hy
  cases b <;> simp

theorem wr_lt2 {a : Array ℕ} {i : ℕ} {Y : List ℕ} (ha : ∀ x ∈ a.toList, x < 2)
    (hY : ∀ y ∈ Y, y < 2) : ∀ x ∈ (wr a i Y).toList, x < 2 := by
  intro x hx
  simp only [wr, List.mem_append] at hx
  rcases hx with (h | h) | h
  · exact ha x (List.mem_of_mem_take h)
  · exact hY x h
  · exact ha x (List.mem_of_mem_drop h)

theorem rcoefs_one_eq (D : Dims) :
    (rcoefs D.N D.K 1).toArray = (rlist D.N D.K 1 (oneF D)).toArray := by
  rw [rlist_one]
  exact congrArg List.toArray (rlist_congr fun r _ => rfl)

/-! ### Fixed positions in the canonical input -/

private theorem payload_bit (f rest : List Bool) (j : ℕ) (hj : j < f.length) :
    ((frameBits f ++ rest).drop (1 + 2 * j)).take 1 = [f[j]] := by
  induction f generalizing j with
  | nil => simp at hj
  | cons b f ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [show 1 + 2 * (j + 1) = 1 + 2 * j + 2 by omega]
      exact ih j (by simpa using hj)

private theorem payload_chunk {w pre f rest : List Bool} {n : ℕ}
    (hw : w = pre ++ (frameBits f ++ rest)) (hn : w.length ≤ n)
    (j : ℕ) (hj : j < f.length) :
    let i := pre.length + 1 + 2 * j
    i + 1 ≤ n ∧ ((chunks n 1 w).drop i).take 1 = [f[j].toNat] := by
  let i := pre.length + 1 + 2 * j
  have hi : i < n := by
    rw [hw, List.length_append, List.length_append, length_frameBits] at hn
    unfold i
    omega
  have hdrop : (w.drop i).take 1 = [f[j]] := by
    rw [hw, show i = pre.length + (1 + 2 * j) by unfold i; omega,
      ← List.drop_drop, List.drop_left, payload_bit f rest j hj]
  have hlt : i < (chunks n 1 w).length := by simpa using hi
  refine ⟨hi, ?_⟩
  rw [List.take_one, List.head?_drop, List.getElem?_eq_getElem hlt, Ops.getElem_chunks,
    Nat.mul_one, hdrop]
  simp [ofBits_singleton]

private theorem wr_payload_succ (a : Array ℕ) (xs : List ℕ) (j : ℕ) (hj : j < xs.length) :
    wr (wr a 0 (xs.take j)) j [xs[j]] = wr a 0 (xs.take (j + 1)) := by
  have ht : (xs.take j).length = j := by simp [Nat.min_eq_left hj.le]
  simp only [wr, List.toList_toArray, List.take_zero, List.nil_append, Nat.zero_add,
    List.length_singleton, ht]
  rw [List.take_left' ht, ← List.drop_drop, List.drop_left' ht, List.drop_drop,
    List.take_succ_eq_append_getElem hj]
  simp [ht]
  omega

section Payload

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (κ S : ℕ) (H : Handler m)

/-- Every completed iteration extends the written prefix by one payload bit.
The initial put equality also handles the empty loop without any write. -/
theorem run_copyFrame {dst : String} {len base cap : Size} {s : Store} {a : Array ℕ}
    {w pre f rest : List Bool}
    (hw : w = pre ++ (frameBits f ++ rest)) (hn : w.length ≤ envG S κ "Ein")
    (hlen : len.eval κ (envG S κ) = f.length)
    (hoff : ∀ j, base.eval κ (bindVar (envG S κ) "j" j) = pre.length + 1)
    (hin : s.lookup "ein" = some (chunks (envG S κ "Ein") 1 w).toArray)
    (ha : s.lookup dst = some a) (hinit : s.put dst a = s)
    (hb : (explutCircuit S).buffer? dst = some ⟨dst, cap, 1⟩)
    (hsize : f.length ≤ a.size) (hne : "ein" ≠ dst) :
    Node.run (explutCircuit S) κ H (copyFrame dst len base) (envG S κ) s =
      pure (s.put dst (wr a 0 (bitsToNats f))) := by
  let I := fun j (t : Store) => t = s.put dst (wr a 0 ((bitsToNats f).take j))
  have init : I 0 s := by simp [I, wr, hinit]
  unfold copyFrame
  generalize he : Node.copy _ _ _ = body
  suffices step : ∀ j < len.eval κ (envG S κ), ∀ t, I j t →
      ∃ t', Node.run (explutCircuit S) κ H body (bindVar (envG S κ) "j" j) t =
        pure t' ∧ I (j + 1) t' by
    obtain ⟨t, ht, hI⟩ := ex_loop init step
    rw [ht]
    simp only [I, hlen, List.take_of_length_le (show (bitsToNats f).length ≤ f.length by simp)] at hI
    rw [hI]
  subst body
  intro j hj t ht
  rw [hlen] at hj
  unfold I at ht
  subst t
  let old := wr a 0 ((bitsToNats f).take j)
  let e := bindVar (envG S κ) "j" j
  let d : Ref := ⟨dst, ⟨0, [("j", 1)]⟩⟩
  let src : Ref := ⟨"ein", ⟨base, [("j", 2)]⟩⟩
  have hd : d.idx.eval κ e = j := by simp [d, e, Index.eval, Size.eval, bindVar]
  have hs : src.idx.eval κ e = pre.length + 1 + 2 * j := by
    simp only [src, e, Index.eval, hoff]
    simp [Size.eval, bindVar]
  have hsiz : old.size = a.size := size_wr _ _ _ (by simp; omega)
  obtain ⟨hbound, hbit⟩ := payload_chunk hw hn j hj
  have hread : (s.put dst old).lookup src.buf = some (chunks (envG S κ "Ein") 1 w).toArray :=
    (lookup_put_ne' _ _ _ _ hne).trans hin
  have hdst : (s.put dst old).lookup d.buf = some old :=
    lookup_put_self' s dst old (by rw [ha]; rfl)
  have hcopy := run_copy (explutCircuit S) κ H (env := e) (c := 1) (d := d) (src := src)
    hread (by simp only [hs, size_eval_lit, List.size_toArray, length_chunks]; exact hbound)
    hdst hb (by rw [hd, hsiz]; exact Nat.le_trans hj hsize)
    (fun y hy => lt_of_mem_chunks (List.mem_of_mem_drop (List.mem_of_mem_take hy)))
  refine ⟨_, hcopy, ?_⟩
  have hj' : j < (bitsToNats f).length := by simpa using hj
  simp only [I, hd, hs, size_eval_lit, List.toList_toArray, hbit, show d.buf = dst from rfl, put_put']
  rw [← wr_payload_succ a _ j hj']
  simp [d, old, bitsToNats]

end Payload

section Message

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (κ S : ℕ) (H : Handler m)

/-- The last frame contains one bit, which can go straight to the message buffer. -/
theorem run_payloadMu {base : Size} {s : Store} {w pre : List Bool} {μ : Bool}
    (hw : w = pre ++ (frameBits [μ] ++ [])) (hn : w.length ≤ envG S κ "Ein")
    (hoff : base.eval κ (envG S κ) = pre.length + 1)
    (hin : s.lookup "ein" = some (chunks (envG S κ "Ein") 1 w).toArray)
    (ha : s.lookup "mu" = some (Array.replicate 1 0)) :
    Node.run (explutCircuit S) κ H (.copy ⟨"mu", ⟨0, []⟩⟩ ⟨"ein", ⟨base, []⟩⟩ 1) (envG S κ) s =
      pure (s.put "mu" #[if μ then 1 else 0]) := by
  obtain ⟨hbound, hbit⟩ := payload_chunk hw hn 0 (by simp)
  simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] at hbound hbit
  have hcopy := run_copy (explutCircuit S) κ H (env := envG S κ) (c := 1)
    (d := ⟨"mu", ⟨0, []⟩⟩) (src := ⟨"ein", ⟨base, []⟩⟩) hin
    (by simpa [Index.eval, Size.eval, hoff] using hbound) ha (bufsf_mu S)
    (by simp [Index.eval, Size.eval])
    (fun y hy => lt_of_mem_chunks (List.mem_of_mem_drop (List.mem_of_mem_take hy)))
  rw [hcopy]
  simp only [Index.eval, size_eval_lit, List.map_nil, List.sum_nil, Nat.add_zero,
    List.toList_toArray, hoff, hbit]
  cases μ <;> rfl

end Message

private theorem names_put (s : Store) (b : String) (a : Array ℕ) :
    (s.put b a).map Prod.fst = s.map Prod.fst := by
  simp only [Store.put, List.map_map]
  apply List.map_congr_left
  rintro ⟨x,v⟩ _
  simp [Function.comp]
  split <;> rfl

private theorem no_change {s : Store} {b : String} {a : Array ℕ}
    (hn : (s.map Prod.fst).Nodup) (hl : s.lookup b = some a) :
    s.put b a = s := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    rcases p with ⟨y,t⟩
    simp only [List.map_cons, List.nodup_cons] at hn
    by_cases h : y = b
    · subst y
      have he : t = a := by simpa [List.lookup] using hl
      subst t
      simp only [Store.put, List.map_cons, ↓reduceIte, List.cons.injEq, true_and]
      conv_rhs => rw [← List.map_id s]
      apply List.map_congr_left
      rintro ⟨n,v⟩ hm
      have hne : n ≠ b := by
        rintro rfl
        exact hn.1 (List.mem_map.mpr ⟨_,hm,rfl⟩)
      simp [hne]
    · have hne : (b == y) = false := by simp [Ne.symm h]
      have ht : s.lookup b = some a := by simpa [List.lookup, hne] using hl
      change (if y = b then (y,a) else (y,t)) :: Store.put s b a = _
      simp [h, ih hn.2 ht]

private theorem initial_names (S κ : ℕ) (w : List Bool) :
    ((encInit S κ w).map Prod.fst).Nodup := by
  unfold encInit Implementation.initStore
  simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil, names_put,
    List.map_map, Function.comp_def]
  change ((explutCircuit 0).buffers.map Buffer.name).Nodup
  decide

/-! ### The parsing -/

section Main

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (κ S : ℕ) (H : Handler m) (hH0 : H.coins 0 = pure [])

set_option maxHeartbeats 800000 in
include hH0 in
theorem headStmt (hS : 0 < S) : HeadStmt κ m S H := by
  intro mpk x μ
  have hwl := length_encIn S κ mpk x μ
  have hg : (given κ).length = envG S κ "Lg" := by
    simp only [given, encodeTuple_cons, encodeTuple_nil, List.length_append, length_frameBits,
      List.length_replicate, List.length_nil, env_Lg]
    omega
  have hf1 : encIn S κ mpk x μ = frameBits (given κ) ++
      (frameBits (mpkWord (dims S κ) mpk) ++ encodeTuple [Growing.encAttribute κ x, [μ]]) := by
    rw [encIn, encodeTuple_cons, encodeTuple_cons]
  have hf2 : encIn S κ mpk x μ = (frameBits (given κ) ++ frameBits (mpkWord (dims S κ) mpk)) ++
      (frameBits (Growing.encAttribute κ x) ++ encodeTuple [[μ]]) := by
    rw [hf1, List.append_assoc, encodeTuple_cons]
  have hf3 : encIn S κ mpk x μ = (frameBits (given κ) ++ frameBits (mpkWord (dims S κ) mpk) ++
      frameBits (Growing.encAttribute κ x)) ++ (frameBits [μ] ++ []) := by
    simp only [hf2, List.append_assoc, encodeTuple_cons, encodeTuple_nil]
  have hein : (encInit S κ (encIn S κ mpk x μ)).lookup "ein" =
      some (chunks (envG S κ "Ein") 1 (encIn S κ mpk x μ)).toArray :=
    initStore_two_fst S κ _ _ (by decide) (by rw [bufsf_ein]; rfl)
  have hini : ∀ c B, (explutCircuit S).buffer? c = some B → c ≠ "ein" → c ≠ "xlen" →
      (encInit S κ (encIn S κ mpk x μ)).lookup c =
        some (Array.replicate (B.length.eval κ (envG S κ)) 0) := by
    intro c B hB h1 h2
    rw [encInit, initStore_two_lookup S κ _ _ h1 h2, hB]; rfl
  have hz0 : ∀ b : RB, (encInit S κ (encIn S κ mpk x μ)).lookup b.name =
      some (rlist (dims S κ).N (dims S κ).K (b.len (dims S κ) κ) (fun _ => 0)).toArray := by
    intro b
    rw [hini b.name _ (RB.buffer S b) (by cases b <;> decide) (by cases b <;> decide),
      show (⟨b.name, b.sz, "K"⟩ : Buffer).length = b.sz from rfl, sz_eval, rlist_zero,
      Array.replicate_eq_toArray_replicate]
  have h0wM : (encInit S κ (encIn S κ mpk x μ)).lookup "wM" =
      some (Array.replicate (envG S κ "Lmsk") 0) := hini _ _ (bufsf_wM S) (by decide) (by decide)
  have h0mpk : (encInit S κ (encIn S κ mpk x μ)).lookup "mpk" =
      some (Array.replicate (envG S κ "P" * envG S κ "N") 0) :=
    hini _ _ (bufsf_mpk S) (by decide) (by decide)
  have h0wX : (encInit S κ (encIn S κ mpk x μ)).lookup "wX" =
      some (Array.replicate (envG S κ "Lx") 0) := hini _ _ (bufsf_wX S) (by decide) (by decide)
  have h0xb : (encInit S κ (encIn S κ mpk x μ)).lookup "xb" = some (Array.replicate κ 0) :=
    hini _ _ (bufsf_xb S) (by decide) (by decide)
  have h0mu : (encInit S κ (encIn S κ mpk x μ)).lookup "mu" = some (Array.replicate 1 0) :=
    hini _ _ (bufsf_mu S) (by decide) (by decide)
  have h0zbit : (encInit S κ (encIn S κ mpk x μ)).lookup "zbit" = some (Array.replicate 1 0) :=
    hini _ _ (bufsf_zbit S) (by decide) (by decide)
  have h0one : (encInit S κ (encIn S κ mpk x μ)).lookup "one" =
      some (Array.replicate (envG S κ "N") 0) := hini _ _ (bufsf_one S) (by decide) (by decide)
  have h0wC : (encInit S κ (encIn S κ mpk x μ)).lookup "wC" =
      some (Array.replicate (envG S κ "Lct") 0) := hini _ _ (bufsf_wC S) (by decide) (by decide)
  have h0eout : (encInit S κ (encIn S κ mpk x μ)).lookup "eout" =
      some (Array.replicate (2 * envG S κ "Lct" + 1) 0) :=
    hini _ _ (bufsf_eout S) (by decide) (by decide)
  refine ⟨?s1, ?run, ?rep, ?xb, ?mu, ?wC, ?eout, ?scratch⟩
  case run =>
    simp only [encHead, Node.runAll_cons, Node.runAll_nil]
    rw [run_copyFrame κ S H (len := "Lmpk") (base := .add (.mul 2 "Lg") 2) (cap := "Lmsk")
      hf1 hwl (by simp [Size.eval, length_mpkWord])
      (by intro j; simp [Size.eval, bindVar, hg])
      hein h0wM (no_change (initial_names S κ _) h0wM) (bufsf_wM S) (by simp [length_mpkWord, env_Lmsk]) (by decide)]
    simp only [LawfulFailure.pure_eq, pure_bind]
    rw [run_pack' κ S H hH0
      (wr (Array.replicate (envG S κ "Lmsk") 0) 0 (bitsToNats (mpkWord (dims S κ) mpk)))
      (ps := [.mul "P" "N", "K"]) (n := envG S κ "P" * envG S κ "N") (w := envG S κ "K")
      (B := ⟨"mpk", .mul "P" "N", "K"⟩) (by simp [pvOf, Size.eval]) ?h2a ?h2z ?h2lt
      ⟨Array.replicate (envG S κ "P" * envG S κ "N") 0, ?h2b, by simp⟩ (bufsf_mpk S) rfl]
    simp only [LawfulFailure.pure_eq, pure_bind]
    rw [run_copyFrame κ S H (len := "Lx") (base := .add (.add (.mul 2 "Lg") (.mul 2 "Lmpk")) 3)
      (cap := "Lx") (dst := "wX") (a := Array.replicate (envG S κ "Lx") 0)
      hf2 hwl (by simp [Size.eval, length_attr, env_Lx])
      (by intro j; simp [Size.eval, bindVar, hg, length_mpkWord]; omega)
      ?h3w ?h3b ?h3init (bufsf_wX S) (by simp [length_attr, env_Lx]) (by decide)]
    simp only [LawfulFailure.pure_eq, pure_bind]
    rw [run_pack' κ S H hH0
      (wr (Array.replicate (envG S κ "Lx") 0) 0 (bitsToNats (Growing.encAttribute κ x)))
      (ps := [.kappa, 8]) (n := κ) (w := 8) (B := ⟨"xb", .kappa, 8⟩)
      (by simp [pvOf, Size.eval]) ?h4a ?h4z ?h4lt ⟨Array.replicate κ 0, ?h4b, by simp⟩
      (bufsf_xb S) rfl]
    simp only [LawfulFailure.pure_eq, pure_bind]
    rw [run_payloadMu κ S H
      (base := .add (.add (.add (.mul 2 "Lg") (.mul 2 "Lmpk")) (.mul 2 "Lx")) 4)
      hf3 hwl (by simp [Size.eval, hg, length_mpkWord, length_attr, env_Lx]; omega) ?h5w ?h5m]
    simp only [LawfulFailure.pure_eq, pure_bind]
    rw [run_monoMul1 κ S H hH0 (envE_N S κ) (envE_K S κ) ?h7z
      ⟨Array.replicate (envG S κ "N") 0, ?h7o, by simp [envE_N]⟩]
    simp only [LawfulFailure.pure_eq, pure_bind]
    rfl
    case h2z =>
      rw [size_wr _ _ _ (by simp [length_mpkWord, env_Lmsk])]
      simp only [Array.size_replicate, env_Lmsk, env_Lmpk, env_RB, Nat.mul_assoc]
      omega
    case h2lt => exact wr_lt2 (by simp) (bitsToNats_lt _)
    case h4z =>
      rw [size_wr _ _ _ (by simp [length_attr, env_Lx])]
      simp only [Array.size_replicate, env_Lx]
      omega
    case h4lt => exact wr_lt2 (by simp) (bitsToNats_lt _)
    case h3init =>
      apply no_change
      · rw [names_put, names_put]
        exact initial_names S κ _
      · simp [lookup_put_map, h0wX]
    all_goals simp [lookup_put_map, h0wM, h0mpk, h0wX, h0xb, h0mu, h0zbit, h0one, hein]
  case rep =>
    have hmpk : chunks (envG S κ "P" * envG S κ "N") (envG S κ "K") (natsToBits
        (List.take (envG S κ "P" * envG S κ "N" * envG S κ "K")
          (wr (Array.replicate (envG S κ "Lmsk") 0) 0 (bitsToNats (mpkWord (dims S κ) mpk))).toList)) =
        rlist (dims S κ).N (dims S κ).K (P (dims S κ) κ) (fun r => (mpkList mpk).getD r 0) := by
      have hlen : envG S κ "P" * envG S κ "N" * envG S κ "K" =
          (bitsToNats (mpkWord (dims S κ) mpk)).length := by
        rw [length_bitsToNats, length_mpkWord, env_Lmpk, env_RB, Nat.mul_assoc]
      rw [hlen, take_wr_zero, natsToBits_bitsToNats, envE_N, envE_K,
        chunks_mpk (dims S κ) mpk (envG S κ "P") (envD_P S κ), envE_P]
    have hone : (rcoefs (dims S κ).N (dims S κ).K 1).toArray =
        (rlist (dims S κ).N (dims S κ).K 1 (oneF (dims S κ))).toArray :=
      rcoefs_one_eq (dims S κ)
    intro b
    have h := hz0 b
    cases b <;> simp only [RB.name] at h ⊢ <;> simp [lookup_put_map, h, hmpk, hone, RB.len]
  case xb =>
    have hxb : chunks κ 8 (natsToBits (List.take (κ * 8)
        (wr (Array.replicate (envG S κ "Lx") 0) 0 (bitsToNats (Growing.encAttribute κ x))).toList)) =
        (List.ofFn x).map Fin.val := by
      have hlen : κ * 8 = (bitsToNats (Growing.encAttribute κ x)).length := by
        rw [length_bitsToNats, length_attr, Nat.mul_comm]
      rw [hlen, take_wr_zero, natsToBits_bitsToNats, chunks_attr]
    refine ⟨((List.ofFn x).map Fin.val).toArray, ?_, fun t ht => ?_⟩
    · simp [lookup_put_map, hxb, h0xb]
    · simp only [List.toList_toArray]; exact attr_byte x ht
  case scratch =>
    refine ⟨fun _ _ => 0,?_⟩
    intro b hb
    have hnot : b ≠ "ein" ∧ b ≠ "xlen" ∧ b ≠ "wM" ∧ b ≠ "mpk" ∧ b ≠ "wX" ∧
        b ≠ "xb" ∧ b ≠ "mu" ∧ b ≠ "one" := by
      exact (show ∀ c ∈ Blocks.Stripes.scratchNames,
        c ≠ "ein" ∧ c ≠ "xlen" ∧ c ≠ "wM" ∧ c ≠ "mpk" ∧ c ≠ "wX" ∧
        c ≠ "xb" ∧ c ≠ "mu" ∧ c ≠ "one" by decide) b hb
    obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈⟩ := hnot
    simp only [lookup_put_map,a₃,a₄,a₅,a₆,a₇,a₈,ite_false]
    rw [hini b _ (Blocks.Stripes.buffers_ok S b hb) a₁ a₂]
    exact congrArg some (Blocks.Stripes.initial_bytes S κ hS hb)
  all_goals simp [lookup_put_map, h0mu, h0wC, h0eout]

end Main

end AdvancedCryptography.ExpLUT.Arch.EncRun

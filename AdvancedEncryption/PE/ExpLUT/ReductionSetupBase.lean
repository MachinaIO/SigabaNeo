import PE.ExpLUT.ReductionGoals
import PE.ExpLUT.RunSizes
import PE.ExpLUT.RunCall
import SigabaNeoStd.Examples.Regev.ReductionSetup

/-!
# The setup of the attribute-hiding reduction: stores and single nodes

Tools for `PE.ExpLUT.ReductionSetup`:

* the named sizes of the own code (`oenv_*`, through `Arch.sizeEnv_of_lookup`);
* the reduction's store as a function on the names of its own buffers followed by the adversary's
  store renamed (`Stp.own`), with its lookups and writes;
* single nodes run on such a store (`Stp.run_const_own`, `Stp.run_copy_own`, …).

The handler `Red.HB` is the Regev reduction's handler (`HB_eq`), so the generic run lemmas of
`SigabaNeoStd.Examples.Regev.ReductionSetup` apply.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace AdvancedEncryption.ExpLUT.Red

open SigabaNeo SigabaNeo.Graph SigabaNeo.Graph.OracleXf Dim Arch

/-- The handler of the reduction is the Regev reduction's. -/
theorem HB_eq : (HB : Handler NB) = SigabaNeo.Examples.Regev.Red.HB := rfl

theorem HB_coins_zero : (HB : Handler NB).coins 0 = (pure [] : NB (List Bool)) := by
  rw [HB_eq]; exact SigabaNeo.Examples.Regev.Red.HB_coins_zero

theorem oConst_eq : oConst = SigabaNeo.Examples.Regev.Red.oConst := rfl
theorem oFC_eq : oFC = SigabaNeo.Examples.Regev.Red.oFC := rfl
theorem oLR_eq : oLR = SigabaNeo.Examples.Regev.Red.oLR := rfl

/-! ### The named sizes of the own code -/

namespace Consts

variable (C : Consts)

/-- The sizes of the own code are defined in order, each once. -/
theorem envOK_ownSizes : envOK [] C.ownSizes = true := by
  have key : ∀ (seen : List String) (l : List (String × Size)),
      envOK seen (l.map fun d =>
        if d.1 = "S" then (d.1, .const C.S) else if d.1 = "L" then (d.1, .const C.L)
        else if d.1 = "Wq" then (d.1, .const C.W) else if d.1 = "Nx" then (d.1, .const C.Nx)
        else d) =
      envOK seen (l.map fun d =>
        if d.1 = "S" then (d.1, .const 0) else if d.1 = "L" then (d.1, .const 0)
        else if d.1 = "Wq" then (d.1, .const 0) else if d.1 = "Nx" then (d.1, .const 0)
        else d) := by
    intro seen l
    induction l generalizing seen with
    | nil => rfl
    | cons p l ih =>
      obtain ⟨x, e⟩ := p
      simp only [List.map_cons]
      split_ifs <;> simp only [envOK, Size.vars, ih]
  unfold ownSizes
  rw [key]
  decide +kernel

set_option maxRecDepth 100000

theorem oenv_eq {x : String} {d : Size} (hl : C.ownSizes.lookup x = some d) :
    C.oenv x = d.eval C.κ C.oenv :=
  sizeEnv_of_lookup (impl := { ownRaw with sizes := C.ownSizes }) (envOK_ownSizes C) C.κ hl

theorem oenv_S : C.oenv "S" = C.S := (oenv_eq C (x := "S") rfl).trans rfl
theorem oenv_kk : C.oenv "kk" = C.κ := (oenv_eq C (x := "kk") rfl).trans rfl
theorem oenv_Nx : C.oenv "Nx" = C.Nx := (oenv_eq C (x := "Nx") rfl).trans rfl
theorem oenv_Wq : C.oenv "Wq" = C.W := (oenv_eq C (x := "Wq") rfl).trans rfl
theorem oenv_L : C.oenv "L" = C.L := (oenv_eq C (x := "L") rfl).trans rfl
theorem oenv_b' : C.oenv "b" = Nat.clog 2 (C.oenv "S" * 256) := (oenv_eq C (x := "b") rfl).trans rfl
theorem oenv_u' : C.oenv "u" = (C.oenv "b" + 16) * (C.κ + 1) :=
  (oenv_eq C (x := "u") rfl).trans rfl
theorem oenv_e' : C.oenv "e" = C.oenv "b" + 1 + 4 * Nat.clog 2 (C.κ + 1) :=
  (oenv_eq C (x := "e") rfl).trans rfl
theorem oenv_N' : C.oenv "N" = 2 ^ C.oenv "e" := (oenv_eq C (x := "N") rfl).trans rfl
theorem oenv_K' : C.oenv "K" = 1024 * C.oenv "u" * C.oenv "u" :=
  (oenv_eq C (x := "K") rfl).trans rfl
theorem oenv_mb' : C.oenv "mb" = 3 * (C.oenv "N" * C.oenv "K") + 408 * C.oenv "u" :=
  (oenv_eq C (x := "mb") rfl).trans rfl
theorem oenv_C2' : C.oenv "C2" = 2 * C.oenv "K" := (oenv_eq C (x := "C2") rfl).trans rfl
theorem oenv_J2' : C.oenv "J2" = 2 * C.oenv "b" := (oenv_eq C (x := "J2") rfl).trans rfl
theorem oenv_BC' : C.oenv "BC" = C.oenv "mb" + C.oenv "K" := (oenv_eq C (x := "BC") rfl).trans rfl

theorem oenv_b : C.oenv "b" = C.D.b := by rw [oenv_b', oenv_S]; rfl
theorem oenv_N : C.oenv "N" = C.D.N := by rw [oenv_N', oenv_e', oenv_b]; rfl
theorem oenv_u : C.oenv "u" = unit C.S C.κ := by rw [oenv_u', oenv_b]; rfl
theorem oenv_K : C.oenv "K" = C.D.K := by
  rw [oenv_K', oenv_u]; simp only [Consts.D, dims, modBits]; ring
theorem oenv_mb : C.oenv "mb" = C.D.mb := by rw [oenv_mb', oenv_N, oenv_K, oenv_u]; rfl
theorem oenv_C2 : C.oenv "C2" = 2 * C.D.K := by rw [oenv_C2', oenv_K]
theorem oenv_J2 : C.oenv "J2" = 2 * C.D.b := by rw [oenv_J2', oenv_b]
theorem oenv_BC : C.oenv "BC" = C.D.mb + C.D.K := by rw [oenv_BC', oenv_mb, oenv_K]

end Consts

/-! ### The reduction's store -/

namespace Stp

open SigabaNeo.Examples.Regev.Red (byName lookup_byName put_byName put_append setAt)

theorem put_prefixed_fresh (s : Store) (b : String) (hb : Fresh ap b) (v : Array ℕ) :
    (s.prefixed ap).put b v = s.prefixed ap := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    have hx : ¬ ap ++ e.1 = b := hb.append_ne e.1
    simp only [Store.prefixed, Store.put, List.map_cons, hx, ite_false] at ih ⊢
    rw [ih]

theorem put_byName_fresh (bs : List Buffer) (hbs : ∀ b ∈ bs, Fresh ap b.name)
    (f : String → Array ℕ) (x : String) (v : Array ℕ) :
    (byName bs f).put (ap ++ x) v = byName bs f := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hx : ¬ b.name = ap ++ x := (hbs b List.mem_cons_self).ne_append x
    simp only [byName, Store.put, List.map_cons, hx, ite_false] at ih ⊢
    rw [ih fun b hb => hbs b (List.mem_cons_of_mem _ hb)]

variable (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm)

/-- The names of the reduction's own buffers. -/
def ownNames : List String :=
  ownRaw.buffers.map (fun b => rp ++ b.name) ++
    ["r.l", "r.one1", "r.t", "r.t2", "r.in", "r.inl", "r.il", "r.Z"]

theorem names_ownBuffers : (ownBuffers C).map Buffer.name = ownNames := by
  simp [ownBuffers, ownBufs, ownNames, cbuf, List.map_map, Function.comp_def]

theorem ownNames_nodup : ownNames.Nodup := by
  unfold ownNames
  decide +kernel

theorem fresh_r (y : String) : Fresh ap (rp ++ y) := by
  intro h
  have e : (rp ++ y).toList = 'r' :: '.' :: y.toList := by
    simp only [String.toList_append, rp]; rfl
  rw [e, show ap.toList = ['a'] from rfl] at h
  simp at h

theorem fresh_own : ∀ b ∈ ownBuffers C, Fresh ap b.name := by
  intro b hb
  have : b.name ∈ ownNames := by rw [← names_ownBuffers C]; exact List.mem_map_of_mem hb
  simp only [ownNames, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at this
  rcases this with ⟨c, -, h⟩ | h
  · rw [← h]; exact fresh_r _
  · rcases h with h | h | h | h | h | h | h | h <;> rw [h]
    · exact fresh_r "l"
    · exact fresh_r "one1"
    · exact fresh_r "t"
    · exact fresh_r "t2"
    · exact fresh_r "in"
    · exact fresh_r "inl"
    · exact fresh_r "il"
    · exact fresh_r "Z"

/-- The reduction's own buffers holding `f`, followed by `A`'s store renamed. -/
abbrev own (f : String → Array ℕ) (Z : Store) : Store := byName (ownBuffers C) f ++ Z.prefixed ap

theorem lookup_own (f : String → Array ℕ) (Z : Store) (x : String) (hx : x ∈ ownNames) :
    (own C f Z).lookup x = some (f x) :=
  lookup_byName _ f _ x (by rw [names_ownBuffers]; exact hx)

theorem put_own (f : String → Array ℕ) (Z : Store) (x : String) (hx : x ∈ ownNames)
    (v : Array ℕ) : (own C f Z).put x v = own C (Function.update f x v) Z := by
  have hf : Fresh ap x := by
    rw [← names_ownBuffers C] at hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    exact fresh_own C b hb
  simp only [own, put_append, put_byName]
  rw [put_prefixed_fresh Z x hf v]

theorem lookup_own_pre (f : String → Array ℕ) (Z : Store) (x : String) :
    (own C f Z).lookup (ap ++ x) = Z.lookup x := by
  apply Store.lookup_append_prefixed
  intro e he
  simp only [byName, List.mem_map] at he
  obtain ⟨b, hb, rfl⟩ := he
  exact fresh_own C b hb

theorem put_own_pre (f : String → Array ℕ) (Z : Store) (x : String) (v : Array ℕ) :
    (own C f Z).put (ap ++ x) v = own C f (Z.put x v) := by
  simp only [own, put_append, Store.prefixed_put]
  rw [put_byName_fresh _ (fresh_own C) f x v]

theorem buffer?_rgraph_pre (x : String) :
    (rgraph C A kA a).buffer? (ap ++ x) = (A.buffer? x).map (Buffer.prefixed ap) := by
  have h1 : (ownBuffers C).find? (fun y => y.name == ap ++ x) = none := by
    rw [List.find?_eq_none]
    intro y hy
    simpa using (fresh_own C y hy).ne_append x
  have h2 : (A.buffers.map (Buffer.prefixed ap)).find? (fun y => y.name == ap ++ x) =
      (A.buffers.find? (fun y => y.name == x)).map (Buffer.prefixed ap) := by
    rw [List.find?_map]
    congr 1
    congr 1
    funext y
    simp [Buffer.prefixed, Function.comp]
  simp only [Implementation.buffer?, rgraph, List.find?_append, h1, h2, Option.none_or]

theorem buffer?_rgraph_own (x : String) (hx : x ∈ ownNames) :
    (rgraph C A kA a).buffer? x = (ownBuffers C).find? (fun y => y.name == x) := by
  rw [← names_ownBuffers C] at hx
  have : ((ownBuffers C).find? (fun y => y.name == x)).isSome := by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    exact List.find?_isSome.mpr ⟨b, hb, by simp⟩
  simp only [Implementation.buffer?, rgraph, List.find?_append]
  cases h : (ownBuffers C).find? (fun y => y.name == x) with
  | none => simp [h] at this
  | some b => rfl

/-- The width of the own buffer `x`. -/
def ownWidth (x : String) : ℕ :=
  (((ownBuffers C).find? (fun y => y.name == x)).map fun b => b.width.eval 0 fun _ => 0).getD 0

/-- The length of the own buffer `x`. -/
def ownLen (x : String) : ℕ :=
  (((ownBuffers C).find? (fun y => y.name == x)).map fun b => b.length.eval 0 fun _ => 0).getD 0

theorem own_const : ∀ b ∈ ownBuffers C, ∀ k e,
    b.width.eval k e = b.width.eval 0 (fun _ => 0) ∧ b.length.eval k e = b.length.eval 0 (fun _ => 0) := by
  intro b hb k e
  simp only [ownBuffers, ownBufs, cbuf, List.mem_append, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at hb
  rcases hb with ⟨c, -, rfl⟩ | h
  · exact ⟨rfl, rfl⟩
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem find?_own (b : Buffer) (hb : b ∈ ownBuffers C) :
    (ownBuffers C).find? (fun y => y.name == b.name) = some b := by
  have hnd : ((ownBuffers C).map Buffer.name).Nodup := by
    rw [names_ownBuffers]; exact ownNames_nodup
  obtain ⟨b', hb'⟩ : ∃ b', (ownBuffers C).find? (fun y => y.name == b.name) = some b' := by
    cases h : (ownBuffers C).find? (fun y => y.name == b.name) with
    | none => rw [List.find?_eq_none] at h; exact absurd (h b hb) (by simp)
    | some b' => exact ⟨b', rfl⟩
  have hm := List.mem_of_find?_eq_some hb'
  have hn : b'.name = b.name := by simpa using List.find?_some hb'
  rw [hb', List.inj_on_of_nodup_map hnd hm hb hn]

theorem ownLen_mem (b : Buffer) (hb : b ∈ ownBuffers C) :
    ownLen C b.name = b.length.eval 0 fun _ => 0 := by
  simp [ownLen, find?_own C b hb]

theorem buffer?_own_width (x : String) (hx : x ∈ ownNames) (env : String → ℕ) :
    ∃ b, (rgraph C A kA a).buffer? x = some b ∧ b.width.eval kA env = ownWidth C x := by
  rw [buffer?_rgraph_own C A kA a x hx]
  rw [← names_ownBuffers C] at hx
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
  refine ⟨b, find?_own C b hb, ?_⟩
  simp only [ownWidth, find?_own C b hb, Option.map_some, Option.getD_some]
  exact (own_const C b hb kA env).1

theorem size_setAt (arr : Array ℕ) (i : ℕ) (xs : List ℕ) :
    (setAt arr i xs).size = min i arr.size + xs.length + (arr.size - (i + xs.length)) := by
  simp [setAt]; omega

theorem setAt_eq_wr (arr : Array ℕ) (i : ℕ) (xs : List ℕ) : setAt arr i xs = wr arr i xs := rfl

/-! ### Single nodes on the reduction's store -/

section OwnRun

variable (f : String → Array ℕ) (Z : Store) (env : String → ℕ)

theorem writeRef_own (r : Ref) (xs : List ℕ) (hx : r.buf ∈ ownNames)
    (hsz : r.idx.eval kA env + xs.length ≤ (f r.buf).size)
    (hw : ∀ y ∈ xs, y < 2 ^ ownWidth C r.buf) :
    (writeRef (rgraph C A kA a) kA (own C f Z) env r xs : NB Store) =
      pure (own C (Function.update f r.buf (setAt (f r.buf) (r.idx.eval kA env) xs)) Z) := by
  obtain ⟨b, hb, hbw⟩ := buffer?_own_width C A kA a r.buf hx env
  rw [SigabaNeo.Examples.Regev.Red.writeRef_eq _ _ _ _ r xs (f r.buf) b
    (lookup_own C f Z _ hx) hb hsz (by rw [hbw]; exact hw), put_own C f Z _ hx]

theorem run_const_own (w c : ℕ) (r : Ref) (hx : r.buf ∈ ownNames)
    (hsz : r.idx.eval kA env + 1 ≤ (f r.buf).size) (hw : c % 2 ^ w < 2 ^ ownWidth C r.buf) :
    Node.run (rgraph C A kA a) kA HB (.call oConst [cs w, cs c] [] [r]) env (own C f Z) =
      pure (own C (Function.update f r.buf (setAt (f r.buf) (r.idx.eval kA env) [c % 2 ^ w])) Z) := by
  obtain ⟨b, hb, hbw⟩ := buffer?_own_width C A kA a r.buf hx env
  rw [HB_eq, oConst_eq, SigabaNeo.Examples.Regev.Red.run_const _ _ _ _ w c r (f r.buf) b
    (lookup_own C f Z _ hx) hb hsz (by rw [hbw]; exact hw), put_own C f Z _ hx]

theorem run_copy_own (d src : Ref) (c : Size) (hxd : d.buf ∈ ownNames)
    (hxs : src.buf ∈ ownNames)
    (hszs : src.idx.eval kA env + c.eval kA env ≤ (f src.buf).size)
    (hszd : d.idx.eval kA env + c.eval kA env ≤ (f d.buf).size)
    (hw : ∀ y ∈ ((f src.buf).toList.drop (src.idx.eval kA env)).take (c.eval kA env),
      y < 2 ^ ownWidth C d.buf) :
    Node.run (rgraph C A kA a) kA HB (.copy d src c) env (own C f Z) =
      pure (own C (Function.update f d.buf (setAt (f d.buf) (d.idx.eval kA env)
        (((f src.buf).toList.drop (src.idx.eval kA env)).take (c.eval kA env)))) Z) := by
  rw [Node.run_copy,
    SigabaNeo.Examples.Regev.Red.readRef_eq kA _ env src _ (f src.buf) (lookup_own C f Z _ hxs) hszs,
    pure_bind, writeRef_own C A kA a f Z env d _ hxd (by
      have : (((f src.buf).toList.drop (src.idx.eval kA env)).take (c.eval kA env)).length =
          c.eval kA env := by simp; omega
      rw [this]; exact hszd) hw]

theorem readRef_fr (x : String) (hx : x ∈ ownNames) (c : ℕ) (hc : c ≤ (f x).size) :
    (readRef kA (own C f Z) env (fr x) c : NB (List ℕ)) = pure ((f x).toList.take c) := by
  rw [SigabaNeo.Examples.Regev.Red.readRef_eq kA _ env (fr x) c (f x) (lookup_own C f Z _ hx)
    (by simpa [fr, Index.eval, Size.eval] using hc)]
  simp [fr, Index.eval, Size.eval]

/-- Writes of whole buffers, in order. -/
def writes (f : String → Array ℕ) (l : List (Ref × List ℕ)) : String → Array ℕ :=
  l.foldl (fun g p => Function.update g p.1.buf p.2.toArray) f

theorem foldlM_write_own (l : List (Ref × List ℕ))
    (hl : ∀ p ∈ l, p.1.buf ∈ ownNames ∧ p.1.idx.eval kA env = 0 ∧
      p.2.length = ownLen C p.1.buf ∧ ∀ y ∈ p.2, y < 2 ^ ownWidth C p.1.buf) :
    ∀ f : String → Array ℕ, (∀ p ∈ l, (f p.1.buf).size = ownLen C p.1.buf) →
    (l.foldlM (fun s (p : Ref × List ℕ) => writeRef (rgraph C A kA a) kA s env p.1 p.2)
        (own C f Z) : NB Store) = pure (own C (writes f l) Z) := by
  induction l with
  | nil => intro f _; rfl
  | cons p l ih =>
    intro f hf
    obtain ⟨h1, h2, h3, h4⟩ := hl p (List.mem_cons_self ..)
    have hfp := hf p (List.mem_cons_self ..)
    rw [List.foldlM_cons, writeRef_own C A kA a f Z env p.1 p.2 h1
      (by rw [h2, hfp, h3]; omega) h4, pure_bind, h2]
    have hs : setAt (f p.1.buf) 0 p.2 = p.2.toArray := by
      apply Array.ext'
      simp [setAt, h3, hfp]
    rw [hs]
    refine ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) _ ?_
    intro q hq
    by_cases e : q.1.buf = p.1.buf
    · rw [e]; simp [h3]
    · rw [Function.update_of_ne e]; exact hf q (List.mem_cons_of_mem _ hq)

end OwnRun

end Stp

end AdvancedEncryption.ExpLUT.Red

end

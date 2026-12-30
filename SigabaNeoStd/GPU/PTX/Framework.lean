import SigabaNeoStd.GPU.PTX.Memory

/-!
# Write-Once Single-Thread PTX Runs (`PtxSym.Framework`)

`SingleThreadPtxSpec` describes a single-thread run (`grid = (1,1,1), block = (1,1,1)`) that loads
only initial memory and stores to each location at most once. `to_exec_bundle` proves the execution
part of `ptxSemantics.Terminates` for it, through the sequential run of `PtxSym.Memory`.
`abiLaunch_admits` admits the launch of any six-parameter ABI v1 kernel.
-/

namespace PtxSym

open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-- Abstract characterization of the single thread's canonical trace. -/
structure ThreadTraceOk {T : Type} (P : Prog T Nat Nat Loc Reg) (numOut : ℕ)
    (writeLocs : Loc → Prop) (tr : Trace) : Prop where
  records_ok : ∀ (i : ℕ) (rec : StepOut Loc), tr[i]? = some rec →
    rec = recPure ∨
    rec = recExit ∨
    (∃ ls v, rec = recRead ls v ∧
      (∀ l ∈ ls, Ordinary l ∧ ¬ writeLocs l ∧ ∃ n, P.init l = .num n)) ∨
    (∃ ls v, rec = recWrite ls v ∧
      ls.Nodup ∧
      (∀ l ∈ ls, (∃ k off, l = .heap k off ∧ isWritableAllocIdx numOut k = true) ∧ writeLocs l))
  no_dup_write : ∀ (i₁ i₂ : ℕ) ls₁ v₁ ls₂ v₂,
    tr[i₁]? = some (recWrite ls₁ v₁) →
    tr[i₂]? = some (recWrite ls₂ v₂) →
    i₁ ≠ i₂ →
    ∀ l, l ∈ ls₁ → l ∉ ls₂

/-- Full single-thread kernel execution specification for `ptxSemantics.Terminates`. -/
structure SingleThreadPtxSpec {T : Type} [Subsingleton T] [Inhabited T]
    (P : Prog T Nat Nat Loc Reg) (numOut : ℕ)
    (outSizes : Fin numOut → ℕ) (status : UInt32) (outViews : Fin numOut → ByteArray) where
  writeLocs : Loc → Prop
  tr : Trace
  st : ℕ → TState Reg
  st_zero : st 0 = (P.env default).start
  step_valid : ∀ i (hi : i < tr.length), Valid (P.env default) (st i) (tr[i]'hi) (st (i + 1))
  step_det : ∀ i (hi : i < tr.length) r s', Valid (P.env default) (st i) r s' →
    match tr[i]'hi with
    | ⟨[[.acc ⟨ls, .read .weak .ret (.num v)⟩]], []⟩ =>
      ∃ rv : Val, r = ⟨[[.acc ⟨ls, .read .weak .ret rv⟩]], []⟩ ∧ (rv = .num v → s' = st (i + 1))
    | rec => r = rec ∧ s' = st (i + 1)
  end_exited : Exited (P.env default) (st tr.length)
  end_no_step : ∀ r s', ¬ Valid (P.env default) (st tr.length) r s'
  no_blocks_any : ∀ s r s', Valid (P.env default) s r s' →
    r.unit = [] ∧ ∀ b ∈ r.own, ∀ o ∈ b, (match o with
      | .acc a => a.op.blocks = false
      | _ => True)
  trace_ok : ThreadTraceOk P numOut writeLocs tr
  read_vals : ∀ (i : ℕ) ls v, tr[i]? = some (recRead ls v) →
    v < 2 ^ (8 * ls.length) ∧
    ∀ (j : ℕ) (l : Loc), ls[j]? = some l → P.init l = .num (bits v (8 * j) 8)
  status_ok : ∀ k : Fin 4,
    let b := ((status >>> UInt32.ofNat (8 * k.val)) &&& 0xFF).toUInt8
    (∃ (i : ℕ) (ls : List Loc) (v : ℕ) (j : ℕ), tr[i]? = some (recWrite ls v) ∧
      ls[j]? = some (.heap 5 k.val) ∧ Val.part (.num v) 8 j = some b.toNat) ∨
    (¬ writeLocs (.heap 5 k.val) ∧ P.init (.heap 5 k.val) = .num b.toNat)
  out_ok : ∀ j : Fin numOut, ∃ hsz : (outViews j).size = outSizes j,
    ∀ off (hoff : off < outSizes j),
      let b := (outViews j).data[off]'(by change (outViews j).data.size = outSizes j at hsz; omega)
      (∃ (i : ℕ) (ls : List Loc) (v : ℕ) (idx : ℕ), tr[i]? = some (recWrite ls v) ∧
        ls[idx]? = some (.heap (6 + j.val) off) ∧ Val.part (.num v) 8 idx = some b.toNat) ∨
      (¬ writeLocs (.heap (6 + j.val) off) ∧ P.init (.heap (6 + j.val) off) = .num b.toNat)
  init_ok : ∀ l, (P.init l).owed = false ∧ (Ordinary l → (P.init l).obj = false)
  space_ok : ∀ l, Ordinary l → P.space l ≠ .shared ∧ P.space l ≠ .tmem

/-- Single-thread PTX launch config: `grid = (1,1,1)`, `block = (1,1,1)`, zero shared memory. -/
def singleThreadPtxConfig : PtxLaunchConfig := ⟨1, 1, 1, 1, 1, 1, 0, false⟩

/-- Reusable `KLaunch.Admits` proof for any stateless 6-param `.u64` ABI v1 PTX kernel
with empty `dirs`, `ext = none`, `peers = false`, and only `.param` variables in `V.vars`. -/
theorem abiLaunch_admits {numIn numOut : ℕ}
    (d : KDecoded)
    (hParams : d.params.length = 6 ∧ ∀ v ∈ d.params, v.size = 8)
    (hOnlyParams : ∀ v ∈ d.V.vars, v.space = .param)
    (hExt : d.ext = none)
    (hDirs : d.dirs = [])
    (hPeers : d.peers = false)
    (params : List UInt64) (inViews : Fin numIn → ByteArray) (coins : ByteArray)
    (outSizes : Fin numOut → ℕ) (inAligns : Fin numIn → ℕ) (outAligns : Fin numOut → ℕ)
    (scratchBytes : ℕ) (L : PtxHeapLayout numIn numOut)
    (hL : AdmissiblePtxLayout params.length (fun i => (inViews i).size) inAligns
      outSizes outAligns scratchBytes coins.size [] L)
    (initScratch : ℕ → Option (Fin 256)) (initOut : Fin numOut → ℕ → Option (Fin 256)) :
    (abiLaunch singleThreadPtxConfig params inViews coins outSizes scratchBytes L initScratch initOut).Admits d := by
  let ℓ := abiLaunch singleThreadPtxConfig params inViews coins outSizes scratchBytes L initScratch initOut
  have hArgsBound : ∀ p n, (p, n) ∈ d.params.zip ℓ.args → n < 256 ^ p.size := by
    intro p n hmem
    have hp : p ∈ d.params := (List.of_mem_zip hmem).1
    have hn : n ∈ ℓ.args := (List.of_mem_zip hmem).2
    rw [hParams.2 p hp]
    have hp1 := hL.params_bounds.2.1
    have hp2 := hL.inDesc_bounds.2.1
    have hp3 := hL.outDesc_bounds.2.1
    have hp4 := hL.scratch_bounds.2.1
    have hp5 := hL.coins_bounds.2.1
    have hp6 := hL.status_bounds.2.1
    simp only [ℓ, abiLaunch, List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hAllocsBound : ∀ A ∈ ℓ.allocs, A.base + A.size ≤ 2 ^ 64 := by
    intro A hA
    simp only [ℓ, abiLaunch, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_ofFn, List.mem_filterMap] at hA
    rcases hA with (((rfl | rfl | rfl | rfl | rfl | rfl) | ⟨j, rfl⟩) | ⟨i, _, hi⟩)
    · have := hL.params_bounds.2.1; dsimp only; omega
    · have := hL.inDesc_bounds.2.1; dsimp only; omega
    · have := hL.outDesc_bounds.2.1; dsimp only; omega
    · have := hL.scratch_bounds.2.1; dsimp only; omega
    · have := hL.coins_bounds.2.1; dsimp only; omega
    · have := hL.status_bounds.2.1; dsimp only; omega
    · have := (hL.out_bounds j).2.1; dsimp only; omega
    · split_ifs at hi with h
      · injection hi with hi; subst hi; have := (hL.in_bounds i).2.1; dsimp only; omega
  have hNoVarOverlap : ∀ A ∈ ℓ.allocs, ∀ c t n, A.base ≤ n → n < A.base + A.size →
      (d.vars ℓ.dyn).locateIn ℓ.clusters c t .generic 1 n = none := by
    intro A _ c t n _ _
    have hloc_none : ∀ c' t' sp a, sp ≠ .param → d.V.locate c' t' sp 1 a = none := by
      intro c' t' sp a hne
      unfold Vars.locate
      have hfil : d.V.vars.filter (·.space == sp) = [] := by
        rw [List.filter_eq_nil_iff]
        intro v hv
        rw [hOnlyParams v hv]
        simp [beq_iff_eq, hne.symm]
      rw [hfil]; rfl
    have hvars : d.vars ℓ.dyn = d.V := by
      cases hV : d.V with
      | mk vs => simp [KDecoded.vars, hExt, hV]
    rw [hvars, Vars.locateIn_generic]
    split_ifs
    · exact hloc_none _ _ .shared _ (by decide)
    · exact hloc_none _ _ .local _ (by decide)
    · exact hloc_none _ _ .global _ (by decide)
  have hAllocsDisj : ∀ (k k' : Nat) (A A' : Alloc),
      ℓ.allocs[k]? = some A → ℓ.allocs[k']? = some A' → k ≠ k' →
      A.base + A.size ≤ A'.base ∨ A'.base + A'.size ≤ A.base := by
    intro k k' A A' hAk hAk' hne
    have hNoAlias : ∀ i j, ¬ (L.inAddrs i == L.outAddrs j && (inViews i).size == outSizes j && outSizes j > 0) := by
      intro i j h
      have hdisj := (hL.in_out_alias i j).resolve_right (by simp)
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      rcases hdisj with h1 | h2 <;> omega
    let fixedPairs : List (ℕ × ℕ) := [
      (L.paramsAddr, params.length * 8),
      (L.inViewsDescAddr, numIn * 16),
      (L.outViewsDescAddr, numOut * 16),
      (L.scratchAddr, scratchBytes),
      (L.coinsAddr, coins.size),
      (L.statusAddr, 4)
    ]
    have hClass : ∀ (idx : ℕ) (B : Alloc), ℓ.allocs[idx]? = some B →
        (∃ a : Fin 6, idx = a.val ∧ (B.base, B.size) = fixedPairs[a.val]!) ∨
        (∃ j : Fin numOut, idx = 6 + j.val ∧ (B.base, B.size) = (L.outAddrs j, outSizes j)) ∨
        (∃ i : Fin numIn, idx = 6 + numOut + i.val ∧ (B.base, B.size) = (L.inAddrs i, (inViews i).size)) := by
      intro idx B hB
      by_cases h6 : idx < 6
      · left
        refine ⟨⟨idx, h6⟩, rfl, ?_⟩
        simp only [ℓ, abiLaunch] at hB
        rw [List.getElem?_append_left (by simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn]; omega),
          List.getElem?_append_left (by simp only [List.length_cons, List.length_nil]; omega)] at hB
        have hidx : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 := by omega
        rcases hidx with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hB; subst hB; rfl)
      · by_cases ho : idx < 6 + numOut
        · right; left
          refine ⟨⟨idx - 6, by omega⟩, by dsimp only; omega, ?_⟩
          simp only [ℓ, abiLaunch] at hB
          rw [List.getElem?_append_left (by simp; omega),
            List.getElem?_append_right (by simp; omega)] at hB
          simp only [List.length_cons, List.length_nil] at hB
          rw [List.getElem?_ofFn, dite_eq_left (show idx - 6 < numOut by omega)] at hB
          injection hB with hB; subst hB; rfl
        · right; right
          simp only [ℓ, abiLaunch] at hB
          rw [List.getElem?_append_right (by simp; omega)] at hB
          simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn] at hB
          have hfm_map : ∀ (l : List (Fin numIn)) (p : Fin numIn → Bool) (f : Fin numIn → Alloc),
              (∀ i ∈ l, p i = false) →
              l.filterMap (fun i => if p i then none else some (f i)) = l.map f := by
            intro l p f hp
            induction l with
            | nil => rfl
            | cons x xs ih =>
              simp only [List.filterMap_cons, List.map_cons, hp x List.mem_cons_self, Bool.false_eq_true, ↓reduceIte]
              congr 1; exact ih fun y hy => hp y (List.mem_cons_of_mem x hy)
          have hall_false : ∀ i ∈ List.finRange numIn,
              ((List.finRange numOut).any fun j =>
                L.inAddrs i == L.outAddrs j && (inViews i).size == outSizes j && outSizes j > 0) = false := by
            intro i _
            rw [List.any_eq_false]
            intro j _
            by_contra hne_f
            exact hNoAlias i j hne_f
          rw [hfm_map _ _ _ hall_false, List.getElem?_map] at hB
          by_cases hi : idx - (6 + numOut) < numIn
          · have hlt_fr : idx - (6 + numOut) < (List.finRange numIn).length := by simp [hi]
            rw [List.getElem?_eq_getElem hlt_fr, List.getElem_finRange] at hB
            simp only [Option.map_some, Option.some.injEq] at hB; subst hB
            exact ⟨⟨idx - (6 + numOut), hi⟩, by dsimp only; omega, rfl⟩
          · have hge_fr : (List.finRange numIn).length ≤ idx - (6 + numOut) := by simp; omega
            rw [List.getElem?_eq_none hge_fr] at hB; cases hB
    have hfp_mem : ∀ a : Fin 6, fixedPairs[a.val]! ∈ fixedPairs := fun a => by
      fin_cases a <;> simp [fixedPairs]
    rcases hClass k A hAk with ⟨a, rfl, hA⟩ | ⟨j, rfl, hA⟩ | ⟨i, rfl, hA⟩ <;>
    rcases hClass k' A' hAk' with ⟨a', rfl, hA'⟩ | ⟨j', rfl, hA'⟩ | ⟨i', rfl, hA'⟩
    · have hne' : a.val ≠ a'.val := fun h => hne h
      have hd := hL.sys_disjoint.1 a.val a'.val a.isLt a'.isLt hne'
      have h1 := congrArg Prod.fst hA; have h2 := congrArg Prod.snd hA
      have h3 := congrArg Prod.fst hA'; have h4 := congrArg Prod.snd hA'
      dsimp only at h1 h2 h3 h4; rw [h1, h2, h3, h4]; exact hd
    · have hd := hL.sys_disjoint.2.2 j' fixedPairs[a.val]! (hfp_mem a)
      have h1 := congrArg Prod.fst hA; have h2 := congrArg Prod.snd hA
      have h3 := congrArg Prod.fst hA'; have h4 := congrArg Prod.snd hA'
      dsimp only at h1 h2 h3 h4; rw [h1, h2, h3, h4]; exact hd.symm
    · have hd := hL.sys_disjoint.2.1 i' fixedPairs[a.val]! (hfp_mem a)
      have h1 := congrArg Prod.fst hA; have h2 := congrArg Prod.snd hA
      have h3 := congrArg Prod.fst hA'; have h4 := congrArg Prod.snd hA'
      dsimp only at h1 h2 h3 h4; rw [h1, h2, h3, h4]; exact hd.symm
    · have hd := hL.sys_disjoint.2.2 j fixedPairs[a'.val]! (hfp_mem a')
      have h1 := congrArg Prod.fst hA; have h2 := congrArg Prod.snd hA
      have h3 := congrArg Prod.fst hA'; have h4 := congrArg Prod.snd hA'
      dsimp only at h1 h2 h3 h4; rw [h1, h2, h3, h4]; exact hd
    · have hne' : j ≠ j' := fun h => hne (by rw [h])
      have hd := hL.out_disjoint j j' hne'
      have h1 := congrArg Prod.fst hA; have h2 := congrArg Prod.snd hA
      have h3 := congrArg Prod.fst hA'; have h4 := congrArg Prod.snd hA'
      dsimp only at h1 h2 h3 h4; rw [h1, h2, h3, h4]; exact hd
    · have hd := (hL.in_out_alias i' j).resolve_right (by simp)
      have h1 := congrArg Prod.fst hA; have h2 := congrArg Prod.snd hA
      have h3 := congrArg Prod.fst hA'; have h4 := congrArg Prod.snd hA'
      dsimp only at h1 h2 h3 h4; rw [h1, h2, h3, h4]; exact hd.symm
    · have hd := hL.sys_disjoint.2.1 i fixedPairs[a'.val]! (hfp_mem a')
      have h1 := congrArg Prod.fst hA; have h2 := congrArg Prod.snd hA
      have h3 := congrArg Prod.fst hA'; have h4 := congrArg Prod.snd hA'
      dsimp only at h1 h2 h3 h4; rw [h1, h2, h3, h4]; exact hd
    · have hd := (hL.in_out_alias i j').resolve_right (by simp)
      have h1 := congrArg Prod.fst hA; have h2 := congrArg Prod.snd hA
      have h3 := congrArg Prod.fst hA'; have h4 := congrArg Prod.snd hA'
      dsimp only at h1 h2 h3 h4; rw [h1, h2, h3, h4]; exact hd
    · have hne' : i ≠ i' := fun h => hne (by rw [h])
      have hd := hL.in_disjoint i i' hne'
      have h1 := congrArg Prod.fst hA; have h2 := congrArg Prod.snd hA
      have h3 := congrArg Prod.fst hA'; have h4 := congrArg Prod.snd hA'
      dsimp only at h1 h2 h3 h4; rw [h1, h2, h3, h4]; exact hd
  refine ⟨by simp [abiLaunch, singleThreadPtxConfig],
    by simp [abiLaunch, singleThreadPtxConfig],
    by simp [abiLaunch, hParams.1], hArgsBound, hAllocsBound, hAllocsDisj,
    hNoVarOverlap, .nil, by simp [abiLaunch], ?_, ?_⟩
  · simp [hDirs, abiLaunch, singleThreadPtxConfig, PTX.checkLaunchDirectives]; decide
  · simp [hPeers, abiLaunch, singleThreadPtxConfig, checkCluster, PTX.vol]; decide

/-! ## Transfer to sequential memory -/

section Transfer

variable {T : Type} [Subsingleton T] [Inhabited T]
  {P : Prog T Nat Nat Loc Reg} {numOut : ℕ}
  {outSizes : Fin numOut → ℕ} {status : UInt32} {outViews : Fin numOut → ByteArray}

/-- Effect of one record on memory. -/
private def eff (m : Mem) : StepOut Loc → Mem
  | ⟨[[.acc ⟨ls, .write .weak v⟩]], []⟩ => upd m ls v
  | _ => m

private def SingleThreadPtxSpec.mem (S : SingleThreadPtxSpec P numOut outSizes status outViews) (i : ℕ) : Mem :=
  (S.tr.take i).foldl eff P.init

private theorem mem_succ (S : SingleThreadPtxSpec P numOut outSizes status outViews) {i : ℕ} (hi : i < S.tr.length) :
    S.mem (i + 1) = eff (S.mem i) S.tr[i] := by
  unfold SingleThreadPtxSpec.mem
  rw [List.take_succ_eq_append_getElem hi, List.foldl_append]
  rfl

/-- One step changes only the locations it writes. -/
private theorem mem_step (S : SingleThreadPtxSpec P numOut outSizes status outViews) {i : ℕ} (hi : i < S.tr.length)
    {l : Loc} (hl : ∀ ls v, S.tr[i]? = some (recWrite ls v) → l ∉ ls) : S.mem (i + 1) l = S.mem i l := by
  rw [mem_succ S hi]
  have htr : S.tr[i]? = some S.tr[i] := List.getElem?_eq_getElem hi
  rcases S.trace_ok.records_ok i _ htr with h | h | ⟨_, _, h, _⟩ | ⟨ls, v, h, _⟩
  · rw [h]; rfl
  · rw [h]; rfl
  · rw [h]; rfl
  · rw [h]
    exact ite_eq_right (hl ls v (htr.trans (congrArg some h)))

private theorem mem_init (S : SingleThreadPtxSpec P numOut outSizes status outViews) {l : Loc} (hl : ¬ S.writeLocs l) :
    ∀ i ≤ S.tr.length, S.mem i l = P.init l := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    refine (mem_step S hi fun ls v htr hmem => hl ?_).trans (ih (Nat.le_of_succ_le hi))
    rcases S.trace_ok.records_ok i _ htr with h | h | ⟨_, _, h, _⟩ | ⟨_, _, h, _, hok⟩ <;> cases h
    exact (hok l hmem).2

private theorem mem_written (S : SingleThreadPtxSpec P numOut outSizes status outViews) {i idx v : ℕ} {ls : List Loc} {l : Loc}
    (htr : S.tr[i]? = some (recWrite ls v)) (hidx : ls[idx]? = some l) :
    S.mem S.tr.length l = .num (bits v (8 * idx) 8) := by
  obtain ⟨hi, hrec⟩ := List.getElem?_eq_some_iff.mp htr
  have hmem := List.mem_of_getElem? hidx
  have hnd : ls.Nodup := by
    rcases S.trace_ok.records_ok i _ htr with h | h | ⟨_, _, h, _⟩ | ⟨_, _, h, hnd, _⟩ <;> cases h
    exact hnd
  have H : ∀ k, i < k → k ≤ S.tr.length → S.mem k l = .num (bits v (8 * idx) 8) := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro h1 h2
      rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h | rfl
      · exact (mem_step S h2 fun ls' v' htr' =>
          S.trace_ok.no_dup_write i k ls v ls' v' htr htr' (Nat.ne_of_lt h) l hmem).trans (ih h (Nat.le_of_succ_le h2))
      · rw [mem_succ S h2, hrec]
        obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hidx
        have e : ls.idxOf l = idx := by rw [← hget]; exact hnd.idxOf_getElem idx hlt
        change upd _ ls v l = _
        rw [upd, ite_eq_left hmem, e]
  exact H _ hi le_rfl

/-- The write-once run as a run on sequential memory. -/
def SingleThreadPtxSpec.toMem (S : SingleThreadPtxSpec P numOut outSizes status outViews) :
    MemSpec P numOut outSizes status outViews where
  tr := S.tr
  st := S.st
  mm := S.mem
  st_zero := S.st_zero
  mm_zero := rfl
  step_valid := S.step_valid
  step_det := S.step_det
  act := fun i hi => by
    have htr : S.tr[i]? = some S.tr[i] := List.getElem?_eq_getElem hi
    rw [mem_succ S hi]
    rcases S.trace_ok.records_ok i _ htr with h | h | ⟨ls, v, h, hok⟩ | ⟨ls, v, h, hnd, hok⟩
    · rw [h]; exact .pure
    · rw [h]; exact .exit
    · obtain ⟨hv, hinit⟩ := S.read_vals i ls v (htr.trans (congrArg some h))
      rw [h]
      exact .read ls v (fun l hl => (hok l hl).1) hv fun j l hj =>
        (mem_init S (hok l (List.mem_of_getElem? hj)).2.1 i hi.le).trans (hinit j l hj)
    · rw [h]; exact .write ls v hnd fun l hl => (hok l hl).1
  end_exited := S.end_exited
  end_no_step := S.end_no_step
  no_blocks_any := S.no_blocks_any
  status_ok := fun k => by
    rcases S.status_ok k with ⟨i, ls, v, j, htr, hj, hp⟩ | ⟨hn, hinit⟩
    · exact (mem_written S htr hj).trans (congrArg Val.num (Option.some.inj hp))
    · exact (mem_init S hn _ le_rfl).trans hinit
  out_ok := fun j => by
    obtain ⟨hsz, hout⟩ := S.out_ok j
    refine ⟨hsz, fun off hoff => ?_⟩
    rcases hout off hoff with ⟨i, ls, v, idx, htr, hj, hp⟩ | ⟨hn, hinit⟩
    · exact (mem_written S htr hj).trans (congrArg Val.num (Option.some.inj hp))
    · exact (mem_init S hn _ le_rfl).trans hinit
  init_ok := S.init_ok
  space_ok := S.space_ok

/-- The execution part of `ptxSemantics.Terminates` for a write-once run. -/
theorem SingleThreadPtxSpec.to_exec_bundle (S : SingleThreadPtxSpec P numOut outSizes status outViews) :
    P.Safe ∧
    (∃ runs, P.Complete runs ∧ P.Runs runs ∧
      ∃ (E : Type) (G : Exec (ids T Nat Nat Loc) E), P.Executes runs G ∧ G.Admitted) ∧
    (∀ runs, P.Complete runs → P.Runs runs →
      ∀ (E : Type) (G : Exec (ids T Nat Nat Loc) E), P.Executes runs G → G.Admitted →
        PreservesReadOnly numOut G ∧ ReadsOutput G outSizes status outViews) :=
  S.toMem.to_exec_bundle

end Transfer

end PtxSym

import SigabaNeoStd.GPU.PTX.Events
import SigabaNeoStd.GPU.PTX.Bytes

/-!
# Single-thread runs on sequential memory (`PtxSym.Memory`)

`MemSpec` is a run of one thread whose loads read, and whose stores update, a sequential byte memory.
`MemSpec.to_exec_bundle` transfers it to the Lachesis memory model: the program is safe, an admitted
execution exists, and every complete admitted execution ends with the bytes of the sequential memory.
A location may be written and read back any number of times. Standard axioms only.
-/

namespace PtxSym

open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-- Standard record constructors emitted by weak PTX loads/stores/ALU/exit. -/
def recPure : StepOut Loc := ⟨[], []⟩
def recExit : StepOut Loc := ⟨[[.exit]], []⟩
def recRead (ls : List Loc) (v : Nat) : StepOut Loc := ⟨[[.acc ⟨ls, .read .weak .ret (.num v)⟩]], []⟩
def recWrite (ls : List Loc) (v : Nat) : StepOut Loc := ⟨[[.acc ⟨ls, .write .weak v⟩]], []⟩

/-- Ordinary global/parameter/local location (not `.shared` and not `.tmem`). -/
def Ordinary (l : Loc) : Prop :=
  (∃ k off, l = .heap k off) ∨ (∃ v off, l = .byte v none off)

/-- Helper: reconstruct a `Nat < 2 ^ (8 * n)` uniquely from its `n` little-endian bytes. -/
theorem eq_of_bits_eight {n u v : ℕ} (hu : u < 2 ^ (8 * n)) (hv : v < 2 ^ (8 * n))
    (hb : ∀ j < n, bits u (8 * j) 8 = bits v (8 * j) 8) : u = v := by
  induction n generalizing u v with
  | zero =>
    simp only [Nat.mul_zero, pow_zero] at hu hv; omega
  | succ n ih =>
    have h0 := hb 0 (Nat.zero_lt_succ n)
    simp only [Nat.mul_zero, bits, pow_zero, Nat.div_one] at h0
    have hlo : u % 256 = v % 256 := h0
    have hu' : u / 256 < 2 ^ (8 * n) := by
      have : 2 ^ (8 * (n + 1)) = 256 * 2 ^ (8 * n) := by
        rw [show 8 * (n + 1) = 8 + 8 * n by omega, pow_add]; norm_num
      omega
    have hv' : v / 256 < 2 ^ (8 * n) := by
      have : 2 ^ (8 * (n + 1)) = 256 * 2 ^ (8 * n) := by
        rw [show 8 * (n + 1) = 8 + 8 * n by omega, pow_add]; norm_num
      omega
    have hhi : u / 256 = v / 256 := by
      apply ih hu' hv'
      intro j hj
      have hjb := hb (j + 1) (Nat.succ_lt_succ hj)
      unfold bits at hjb ⊢
      rw [show 8 * (j + 1) = 8 + 8 * j by omega, pow_add, ← Nat.div_div_eq_div_mul,
        ← Nat.div_div_eq_div_mul] at hjb
      exact hjb
    omega

/-- Sequential memory. -/
abbrev Mem := Loc → Val

/-- Memory after a weak write of `v` to the bytes `ls`. -/
def upd (m : Mem) (ls : List Loc) (v : ℕ) : Mem := fun l =>
  if l ∈ ls then .num (bits v (8 * ls.idxOf l) 8) else m l

/-- One record of the thread, run on sequential memory. -/
inductive Act (numOut : ℕ) (m : Mem) : StepOut Loc → Mem → Prop
  | pure : Act numOut m recPure m
  | exit : Act numOut m recExit m
  | read (ls v) (hord : ∀ l ∈ ls, Ordinary l) (hv : v < 2 ^ (8 * ls.length))
      (hm : ∀ (j : ℕ) l, ls[j]? = some l → m l = .num (bits v (8 * j) 8)) : Act numOut m (recRead ls v) m
  | write (ls v) (hnd : ls.Nodup)
      (hw : ∀ l ∈ ls, ∃ k off, l = .heap k off ∧ isWritableAllocIdx numOut k = true) :
      Act numOut m (recWrite ls v) (upd m ls v)

/-- `r` is the only step from `s`, up to the value a load returns. -/
def Only (e : Env Reg Loc) (s : TState Reg) (rec : StepOut Loc) (s1 : TState Reg) : Prop :=
  ∀ r s', Valid e s r s' →
    match rec with
    | ⟨[[.acc ⟨ls, .read .weak .ret (.num v)⟩]], []⟩ =>
      ∃ rv : Val, r = ⟨[[.acc ⟨ls, .read .weak .ret rv⟩]], []⟩ ∧ (rv = .num v → s' = s1)
    | rec => r = rec ∧ s' = s1

/-- A single-thread run on sequential memory, with its final status word and outputs. -/
structure MemSpec {T : Type} [Subsingleton T] [Inhabited T]
    (P : Prog T Nat Nat Loc Reg) (numOut : ℕ)
    (outSizes : Fin numOut → ℕ) (status : UInt32) (outViews : Fin numOut → ByteArray) where
  tr : Trace
  st : ℕ → TState Reg
  mm : ℕ → Mem
  st_zero : st 0 = (P.env default).start
  mm_zero : mm 0 = P.init
  step_valid : ∀ i (hi : i < tr.length), Valid (P.env default) (st i) (tr[i]'hi) (st (i + 1))
  step_det : ∀ i (hi : i < tr.length), Only (P.env default) (st i) (tr[i]'hi) (st (i + 1))
  act : ∀ i (hi : i < tr.length), Act numOut (mm i) (tr[i]'hi) (mm (i + 1))
  end_exited : Exited (P.env default) (st tr.length)
  end_no_step : ∀ r s', ¬ Valid (P.env default) (st tr.length) r s'
  no_blocks_any : ∀ s r s', Valid (P.env default) s r s' →
    r.unit = [] ∧ ∀ b ∈ r.own, ∀ o ∈ b, (match o with
      | .acc a => a.op.blocks = false
      | _ => True)
  status_ok : ∀ k : Fin 4, mm tr.length (.heap 5 k.val) =
    .num ((status >>> UInt32.ofNat (8 * k.val)) &&& 0xFF).toUInt8.toNat
  out_ok : ∀ j : Fin numOut, ∃ hsz : (outViews j).size = outSizes j,
    ∀ off (hoff : off < outSizes j), mm tr.length (.heap (6 + j.val) off) =
      .num ((outViews j).data[off]'(by change (outViews j).data.size = outSizes j at hsz; omega)).toNat
  init_ok : ∀ l, (P.init l).owed = false ∧ (Ordinary l → (P.init l).obj = false)
  space_ok : ∀ l, Ordinary l → P.space l ≠ .shared ∧ P.space l ≠ .tmem

section Memory

variable {T E : Type} [Subsingleton T] [Inhabited T]
  {P : Prog T Nat Nat Loc Reg} {numOut : ℕ}
  {outSizes : Fin numOut → ℕ} {status : UInt32} {outViews : Fin numOut → ByteArray}

namespace MemSpec

theorem recs (S : MemSpec P numOut outSizes status outViews) (i : ℕ) (rec : StepOut Loc)
    (h : S.tr[i]? = some rec) :
    rec = recPure ∨ rec = recExit ∨
    (∃ ls v, rec = recRead ls v ∧ (∀ l ∈ ls, Ordinary l) ∧ v < 2 ^ (8 * ls.length) ∧
      ∀ (j : ℕ) l, ls[j]? = some l → S.mm i l = .num (bits v (8 * j) 8)) ∨
    (∃ ls v, rec = recWrite ls v ∧ ls.Nodup ∧
      ∀ l ∈ ls, ∃ k off, l = .heap k off ∧ isWritableAllocIdx numOut k = true) := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  have ha := S.act i hi
  generalize S.tr[i] = rec at ha ⊢
  generalize S.mm (i + 1) = m' at ha
  cases ha with
  | pure => exact .inl rfl
  | exit => exact .inr (.inl rfl)
  | read ls v h1 h2 h3 => exact .inr (.inr (.inl ⟨ls, v, rfl, h1, h2, h3⟩))
  | write ls v h1 h2 => exact .inr (.inr (.inr ⟨ls, v, rfl, h1, h2⟩))

/-- Where the byte at `l` comes from before step `i`: the initial memory or the last write. -/
theorem src (S : MemSpec P numOut outSizes status outViews) (l : Loc) : ∀ i ≤ S.tr.length,
    (S.mm i l = P.init l ∧ ∀ j < i, ∀ ls v, S.tr[j]? = some (recWrite ls v) → l ∉ ls) ∨
    ∃ j < i, ∃ ls v idx, S.tr[j]? = some (recWrite ls v) ∧ ls[idx]? = some l ∧ ls.Nodup ∧
      S.mm i l = .num (bits v (8 * idx) 8) ∧
      ∀ j', j < j' → j' < i → ∀ ls' v', S.tr[j']? = some (recWrite ls' v') → l ∉ ls' := by
  intro i
  induction i with
  | zero => intro _; exact .inl ⟨congrFun S.mm_zero l, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ i ih =>
    intro hi
    have hlt : i < S.tr.length := hi
    have htr : S.tr[i]? = some S.tr[i] := List.getElem?_eq_getElem hlt
    have ha := S.act i hlt
    -- a step that does not write `l` keeps its source
    have keep : S.mm (i + 1) l = S.mm i l → (∀ ls v, S.tr[i]? = some (recWrite ls v) → l ∉ ls) →
        (S.mm (i + 1) l = P.init l ∧ ∀ j < i + 1, ∀ ls v, S.tr[j]? = some (recWrite ls v) → l ∉ ls) ∨
        ∃ j < i + 1, ∃ ls v idx, S.tr[j]? = some (recWrite ls v) ∧ ls[idx]? = some l ∧ ls.Nodup ∧
          S.mm (i + 1) l = .num (bits v (8 * idx) 8) ∧
          ∀ j', j < j' → j' < i + 1 → ∀ ls' v', S.tr[j']? = some (recWrite ls' v') → l ∉ ls' := by
      intro hm hn
      rcases ih (Nat.le_of_lt hlt) with ⟨h1, h2⟩ | ⟨j, hj, ls, v, idx, h1, h2, h3, h4, h5⟩
      · refine .inl ⟨hm.trans h1, fun j hj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
        · exact h2 j h
        · exact hn
      · refine .inr ⟨j, by omega, ls, v, idx, h1, h2, h3, hm.trans h4, fun j' hj' hj2 => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj2 with h | rfl
        · exact h5 j' hj' h
        · exact hn
    generalize hrec : S.tr[i] = rec at ha htr
    generalize hm' : S.mm (i + 1) = m' at ha
    cases ha with
    | pure => exact hm' ▸ keep (by rw [hm']) (fun ls v h => by rw [htr] at h; cases h)
    | exit => exact hm' ▸ keep (by rw [hm']) (fun ls v h => by rw [htr] at h; cases h)
    | read ls v h1 h2 h3 => exact hm' ▸ keep (by rw [hm']) (fun ls v h => by rw [htr] at h; cases h)
    | write ls v hnd hw =>
      by_cases hl : l ∈ ls
      · refine .inr ⟨i, Nat.lt_succ_self i, ls, v, ls.idxOf l, htr, List.getElem?_idxOf hl, hnd, ?_, fun j' h1 h2 => by omega⟩
        simp [upd, hl]
      · have := keep (by rw [hm']; simp [upd, hl]) (fun ls' v' h => by rw [htr] at h; cases h; exact hl)
        rwa [hm'] at this


/-! ### Facts about one execution -/

section Exec

variable {issued : T → Trace} {G : Exec (ids T Nat Nat Loc) E}

omit [Subsingleton T] in
/-- An own event of the thread at step `i`. -/
theorem cause_of_lt (ex : P.Executes issued G) {a b : E} {i j k k' : ℕ} {x y}
    (ha : G.ev a = .own default (default, i) k (.acc x)) (hb : G.ev b = .own default (default, j) k' (.acc y))
    (hlt : i < j) : G.Cause a b := by
  obtain ⟨_, _, _, _, hro, _⟩ := ex
  have hpo : G.po a b := ⟨default, (default, i), (default, j), k, k', _, _, ha, hb, .inl (by rw [hro]; exact ⟨rfl, hlt⟩)⟩
  have hcpo : G.CausalPo a b := ⟨hpo, .inl (by simp [tcgen05, ha, hb])⟩
  have hbc : G.BaseCause a b := ⟨a, b, .refl, .refl, .single (.single (.inl hcpo))⟩
  have hne : a ≠ b := by
    rintro rfl; rw [ha] at hb; injection hb with _ hr _ _; injection hr with _ hk; omega
  exact .inl ⟨hne, .inl ⟨hbc, by simp [proxy, ha, hb], .inl (by simp [proxy, ha])⟩⟩

/-- The record of an own event. -/
theorem record_at (ex : P.Executes issued G) {e : E} {t : T} {r : T × ℕ} {k : ℕ} {o : Ev Loc}
    (h : G.ev e = .own t r k o) : t = default ∧ r = (default, r.2) ∧
      ∃ (rec : StepOut Loc) (blk : List (Ev Loc)) (j : ℕ), (issued default)[r.2]? = some rec ∧ rec.own[k]? = some blk ∧ blk[j]? = some o := by
  obtain rfl : t = default := Subsingleton.elim _ _
  exact ⟨rfl, PtxSym.record_at ex h⟩

/-- No async units: every event is an initial value or the thread's own. -/
theorem own_or_init (ex : P.Executes issued G)
    (hu : ∀ (j : ℕ) (r : StepOut Loc), (issued default)[j]? = some r → r.unit = []) (e : E) :
    (∃ l, G.ev e = .init l (P.init l)) ∨ ∃ i k o, G.ev e = .own default (default, i) k o := by
  rcases PtxSym.own_or_init ex (fun t => Subsingleton.elim default t ▸ hu) e with h | ⟨t,i,k,o,h⟩
  · exact .inl h
  · obtain rfl : t = default := Subsingleton.elim _ _
    exact .inr ⟨i,k,o,h⟩

/-- A write by the thread before step `k`, where the run agrees with `S.tr`. -/
theorem write_at (S : MemSpec P numOut outSizes status outViews) (ex : P.Executes issued G) {k : ℕ}
    (hpre : ∀ i < k, (issued default)[i]? = S.tr[i]?) {w : E} {i m : ℕ} {o : Ev Loc}
    (hw : G.ev w = .own default (default, i) m o) (hwr : G.Writes w) (hik : i < k) :
    ∃ ls v, G.ev w = .own default (default, i) 0 (.acc ⟨ls, .write .weak v⟩) ∧
      S.tr[i]? = some (recWrite ls v) ∧ ls.Nodup ∧
      ∀ l ∈ ls, ∃ k off, l = .heap k off ∧ isWritableAllocIdx numOut k = true := by
  obtain ⟨_, _, rec, blk, j, hrec, hblk, ho⟩ := record_at ex hw
  have htr : S.tr[i]? = some rec := (hpre i hik).symm.trans hrec
  rcases S.recs i rec htr with rfl | rfl | ⟨ls, v, rfl, _⟩ | ⟨ls, v, rfl, hnd, hok⟩
  · simp [recPure] at hblk
  · cases m <;> simp [recExit] at hblk
    subst hblk; cases j <;> simp at ho; subst ho; simp [Writes, acc?, hw] at hwr
  · cases m <;> simp [recRead] at hblk
    subst hblk; cases j <;> simp at ho; subst ho; simp [Writes, acc?, hw, Op.mapR, Op.writes] at hwr
  · cases m <;> simp [recWrite] at hblk
    subst hblk; cases j <;> simp at ho; subst ho
    exact ⟨ls, v, hw, htr, hnd, hok⟩

/-- Every load of an admitted execution reads the sequential memory. -/
theorem read_val (S : MemSpec P numOut outSizes status outViews) (ex : P.Executes issued G) (adm : G.Admitted)
    (hu : ∀ (j : ℕ) (r : StepOut Loc), (issued default)[j]? = some r → r.unit = [])
    {k : ℕ} (hk : k ≤ S.tr.length) (hpre : ∀ i < k, (issued default)[i]? = S.tr[i]?)
    {er : E} {ls : List Loc} {rv : Val} {l : Loc} {w : E} {b : ℕ}
    (hrec : (issued default)[k]? = some ⟨[[.acc ⟨ls, .read .weak .ret rv⟩]], []⟩)
    (her : G.ev er = .own default (default, k) 0 (.acc ⟨ls, .read .weak .ret rv⟩))
    (hrf : G.rf w l er) (hb : S.mm k l = .num b) (hlt : b < 256) :
    (∃ n, G.wv w = .num n) ∧ ∃ idx, (G.fp w)[idx]? = some l ∧ (G.wv w).part 8 idx = some b := by
  obtain ⟨hwr, _, hin, hinr⟩ := adm.wf.rf_wf w l er hrf
  have hnc : ∀ {e : E} {i k ls v}, G.ev e = .own default (default, i) k (.acc ⟨ls, .write .weak v⟩) → ¬ G.IsNc e := by
    rintro e i k ls v h ⟨_, _, _, _, _, h'⟩; rw [h] at h'; cases h'
  have hncr : ¬ G.IsNc er := by rintro ⟨_, _, _, _, _, h'⟩; rw [her] at h'; cases h'
  -- no write to `l` lies between the source and the load
  have hfr : ∀ {w2 j ls1 v1}, G.ev w2 = .own default (default, j) 0 (.acc ⟨ls1, .write .weak v1⟩) → l ∈ ls1 →
      j < k → ¬ G.co w w2 := by
    intro w2 j ls1 v1 h2 hl hj hco
    refine adm.cohCause er w2 hncr (hnc h2) (.inr (.inr ⟨w, l, hrf, by simpa [In, fp, h2, Ev.fp] using hl, ?_, hco⟩))
      (cause_of_lt ex h2 her hj)
    rintro rfl; rw [her] at h2; cases h2
  have wr2 : ∀ {w2 j ls1 v1}, G.ev w2 = .own default (default, j) 0 (.acc ⟨ls1, .write .weak v1⟩) → G.Writes w2 := by
    intro w2 j ls1 v1 h2; simp [Writes, acc?, h2, Op.mapR, Op.writes]
  rcases own_or_init ex hu w with ⟨u, hw⟩ | ⟨i, m, o, hw⟩
  · obtain rfl : l = u := by simpa [In, fp, hw] using hin
    rcases S.src l k hk with ⟨hm, _⟩ | ⟨j, hj, ls1, v1, idx, htr, hidx, _, _, _⟩
    · have hi : P.init l = .num b := hm.symm.trans hb
      refine ⟨⟨b, by simp [wv, hw, hi]⟩, 0, by simp [fp, hw], ?_⟩
      simp [wv, hw, hi, Val.part, bits, Nat.mod_eq_of_lt hlt]
    · obtain ⟨w2, h2⟩ := event_at ex ((hpre j hj).trans htr)
      have hl := List.mem_of_getElem? hidx
      refine absurd (adm.wf.co_init w w2 ⟨_, _, hw⟩ (wr2 h2)
        ⟨l, hin, by simpa [In, fp, h2, Ev.fp] using hl⟩ ?_) (hfr h2 hl hj)
      rintro rfl; rw [hw] at h2; cases h2
  · have hik : i < k := by
      rcases Nat.lt_trichotomy i k with h | rfl | h
      · exact h
      · exfalso
        obtain ⟨_, _, rec, blk, j, h1, h2, h3⟩ := record_at ex hw
        rw [hrec] at h1; cases h1
        cases m <;> simp at h2
        subst h2; cases j <;> simp at h3; subst h3
        simp [Writes, acc?, hw, Op.mapR, Op.writes] at hwr
      · exfalso
        cases o with
        | acc x =>
          have hncw : ¬ G.IsNc w := by
            rintro ⟨_, _, _, _, _, h'⟩; simp [Writes, acc?, h', Op.mapR, Op.writes] at hwr
          exact adm.cohCause w er hncw hncr (.inl ⟨l, hrf⟩) (cause_of_lt ex her hw h)
        | _ => simp [Writes, acc?, hw] at hwr
    obtain ⟨ls0, v0, hw0, htr0, hnd0, _⟩ := write_at S ex hpre hw hwr hik
    have hl0 : l ∈ ls0 := by simpa [In, fp, hw0, Ev.fp] using hin
    rcases S.src l k hk with ⟨_, hno⟩ | ⟨j, hj, ls1, v1, idx, htr, hidx, _, hm, hlast⟩
    · exact absurd hl0 (hno i hik ls0 v0 htr0)
    · have hl1 := List.mem_of_getElem? hidx
      have hij : i = j := by
        rcases Nat.lt_trichotomy i j with h | h | h
        · exfalso
          obtain ⟨w2, h2⟩ := event_at ex ((hpre j hj).trans htr)
          have hov : G.In w2 l := by simpa [In, fp, h2, Ev.fp] using hl1
          have hne : w ≠ w2 := by
            rintro rfl; rw [hw0] at h2; injection h2 with _ hr _ _; injection hr with _ hr; omega
          rcases adm.wf.co_total w w2 hwr (wr2 h2) ⟨l, hin, hov⟩ hne with hco | hco
          · exact hfr h2 hl1 hj hco
          · exact adm.cohCause w2 w (hnc h2) (hnc hw0) (.inr (.inl hco)) (cause_of_lt ex hw0 h2 h)
        · exact h
        · exact absurd hl0 (hlast i h hik ls0 v0 htr0)
      subst hij
      rw [htr] at htr0; cases htr0
      refine ⟨⟨v0, by simp [wv, acc?, hw0, Op.mapR]⟩, idx, by simpa [fp, hw0, Ev.fp] using hidx, ?_⟩
      rw [hm] at hb; injection hb with hb
      simp [wv, acc?, hw0, Op.mapR, Val.part, hb]


end Exec

private theorem run_append_singleton {e : Env Reg Loc} {s0 s1 s2 : TState Reg} {rs : Trace}
    {r : StepOut Loc} (hr : Run e s0 rs s1) (hstep : Valid e s1 r s2) :
    Run e s0 (rs ++ [r]) s2 := by
  induction rs generalizing s0 with
  | nil =>
    cases hr
    exact ⟨s2, hstep, rfl⟩
  | cons a as ih =>
    obtain ⟨z, hz, hrest⟩ := hr
    exact ⟨z, hz, ih hrest⟩

private theorem space_bits {s : Space} (h : s ≠ .tmem) : s.bits = 8 := by
  cases s <;> first | rfl | exact absurd rfl h

private theorem sum_eight {α : Type} (ls : List α) (f : α → ℕ)
    (hf : ∀ x ∈ ls, f x = 8) : (ls.map f).sum = 8 * ls.length := by
  induction ls with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [hf x List.mem_cons_self, ih (fun y hy => hf y (List.mem_cons_of_mem x hy))]
    omega

theorem bits_lt (v j : ℕ) : bits v j 8 < 256 := Nat.mod_lt _ (by decide)

/-- Every run of the thread, in every admitted execution, is a prefix of the sequential run. -/
theorem prefix_of_admitted (S : MemSpec P numOut outSizes status outViews)
    {rs : Trace} {sEnd : TState Reg} {issued : T → Trace} {G : Exec (ids T Nat Nat Loc) E}
    (hrun : Run (P.env default) (P.env default).start rs sEnd)
    (hpre_iss : rs <+: issued default)
    (hu : ∀ (j : ℕ) (r : StepOut Loc), (issued default)[j]? = some r → r.unit = [])
    (ex : P.Executes issued G) (adm : G.Admitted) :
    rs <+: S.tr ∧ sEnd = S.st rs.length := by
  have hsp : G.space = P.space := by obtain ⟨_, _, _, _, _, _, _, h, _⟩ := ex; exact h
  have hInd : ∀ k ≤ rs.length, ∃ sk,
      Run (P.env default) (P.env default).start (rs.take k) sk ∧
      Run (P.env default) sk (rs.drop k) sEnd ∧
      k ≤ S.tr.length ∧ rs.take k = S.tr.take k ∧ sk = S.st k := by
    intro k hk
    induction k with
    | zero => exact ⟨(P.env default).start, rfl, hrun, Nat.zero_le _, rfl, S.st_zero.symm⟩
    | succ k ih =>
      obtain ⟨sk, htake, hdrop, hkle, hteq, rfl⟩ := ih (Nat.le_of_succ_le hk)
      have hdrop_eq : rs.drop k = (rs[k]'(by omega)) :: rs.drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by omega)]
      rw [hdrop_eq] at hdrop
      obtain ⟨sk1, hstep, hdrop1⟩ := hdrop
      have hklt : k < S.tr.length := by
        by_contra hge
        obtain rfl : k = S.tr.length := by omega
        exact S.end_no_step _ _ hstep
      have hiss : ∀ i < rs.length, (issued default)[i]? = rs[i]? := by
        intro i hi
        obtain ⟨tail, heq⟩ := hpre_iss
        rw [← heq, List.getElem?_append_left hi]
      have hpre : ∀ i < k, (issued default)[i]? = S.tr[i]? := by
        intro i hi
        rw [hiss i (by omega)]
        have htk : (rs.take k)[i]? = (S.tr.take k)[i]? := congrArg (·[i]?) hteq
        rwa [List.getElem?_take_of_lt hi, List.getElem?_take_of_lt hi] at htk
      have hdet := S.step_det k hklt (rs[k]'(by omega)) sk1 hstep
      have hrec_eq : rs[k]'(by omega) = S.tr[k]'hklt ∧ sk1 = S.st (k + 1) := by
        have htri : S.tr[k]? = some (S.tr[k]'hklt) := List.getElem?_eq_getElem hklt
        rcases S.recs k (S.tr[k]'hklt) htri with h | h | ⟨ls, v, h, hord, hv, hm⟩ | ⟨ls, v, h, _, _⟩
        · rw [h] at hdet; exact ⟨hdet.1.trans h.symm, hdet.2⟩
        · rw [h] at hdet; exact ⟨hdet.1.trans h.symm, hdet.2⟩
        · rw [h] at hdet
          obtain ⟨rv, hrk, hst_eq⟩ := hdet
          have hiss_k : (issued default)[k]? = some ⟨[[.acc ⟨ls, .read .weak .ret rv⟩]], []⟩ := by
            rw [hiss k (by omega), List.getElem?_eq_getElem (by omega), hrk]
          obtain ⟨er, her⟩ := event_at ex hiss_k
          have her_rd : G.Reads er := by simp [Reads, acc?, her, Op.mapR, Op.reads]
          have her_fp : G.fp er = ls := by simp [fp, her, Ev.fp]
          have her_rv : G.rv er = rv := by simp [Exec.rv, acc?, her, Op.mapR, Op.rv?]
          have hrd : ∀ (j : ℕ) l w, ls[j]? = some l → G.rf w l er →
              (∃ n, G.wv w = .num n) ∧ ∃ idx, (G.fp w)[idx]? = some l ∧
                (G.wv w).part 8 idx = some (bits v (8 * j) 8) := fun j l w hj hrf =>
            read_val S ex adm hu (Nat.le_of_lt hklt) hpre hiss_k her hrf (hm j l hj) (bits_lt _ _)
          have hrv_wf := adm.wf.rv_wf er her_rd
          rw [her_fp, her_rv] at hrv_wf
          rcases hrv_wf with ⟨hobj, w, l, hrf, hwv⟩ | ⟨⟨v', hrv_eq, hv'lt_sum⟩, hparts⟩
          · exfalso
            have hl_mem : l ∈ ls := by
              have := (adm.wf.rf_wf w l er hrf).2.2.2; simpa [In, her_fp] using this
            obtain ⟨j, hjl, hj⟩ := List.getElem_of_mem hl_mem
            obtain ⟨⟨n, hn⟩, _⟩ := hrd j l w (by rw [List.getElem?_eq_getElem hjl, hj]) hrf
            rw [hwv, hn] at hobj; cases hobj
          · subst hrv_eq
            have hsum8 : (ls.map fun l => (G.space l).bits).sum = 8 * ls.length :=
              sum_eight ls _ (fun l hl => by rw [hsp]; exact space_bits (S.space_ok l (hord l hl)).2)
            have hv_eq : v' = v := by
              apply eq_of_bits_eight (hsum8 ▸ hv'lt_sum) hv
              intro j hj
              have hlsj : ls[j]? = some (ls[j]'hj) := List.getElem?_eq_getElem hj
              have hl_mem : ls[j] ∈ ls := List.getElem_mem hj
              obtain ⟨w, hrf⟩ := adm.wf.rf_total er ls[j] her_rd (by simp [In, her_fp])
              obtain ⟨_, idx, hidx, hpart⟩ := hrd j _ w hlsj hrf
              have hb8 : (G.space ls[j]).bits = 8 := by rw [hsp]; exact space_bits (S.space_ok _ (hord _ hl_mem)).2
              have := (hparts w _ hrf).2 j idx (bits v (8 * j) 8) hlsj hidx (by rw [hb8]; exact hpart)
              simpa only [hb8, Val.part, Option.some.injEq] using this
            subst hv_eq
            exact ⟨hrk.trans h.symm, hst_eq rfl⟩
        · rw [h] at hdet; exact ⟨hdet.1.trans h.symm, hdet.2⟩
      have htake1 : rs.take (k + 1) = rs.take k ++ [rs[k]'(by omega)] := List.take_succ_eq_append_getElem (by omega)
      have htr1 : S.tr.take (k + 1) = S.tr.take k ++ [S.tr[k]'hklt] := List.take_succ_eq_append_getElem hklt
      exact ⟨sk1, htake1 ▸ run_append_singleton htake hstep, hdrop1, by omega,
        by rw [htake1, htr1, hteq, hrec_eq.1], hrec_eq.2⟩
  obtain ⟨sk, _, hdrop, hlen, hteq, rfl⟩ := hInd rs.length le_rfl
  rw [List.take_length] at hteq
  rw [List.drop_length] at hdrop
  cases hdrop
  exact ⟨⟨S.tr.drop rs.length, by rw [hteq, List.length_take, Nat.min_eq_left hlen, List.take_append_drop]⟩, rfl⟩

private theorem no_units_of_runBy {R : TState Reg → StepOut Loc → TState Reg → Prop}
    (hR : ∀ a (r : StepOut Loc) b, R a r b → r.unit = [])
    {s0 s1 : TState Reg} {rs : Trace} (hr : RunBy R s0 rs s1) :
    ∀ (j : ℕ) (r : StepOut Loc), rs[j]? = some r → r.unit = [] := by
  induction rs generalizing s0 with
  | nil => intro j r h; cases h
  | cons a as ih =>
    obtain ⟨z, hstep, hrest⟩ := hr
    intro j r h
    cases j with
    | zero => simp at h; subst h; exact hR _ _ _ hstep
    | succ j => exact ih hrest j r h

private theorem no_blocks_of_run {S : MemSpec P numOut outSizes status outViews}
    {s0 s1 : TState Reg} {rs : Trace} (hr : Run (P.env default) s0 rs s1) :
    ∀ (j : ℕ) (r : StepOut Loc), rs[j]? = some r →
      r.unit = [] ∧ ∀ b ∈ r.own, ∀ o ∈ b, (match o with | .acc a => a.op.blocks = false | _ => True) := by
  induction rs generalizing s0 with
  | nil => intro j r h; cases h
  | cons a as ih =>
    obtain ⟨z, hstep, hrest⟩ := hr
    intro j r h
    cases j with
    | zero => simp at h; subst h; exact S.no_blocks_any _ _ _ hstep
    | succ j => exact ih hrest j r h

/-- The events of an execution of a prefix of `S.tr`. -/
def Kind (S : MemSpec P numOut outSizes status outViews) (G : Exec (ids T Nat Nat Loc) E) (a : E) : Prop :=
  (∃ l, G.ev a = .init l (P.init l)) ∨
  (∃ i, G.ev a = .own default (default, i) 0 .exit) ∨
  (∃ i ls v, G.ev a = .own default (default, i) 0 (.acc ⟨ls, .read .weak .ret (.num v)⟩) ∧
    S.tr[i]? = some (recRead ls v) ∧ (∀ l ∈ ls, Ordinary l) ∧ v < 2 ^ (8 * ls.length) ∧
      ∀ (j : ℕ) l, ls[j]? = some l → S.mm i l = .num (bits v (8 * j) 8)) ∨
  (∃ i ls v, G.ev a = .own default (default, i) 0 (.acc ⟨ls, .write .weak v⟩) ∧
    S.tr[i]? = some (recWrite ls v) ∧ ls.Nodup ∧
    ∀ l ∈ ls, ∃ k off, l = .heap k off ∧ isWritableAllocIdx numOut k = true)

section Whole

variable {rs : T → Trace} {G : Exec (ids T Nat Nat Loc) E}

private theorem units_nil (S : MemSpec P numOut outSizes status outViews) (hpre : rs default <+: S.tr) :
    ∀ (j : ℕ) (r : StepOut Loc), (rs default)[j]? = some r → r.unit = [] := by
  intro j r h
  have h' : S.tr[j]? = some r := by
    obtain ⟨tail, eq⟩ := hpre
    rw [← eq, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h
  rcases S.recs j r h' with rfl | rfl | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> rfl

private theorem agree {S : MemSpec P numOut outSizes status outViews} (hpre : rs default <+: S.tr)
    {i : ℕ} (hi : i < (rs default).length) : (rs default)[i]? = S.tr[i]? := by
  obtain ⟨tail, eq⟩ := hpre
  rw [← eq, List.getElem?_append_left hi]

theorem kind (S : MemSpec P numOut outSizes status outViews)
    (ex : P.Executes rs G) (hpre : rs default <+: S.tr) (a : E) : Kind S G a := by
  rcases own_or_init ex (units_nil S hpre) a with ⟨l, h⟩ | ⟨i, m, o, h⟩
  · exact .inl ⟨l, h⟩
  · obtain ⟨_, _, rec, blk, j, hrec, hblk, ho⟩ := record_at ex h
    have htr : S.tr[i]? = some rec := (agree hpre (List.getElem?_eq_some_iff.mp hrec).1).symm.trans hrec
    rcases S.recs i rec htr with rfl | rfl | ⟨ls, v, rfl, hok⟩ | ⟨ls, v, rfl, hok⟩
    · simp [recPure] at hblk
    · cases m <;> simp [recExit] at hblk
      subst hblk; cases j <;> simp at ho; subst ho; exact .inr (.inl ⟨i, h⟩)
    · cases m <;> simp [recRead] at hblk
      subst hblk; cases j <;> simp at ho; subst ho; exact .inr (.inr (.inl ⟨i, ls, v, h, htr, hok⟩))
    · cases m <;> simp [recWrite] at hblk
      subst hblk; cases j <;> simp at ho; subst ho; exact .inr (.inr (.inr ⟨i, ls, v, h, htr, hok⟩))

theorem write_of_kind {S : MemSpec P numOut outSizes status outViews}
    (kind : ∀ a, Kind S G a) {a : E} (wr : G.Writes a) :
    (∃ l, G.ev a = .init l (P.init l)) ∨
    (∃ i ls v, G.ev a = .own default (default, i) 0 (.acc ⟨ls, .write .weak v⟩) ∧
      S.tr[i]? = some (recWrite ls v) ∧ ls.Nodup ∧
      ∀ l ∈ ls, ∃ k off, l = .heap k off ∧ isWritableAllocIdx numOut k = true) := by
  rcases kind a with h | ⟨i, h⟩ | ⟨i, ls, v, h, _, _⟩ | h
  · exact .inl h
  · simp [Writes, h, acc?] at wr
  · simp [Writes, h, acc?, Op.mapR, Op.writes] at wr
  · exact .inr h

/-- Every admitted execution of a prefix of `S.tr` is fault-free and preserves read-only allocations. -/
theorem no_faults (S : MemSpec P numOut outSizes status outViews)
    (ex : P.Executes rs G) (adm : G.Admitted) (hpre : rs default <+: S.tr) :
    ¬ G.Wrong ∧ ¬ G.Faulty ∧ PreservesReadOnly numOut G := by
  have kind := kind S ex hpre
  have hsp : G.space = P.space := by obtain ⟨_, _, _, _, _, _, _, h, _⟩ := ex; exact h
  have hspace : ∀ l, Ordinary l → G.space l ≠ .shared ∧ G.space l ≠ .tmem := fun l hl => by
    rw [hsp]; exact S.space_ok l hl
  have hissue : ∀ a, G.issueOf a = none := fun a => by
    rcases kind a with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;>
      simp [issueOf, h]
  have hro : PreservesReadOnly numOut G := by
    intro w l hwr hni hIn
    rcases write_of_kind kind hwr with ⟨u, hu⟩ | ⟨i, ls, v, hw, _, _, hok⟩
    · exact (hni ⟨u, P.init u, hu⟩).elim
    · obtain ⟨k, off, rfl, hk⟩ := hok l (by simpa [In, fp, hw, Ev.fp] using hIn)
      exact hk
  have hwrong : ¬ G.Wrong := by
    rintro (race | ⟨a, _, w, l, rf, eq⟩ | ⟨a, mb, _⟩ | invalid | ⟨a, _, nc, _⟩ | ⟨i, w, _, _, _, hi, _⟩)
    · obtain ⟨l, a, b, wa, _, na, nb, la, lb, _, hatom, hab, hba⟩ := race
      rcases write_of_kind kind wa with ⟨u, hu⟩ | ⟨i₁, ls₁, v₁, ha, htr₁, _⟩
      · exact na ⟨u, P.init u, hu⟩
      have key : ∀ {i₂ : ℕ} {x}, G.ev b = .own default (default, i₂) 0 (.acc x) → i₁ = i₂ := by
        intro i₂ x hb
        rcases Nat.lt_trichotomy i₁ i₂ with h | h | h
        · exact (hab (cause_of_lt ex ha hb h)).elim
        · exact h
        · exact (hba (cause_of_lt ex hb ha h)).elim
      rcases kind b with ⟨u, hu⟩ | ⟨i₂, hb⟩ | ⟨i₂, ls₂, v₂, hb, htr₂, _⟩ | ⟨i₂, ls₂, v₂, hb, htr₂, _⟩
      · exact nb ⟨u, P.init u, hu⟩
      · simp [In, fp, hb, Ev.fp] at lb
      · obtain rfl := key hb
        rw [htr₁] at htr₂; cases htr₂
      · obtain rfl := key hb
        rw [htr₁] at htr₂; cases htr₂
        exact hatom (.inl ⟨.inl ⟨default, (default, i₁), 0, _, (default, i₁), 0, _, ha, hb⟩,
          by simp [proxy, ha, hb], fun _ _ => by simp [SameFp, In, fp, ha, hb]⟩)
    · obtain ⟨wr, rd, mem, ma⟩ := adm.wf.rf_wf w l a rf
      rcases kind a with ⟨_, ha⟩ | ⟨_, ha⟩ | ⟨i, ls, v, ha, htr, _, _, hm⟩ | ⟨_, _, _, ha, _⟩ <;>
        simp [Reads, acc?, ha, Op.mapR, Op.reads] at rd
      obtain ⟨_, _, rec, _, _, hrec, _⟩ := record_at ex ha
      have hlt := (List.getElem?_eq_some_iff.mp hrec).1
      have hrec' := (agree hpre hlt).trans htr
      have hl : l ∈ ls := by simpa [In, fp, ha, Ev.fp] using ma
      obtain ⟨j, hjl, hj⟩ := List.getElem_of_mem hl
      obtain ⟨⟨n, hn⟩, _⟩ := read_val S ex adm (units_nil S hpre)
        (Nat.le_of_lt (List.getElem?_eq_some_iff.mp htr).1) (fun i' hi' => agree hpre (by omega)) hrec' ha rf
        (hm j l (by rw [List.getElem?_eq_getElem hjl, hj])) (bits_lt _ _)
      rw [hn] at eq; cases eq
    · rcases kind a with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;>
        simp [mbUpdate, upd?, acc?, h, Op.mapR] at mb
    · rcases invalid with ⟨a, u, hu, _⟩ | ⟨a, b, co, _, obj, _⟩ | ⟨a, _, strong', _⟩
      · rcases kind a with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;>
          simp [acc?, h, Op.mapR] at hu <;> subst u <;> contradiction
      · obtain ⟨wa, wb, l, la, lb⟩ := adm.wf.co_wf _ _ co
        rcases write_of_kind kind wa with ⟨u, ha⟩ | ⟨_, _, _, ha, _⟩
        · simp [In, fp, ha] at la; subst u
          rcases write_of_kind kind wb with ⟨u, hb⟩ | ⟨_, ls₂, _, hb, _, _, hok₂⟩
          · exact adm.wf.co_irrefl a (adm.wf.co_trans _ _ _ co
              (adm.wf.co_init b a ⟨_, _, hb⟩ wa ⟨l, lb, by simp [In, fp, ha]⟩
                (by rintro rfl; exact adm.wf.co_irrefl _ co))
              ⟨l, by simp [In, fp, ha], by simp [In, fp, ha]⟩)
          · obtain ⟨k, off, rfl, _⟩ := hok₂ l (by simpa [In, fp, hb, Ev.fp] using lb)
            simp [wv, ha, (S.init_ok _).2 (.inl ⟨k, off, rfl⟩)] at obj
        · simp [wv, acc?, ha, Op.mapR, Val.obj] at obj
      · rcases kind a with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;>
          simp [strong, scope?, acc?, h, Op.mapR, Op.scope?] at strong'
    · rcases kind a with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;>
        simp [IsNc, h] at nc
    · simp [hissue] at hi
  refine ⟨hwrong, ?_, hro⟩
  rintro (bad | ⟨a, l, remote, _⟩ | ⟨a, owed, _⟩)
  · exact hwrong bad
  · rcases remote with ⟨_, mem, sp, ne⟩ | ⟨_, i, _, hi, _⟩
    · rcases kind a with ⟨u, ha⟩ | ⟨_, ha⟩ | ⟨_, ls, _, ha, _, hok, _⟩ | ⟨_, ls, _, ha, _, _, hok⟩ <;>
        simp [In, fp, ha, Ev.fp] at mem
      · subst u; simp [originCta, ctaOf, thOf, ha] at ne
      · exact sp.elim (hspace l (hok l mem)).1 (hspace l (hok l mem)).2
      · obtain ⟨k, off, rfl, _⟩ := hok l mem
        exact sp.elim (hspace _ (.inl ⟨k, off, rfl⟩)).1 (hspace _ (.inl ⟨k, off, rfl⟩)).2
    · simp [hissue] at hi
  · rcases kind a with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;>
      simp only [wv, h, acc?, Op.mapR, (S.init_ok _).1] at owed <;> contradiction

end Whole

/-- `P.Safe` for any `MemSpec`. -/
theorem safe (S : MemSpec P numOut outSizes status outViews) : P.Safe := by
  refine ⟨?_, ⟨S.tr.length, ?_⟩, ?_⟩
  · -- `¬ P.Undefined`
    rintro ⟨runs, ⟨t, s, hr, hnot, hnone⟩, issued, hiss, _, _, E, G, ex, adm⟩
    have ht : t = default := Subsingleton.elim t default; subst ht
    obtain ⟨s', tail, hr', heq_iss, htail⟩ := hiss default
    have hno_u : ∀ (j : ℕ) (r : StepOut Loc), (issued default)[j]? = some r → r.unit = [] := by
      intro j r hj
      rw [heq_iss] at hj
      by_cases hlt : j < (runs default).length
      · rw [List.getElem?_append_left hlt] at hj
        exact (no_blocks_of_run (S := S) hr' j r hj).1
      · rw [List.getElem?_append_right (by omega)] at hj
        rcases htail with rfl | ⟨_, ⟨z, hlat⟩⟩
        · cases hj
        · exact no_units_of_runBy (fun a (r : StepOut Loc) b h => by
            rcases h with hv | ⟨_, rfl, _⟩
            · exact (S.no_blocks_any a r b hv).1
            · rfl) hlat _ r hj
    have hpre_iss : runs default <+: issued default := ⟨tail, heq_iss.symm⟩
    obtain ⟨hpre, hs_eq⟩ := S.prefix_of_admitted hr hpre_iss hno_u ex adm
    by_cases hlen : (runs default).length < S.tr.length
    · rw [hs_eq] at hnone
      exact hnone _ _ (S.step_valid _ hlen)
    · have heq : (runs default).length = S.tr.length := le_antisymm hpre.length_le (by omega)
      rw [hs_eq, heq] at hnot
      exact hnot S.end_exited
  · -- Bounded & fault-free on all admitted runs
    intro rs runs E G ex adm
    obtain ⟨s, hr⟩ := runs.1 default
    have hno_u : ∀ (j : ℕ) (r : StepOut Loc), (rs default)[j]? = some r → r.unit = [] :=
      fun j r hj => (no_blocks_of_run (S := S) hr j r hj).1
    obtain ⟨hpre, _⟩ := S.prefix_of_admitted hr (List.prefix_refl _) hno_u ex adm
    obtain ⟨hw, hf, _⟩ := S.no_faults ex adm hpre
    exact ⟨fun t => by rw [Subsingleton.elim t default]; exact hpre.length_le, hw, fun _ => hf⟩
  · -- `¬ P.Hangs`: no instruction in `P.env default` can ever emit a blocking event!
    rintro ⟨rs, _, E, G, _, ex, hang, run⟩
    obtain ⟨s, hr, _⟩ := run default
    have hnb := no_blocks_of_run (S := S) hr
    obtain ⟨e, th, nd⟩ := hang.2.2.2.2.1
    obtain ⟨b, ⟨_, bl, _⟩, _⟩ := hang.2.2.2.1 e th nd
    obtain ⟨name, _, _, hev, _⟩ := ex
    specialize hev b
    cases hn : name b with
    | init _ =>
      cases he : G.ev b <;> simp [hn, Prog.evAt, he, Event.mapE] at hev
      simp [blocks, acc?, he] at bl
    | unit t i u j =>
      have ht : t = default := Subsingleton.elim t default; subst ht
      cases hrec : (rs default)[i]? with
      | none => simp [hn, Prog.evAt, hrec] at hev
      | some rec =>
        have hu0 := (hnb i rec hrec).1
        simp [hn, Prog.evAt, hrec, hu0] at hev
    | own t i k j =>
      have ht : t = default := Subsingleton.elim t default; subst ht
      cases he : G.ev b <;> simp [hn, Prog.evAt, he, Event.mapE] at hev
      rename_i o
      obtain ⟨hit, _, _, _⟩ := hev
      simp [ownAt, Option.bind_eq_some_iff] at hit
      obtain ⟨rec, hrec, blk, hblk, ho⟩ := hit
      have hblk_mem : blk ∈ rec.own := List.mem_of_getElem? hblk
      have ho_mem : o ∈ blk := List.mem_of_getElem? ho
      have hok := (hnb i rec hrec).2 blk hblk_mem o ho_mem
      cases o with
      | acc a =>
        rcases a with ⟨fp, op⟩
        cases op with
        | read _ u _ => cases u <;> simp [blocks, acc?, he, Op.mapR, Op.blocks, Option.any] at hok bl
        | rmw _ _ u _ =>
          cases u with
          | none => simp [blocks, acc?, he, Op.mapR, Op.blocks, Option.any] at bl
          | some u => cases u <;> simp [blocks, acc?, he, Op.mapR, Op.blocks, Option.any] at hok bl
        | _ => simp [blocks, acc?, he, Op.mapR, Op.blocks, Option.any] at bl
      | exit => simp [blocks, acc?, he] at bl
      | fence _ => simp [blocks, acc?, he] at bl
      | commitGroup _ => simp [blocks, acc?, he] at bl
      | asyncWait _ => simp [blocks, acc?, he] at bl
      | issue _ => simp [blocks, acc?, he] at bl
      | meet _ _ _ => simp [blocks, acc?, he] at bl

/-- Complete canonical run of `S.tr`. -/
private theorem run_full (S : MemSpec P numOut outSizes status outViews) :
    Run (P.env default) (P.env default).start S.tr (S.st S.tr.length) := by
  have hdrop : ∀ k ≤ S.tr.length, Run (P.env default) (S.st k) (S.tr.drop k) (S.st S.tr.length) := by
    intro k hk
    induction hrem : S.tr.length - k generalizing k with
    | zero =>
      have heq : k = S.tr.length := by omega
      subst heq; rw [List.drop_length]; rfl
    | succ r ih =>
      have hlt : k < S.tr.length := by omega
      rw [List.drop_eq_getElem_cons hlt]
      exact ⟨S.st (k + 1), S.step_valid k hlt, ih (k + 1) (by omega) (by omega)⟩
  simpa [S.st_zero] using hdrop 0 (Nat.zero_le _)

/-- Complete & valid runs of `fun _ => S.tr`. -/
theorem complete_runs (S : MemSpec P numOut outSizes status outViews) :
    P.Complete (fun _ => S.tr) ∧ P.Runs (fun _ => S.tr) := by
  refine ⟨fun t => by rw [Subsingleton.elim t default]; exact ⟨S.st S.tr.length, S.run_full, .inl S.end_exited⟩,
    fun t => by rw [Subsingleton.elim t default]; exact ⟨S.st S.tr.length, S.run_full⟩, ?_, ?_, ?_⟩
  · intro t i k j l x ins hown
    cases h : S.tr[i]? with
    | none => simp [ownAt, h] at hown
    | some rec =>
      rcases S.recs i rec h with rfl | rfl | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;>
        cases k <;> cases j <;> simp [ownAt, h, recPure, recExit, recRead, recWrite] at hown
  · intro t i j r hown
    cases h : S.tr[i]? with
    | none => simp [ownAt, h] at hown
    | some rec =>
      rcases S.recs i rec h with rfl | rfl | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;>
        cases j <;> simp [ownAt, h, recPure, recExit, recRead, recWrite] at hown
  · rintro t i c ⟨r, j, eq, _⟩
    cases h : S.tr[i]? with
    | none => simp [ownAt, h] at eq
    | some rec =>
      rcases S.recs i rec h with rfl | rfl | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;>
        cases j <;> simp [ownAt, h, recPure, recExit, recRead, recWrite] at eq

/-! ### The sequential run as an admitted execution -/

/-- Step `j` writes `l`. -/
def WritesAt (S : MemSpec P numOut outSizes status outViews) (j : ℕ) (l : Loc) : Prop :=
  ∃ ls v, S.tr[j]? = some (recWrite ls v) ∧ l ∈ ls

/-- Event domain of the sequential run. -/
def WitnessEv (S : MemSpec P numOut outSizes status outViews) : Type :=
  Loc ⊕ { i : ℕ // (S.tr[i]?.bind fun r => r.own[0]?.bind (·[0]?)).isSome = true }

def rank (S : MemSpec P numOut outSizes status outViews) : WitnessEv S → ℕ
  | .inl _ => 0
  | .inr i => i.1 + 1

/-- Execution of `fun _ => S.tr`: each load reads the last write before it, coherence is step order. -/
def witness (S : MemSpec P numOut outSizes status outViews) :
    Exec (ids T Nat Nat Loc) (WitnessEv S) where
  ev := fun
    | .inl l => .init l (P.init l)
    | .inr ⟨i, h⟩ =>
        let o := (S.tr[i]?.bind fun r => r.own[0]?.bind (·[0]?)).get h
        .own default (default, i) 0 o
  ro := fun a b => a.1 = b.1 ∧ a.2 < b.2
  rf := fun a l b =>
    match a, b with
    | .inl l', .inr ⟨i, _⟩ => l' = l ∧ (∃ ls v, S.tr[i]? = some (recRead ls v) ∧ l ∈ ls) ∧
        ∀ j < i, ¬ S.WritesAt j l
    | .inr ⟨j, _⟩, .inr ⟨i, _⟩ => (∃ ls v, S.tr[i]? = some (recRead ls v) ∧ l ∈ ls) ∧
        j < i ∧ S.WritesAt j l ∧ ∀ j', j < j' → j' < i → ¬ S.WritesAt j' l
    | _, _ => False
  co := fun a b =>
    match a, b with
    | .inl l, .inr ⟨i, _⟩ => S.WritesAt i l
    | .inr ⟨j, _⟩, .inr ⟨i, _⟩ => j < i ∧ ∃ l, S.WritesAt j l ∧ S.WritesAt i l
    | _, _ => False
  sc := fun _ _ => False
  cta := P.cta
  clu := P.clu
  space := P.space
  home := P.home
  answer := P.answer

theorem witness_exec (S : MemSpec P numOut outSizes status outViews) :
    P.Executes (fun _ => S.tr) S.witness := by
  let name : WitnessEv S → Name T Loc := fun
    | .inl l => .init l
    | .inr ⟨i, _⟩ => .own default i 0 0
  refine ⟨name, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro (l₁ | ⟨i₁, h₁⟩) (l₂ | ⟨i₂, h₂⟩) heq
    · simp only [name, Name.init.injEq] at heq; rw [heq]
    · simp [name] at heq
    · simp [name] at heq
    · simp only [name, Name.own.injEq] at heq; obtain ⟨_, rfl, _, _⟩ := heq; rfl
  · rintro (l | ⟨t, i, k, j⟩ | ⟨t, i, u, j⟩) hne
    · exact ⟨.inl l, rfl⟩
    · have ht : t = default := Subsingleton.elim t default; subst ht
      cases h : S.tr[i]? with
      | none => simp [Prog.evAt, ownAt, h] at hne
      | some rec =>
        rcases S.recs i rec h with rfl | rfl | ⟨ls, v, rfl, _⟩ | ⟨ls, v, rfl, _⟩
        · simp [Prog.evAt, ownAt, h, recPure] at hne
        · cases k <;> cases j <;> simp [Prog.evAt, ownAt, h, recExit] at hne
          exact ⟨.inr ⟨i, by simp [h, recExit]⟩, rfl⟩
        · cases k <;> cases j <;> simp [Prog.evAt, ownAt, h, recRead] at hne
          exact ⟨.inr ⟨i, by simp [h, recRead]⟩, rfl⟩
        · cases k <;> cases j <;> simp [Prog.evAt, ownAt, h, recWrite] at hne
          exact ⟨.inr ⟨i, by simp [h, recWrite]⟩, rfl⟩
    · cases h : S.tr[i]? with
      | none => simp [Prog.evAt, h] at hne
      | some rec =>
        rcases S.recs i rec h with rfl | rfl | ⟨ls, v, rfl, _⟩ | ⟨ls, v, rfl, _⟩ <;>
          simp [Prog.evAt, h, recPure, recExit, recRead, recWrite] at hne
  · rintro (l | ⟨i, h⟩)
    · rfl
    · simp only [name, Prog.evAt, ownAt, witness, Event.mapE]
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp h
      simp only [ho, Option.map_some, Option.get_some]

set_option maxHeartbeats 1600000 in
theorem witness_admitted (S : MemSpec P numOut outSizes status outViews) : S.witness.Admitted := by
  let W := S.witness
  have hex := S.witness_exec
  have hkind : ∀ a, Kind S W a := kind (rs := fun _ => S.tr) S hex (List.prefix_refl _)
  -- events by step
  have hev_read : ∀ {i h ls v}, S.tr[i]? = some (recRead ls v) →
      W.ev (.inr ⟨i, h⟩) = .own default (default, i) 0 (.acc ⟨ls, .read .weak .ret (.num v)⟩) := by
    intro i h ls v htr
    have hbind : (S.tr[i]?.bind fun r => r.own[0]?.bind (·[0]?)) =
        some (.acc ⟨ls, .read .weak .ret (.num v)⟩) := by simp [htr, recRead]
    dsimp only [W, witness]; simp only [hbind, Option.get_some]
  have hev_write : ∀ {i h ls v}, S.tr[i]? = some (recWrite ls v) →
      W.ev (.inr ⟨i, h⟩) = .own default (default, i) 0 (.acc ⟨ls, .write .weak v⟩) := by
    intro i h ls v htr
    have hbind : (S.tr[i]?.bind fun r => r.own[0]?.bind (·[0]?)) =
        some (.acc ⟨ls, .write .weak v⟩) := by simp [htr, recWrite]
    dsimp only [W, witness]; simp only [hbind, Option.get_some]
  have hidx : ∀ {i h j k o}, W.ev (.inr ⟨i, h⟩) = .own default (default, j) k o → i = j := by
    intro i h j k o he
    dsimp only [W, witness] at he; injection he with _ hr _ _; injection hr
  have hin_w : ∀ {i h l}, S.WritesAt i l → W.In (.inr ⟨i, h⟩) l ∧ W.Writes (.inr ⟨i, h⟩) := by
    rintro i h l ⟨ls, v, htr, hl⟩
    exact ⟨by simp [In, fp, hev_write htr, Ev.fp, hl], by simp [Writes, acc?, hev_write htr, Op.mapR, Op.writes]⟩
  have hw_at : ∀ {i h l}, W.Writes (.inr ⟨i, h⟩) → W.In (.inr ⟨i, h⟩) l → S.WritesAt i l := by
    intro i h l hw hl
    rcases write_of_kind hkind hw with ⟨_, hu⟩ | ⟨j, ls, v, hev, htr, _⟩
    · dsimp only [W, witness] at hu; cases hu
    · obtain rfl := hidx hev
      exact ⟨ls, v, htr, by simpa [In, fp, hev, Ev.fp] using hl⟩
  have hin_i : ∀ {l l' : Loc}, W.In (.inl l) l' ↔ l' = l := by
    intro l l'; simp [In, fp, W, witness]
  have hw_i : ∀ l : Loc, W.Writes (.inl l) := fun l => by simp [Writes, W, witness]
  have hno_issue : ∀ e, W.issueOf e = none := fun e => by
    rcases hkind e with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;> simp [issueOf, h]
  have hno_blocks : ∀ e, W.blocks e = false := fun e => by
    rcases hkind e with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;> simp [blocks, acc?, h, Op.mapR, Op.blocks]
  have hno_obj : ∀ e, W.obj e = false := fun e => by
    rcases hkind e with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;> simp [obj, acc?, h, Op.mapR, Op.obj]
  have hno_rel : ∀ e, W.rel e = false := fun e => by
    rcases hkind e with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;> simp [rel, acc?, h, Op.mapR, Op.rel]
  have hno_fence : ∀ e t r k f, W.ev e ≠ .own t r k (.fence f) := fun e t r k f he => by
    rcases hkind e with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;> rw [h] at he <;> cases he
  have hproxy : ∀ e, W.proxy e = .generic := fun e => by
    rcases hkind e with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;> simp [proxy, h]
  have hno_scFence : ∀ e, ¬ W.ScFence e := fun e ⟨_, _, _, _, he⟩ => hno_fence _ _ _ _ _ he
  have hno_sync : ∀ a b, ¬ W.Sync a b := fun a b h => by
    rcases h.1 with hsc | ⟨w, _, hrel, _, _⟩
    · exact hsc
    · have := hrel.1; rw [hno_rel] at this; cases this
  have hno_pipe : ∀ a b, ¬ W.Pipe a b := fun a b ⟨_, _, _, _, hi, _⟩ => by
    have := hi.1; rw [hno_issue] at this; cases this
  have hno_issueEdge : ∀ a b, ¬ W.IssueEdge a b := fun a b h => by
    have := h.2; rw [hno_issue] at this; cases this
  have hno_comp : ∀ a b, ¬ W.CompletedBy a b := fun a b h => by
    rcases h.2 with ⟨⟨i, hi, _⟩, _⟩ | ⟨_, _, hi, _⟩
    · rw [hno_issue] at hi; cases hi
    · have := hi.1; rw [hno_issue] at this; cases this
  have hno_enables : ∀ a b, ¬ W.Enables a b := fun a b h => by
    rcases h with ⟨hw, _, _⟩ | hi | ⟨hc, _⟩
    · rcases hw with hb | ⟨x, hc⟩
      · rw [hno_blocks] at hb; cases hb
      · exact hno_comp x a hc
    · rw [hno_issue] at hi; cases hi
    · exact hno_comp a b hc
  have hno_carried : ∀ u v, ¬ W.CarriedBy u v := by
    intro u v hc
    rcases hc with hcomp | ⟨f, _, hsync⟩ | ⟨_, c, hcomp, _⟩
    · exact hno_comp u v hcomp
    · exact hno_sync f v hsync
    · exact hno_comp u c hcomp
  -- every relation follows the step order
  have hpo : ∀ a b, W.po a b → S.rank a < S.rank b := by
    rintro (la | ⟨i₁, h₁⟩) (lb | ⟨i₂, h₂⟩) ⟨_, _, _, _, _, _, _, ha, hb, hord⟩
    · simp [W, witness] at ha
    · simp [W, witness] at ha
    · simp [W, witness] at hb
    · simp only [W, witness] at ha hb
      injection ha with _ hr1 hk1 _; injection hb with _ hr2 hk2 _
      subst hr1; subst hr2; subst hk1; subst hk2
      rcases hord with ⟨_, hlt⟩ | ⟨_, hlt⟩
      · exact Nat.succ_lt_succ hlt
      · omega
  have hrf_lt : ∀ a l b, W.rf a l b → S.rank a < S.rank b := by
    rintro (la | ⟨i₁, h₁⟩) l (lb | ⟨i₂, h₂⟩) h
    · cases h
    · exact Nat.succ_pos _
    · cases h
    · exact Nat.succ_lt_succ h.2.1
  have hco_lt : ∀ a b, W.co a b → S.rank a < S.rank b := by
    rintro (la | ⟨i₁, h₁⟩) (lb | ⟨i₂, h₂⟩) h
    · cases h
    · exact Nat.succ_pos _
    · cases h
    · exact Nat.succ_lt_succ h.1
  have hrf_read : ∀ a l b, W.rf a l b → ∃ (i : ℕ) (h : _) (ls : List Loc) (v : ℕ), b = .inr ⟨i, h⟩ ∧
      S.tr[i]? = some (recRead ls v) ∧ l ∈ ls := by
    rintro (la | ⟨i₁, h₁⟩) l (lb | ⟨i₂, h₂⟩) h
    · cases h
    · obtain ⟨_, ⟨ls, v, h1, h2⟩, _⟩ := h; exact ⟨i₂, h₂, ls, v, rfl, h1, h2⟩
    · cases h
    · obtain ⟨⟨ls, v, h1, h2⟩, _⟩ := h; exact ⟨i₂, h₂, ls, v, rfl, h1, h2⟩
  have hrf_src : ∀ a l b, W.rf a l b → W.Writes a ∧ W.In a l := by
    rintro (la | ⟨i₁, h₁⟩) l (lb | ⟨i₂, h₂⟩) h
    · cases h
    · exact ⟨hw_i _, hin_i.mpr h.1.symm⟩
    · cases h
    · exact ⟨(hin_w h.2.2.1).2, (hin_w h.2.2.1).1⟩
  -- a write to `l` later than the source of a load of `l` is later than the load
  have hfr_lt : ∀ w l a b, W.rf w l a → W.In b l → W.Writes b → S.rank w < S.rank b → S.rank a < S.rank b := by
    intro w l a b hrf hin hwb hlt
    rcases b with lb | ⟨j, hj⟩
    · exact absurd hlt (Nat.not_lt_zero _)
    have hwj := hw_at hwb hin
    obtain ⟨i, hi, ls, v, rfl, htr, hl⟩ := hrf_read w l a hrf
    refine Nat.succ_lt_succ ?_
    by_contra hge
    have hne : j ≠ i := by
      rintro rfl; obtain ⟨_, _, h', _⟩ := hwj; rw [htr] at h'; cases h'
    have hge' : ¬ i < j := hge
    have hji : j < i := by omega
    rcases w with lw | ⟨j0, hj0⟩
    · exact hrf.2.2 j hji hwj
    · exact hrf.2.2.2 j (Nat.lt_of_succ_lt_succ hlt) hji hwj
  have hcom : ∀ a b, W.Com a b → S.rank a < S.rank b := by
    intro a b h
    rcases h with ⟨l, hrf⟩ | hco | ⟨w, l, hrf, hin, _, hco⟩
    · exact hrf_lt a l b hrf
    · exact hco_lt a b hco
    · refine hfr_lt w l a b hrf hin ?_ (hco_lt w b hco)
      rcases w with lw | ⟨j0, hj0⟩ <;> rcases b with lb | ⟨j, hj⟩
      · cases hco
      · exact (hin_w (l := lw) hco).2
      · cases hco
      · obtain ⟨_, l', _, h'⟩ := hco; exact (hin_w h').2
  have hbase : ∀ u v, W.BaseEdge u v → S.rank u < S.rank v := by
    intro u v he
    rcases he with hcpo | ⟨hsync, _⟩ | hpipe | ⟨hie, _⟩
    · exact hpo u v hcpo.1
    · exact (hno_sync u v hsync).elim
    · exact (hno_pipe u v hpipe).elim
    · exact (hno_issueEdge u v hie).elim
  have hpath : ∀ u v, W.BasePath u v → S.rank u < S.rank v := by
    intro u v h
    induction h with
    | single e => exact hbase _ _ e
    | tail _ e ih => exact Nat.lt_trans ih (hbase _ _ e)
  have hcauseB : ∀ u v, W.BaseCause u v → S.rank u ≤ S.rank v := by
    intro u v ⟨s, i, hcar, hie, hbp⟩
    obtain rfl : u = s := by cases hcar with | refl => rfl | single h => exact (hno_carried _ _ h).elim
    obtain rfl : i = v := by cases hie with | refl => rfl | single h => exact (hno_issueEdge _ _ h).elim
    cases hbp with
    | refl => exact le_rfl
    | single h => exact (hpath _ _ h).le
  have hpp : ∀ u v, W.ProxyPreserved u v → S.rank u ≤ S.rank v := by
    intro u v ⟨_, h⟩
    rcases h with ⟨hbc, _⟩ | ⟨hne, _⟩
    · exact hcauseB u v hbc
    · exact absurd ((hproxy u).trans (hproxy v).symm) hne
  have go : ∀ {R : WitnessEv S → WitnessEv S → Prop}, (∀ a b, R a b → ∃ l, W.rf a l b) →
      ∀ u v, Relation.TransGen R u v → S.rank u ≤ S.rank v := by
    intro R hR u v h
    induction h with
    | single e => obtain ⟨l, e⟩ := hR _ _ e; exact (hrf_lt _ _ _ e).le
    | tail _ e ih => obtain ⟨l, e⟩ := hR _ _ e; exact ih.trans (hrf_lt _ _ _ e).le
  have hobs : ∀ u v, W.Obs u v → S.rank u ≤ S.rank v := by
    intro u v h
    rcases h with h | ⟨h, _⟩
    · exact go (fun _ _ h => h.1) u v h
    · exact go (fun _ _ h => h.1) u v h
  have hcause : ∀ u v, W.Cause u v → S.rank u ≤ S.rank v := by
    intro u v h
    rcases h with h | ⟨z, h1, h2⟩ | ⟨_, hobj, _⟩
    · exact hpp u v h
    · exact (hobs u z h1).trans (hpp z v h2)
    · rw [hno_obj] at hobj; cases hobj
  have hoverlap : ∀ {a b l}, W.Writes a → W.Writes b → W.In a l → W.In b l → S.rank a < S.rank b → W.co a b := by
    rintro (la | ⟨i, hi⟩) (lb | ⟨j, hj⟩) l ha hb hla hlb hlt
    · exact absurd hlt (Nat.lt_irrefl _)
    · obtain rfl := hin_i.mp hla; exact hw_at hb hlb
    · exact absurd hlt (Nat.not_lt_zero _)
    · exact ⟨Nat.lt_of_succ_lt_succ hlt, l, hw_at ha hla, hw_at hb hlb⟩
  have hrank : ∀ {a b l}, W.In a l → W.In b l → S.rank a = S.rank b → a = b := by
    rintro (la | ⟨i, hi⟩) (lb | ⟨j, hj⟩) l hla hlb h
    · rw [← hin_i.mp hla, ← hin_i.mp hlb]
    · exact absurd h (Nat.succ_ne_zero _).symm
    · exact absurd h (Nat.succ_ne_zero _)
    · obtain rfl : i = j := Nat.succ.inj h; rfl
  have hwf : W.WF := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w l r hrf
      obtain ⟨i, hi, ls, v, rfl, htr, hl⟩ := hrf_read w l r hrf
      exact ⟨(hrf_src _ _ _ hrf).1, by simp [Reads, acc?, hev_read htr, Op.mapR, Op.reads],
        (hrf_src _ _ _ hrf).2, by simp [In, fp, hev_read htr, Ev.fp, hl]⟩
    · intro r l hrd hin
      rcases hkind r with ⟨_, h⟩ | ⟨_, h⟩ | ⟨i, ls, v, h, htr, _⟩ | ⟨_, _, _, h, _⟩
      · simp [Reads, acc?, h] at hrd
      · simp [Reads, acc?, h] at hrd
      · have hmem : l ∈ ls := by simpa [In, fp, h, Ev.fp] using hin
        rcases r with _ | ⟨i', hp⟩
        · simp [W, witness] at h
        obtain rfl := hidx h
        rcases S.src l i' (Nat.le_of_lt (List.getElem?_eq_some_iff.mp htr).1) with
          ⟨_, hno⟩ | ⟨j, hj, ls1, v1, idx, htr1, hidx1, _, _, hlast⟩
        · exact ⟨.inl l, rfl, ⟨ls, v, htr, hmem⟩, fun j hj ⟨ls', v', h1, h2⟩ => hno j hj ls' v' h1 h2⟩
        · exact ⟨.inr ⟨j, by simp [htr1, recWrite]⟩, ⟨ls, v, htr, hmem⟩, hj,
            ⟨ls1, v1, htr1, List.mem_of_getElem? hidx1⟩, fun j' h1 h2 ⟨ls', v', h3, h4⟩ => hlast j' h1 h2 ls' v' h3 h4⟩
      · simp [Reads, acc?, h, Op.mapR, Op.reads] at hrd
    · intro w w' l r h1 h2
      have s1 := hrf_src _ _ _ h1
      have s2 := hrf_src _ _ _ h2
      refine hrank s1.2 s2.2 ?_
      rcases Nat.lt_trichotomy (S.rank w) (S.rank w') with h | h | h
      · exact absurd (hfr_lt w l r w' h1 s2.2 s2.1 h) (Nat.lt_asymm (hrf_lt _ _ _ h2))
      · exact h
      · exact absurd (hfr_lt w' l r w h2 s1.2 s1.1 h) (Nat.lt_asymm (hrf_lt _ _ _ h1))
    · intro r hrd
      rcases hkind r with ⟨_, h⟩ | ⟨_, h⟩ | ⟨i, ls, v, h, htr, hord, hv, hm⟩ | ⟨_, _, _, h, _⟩
      · simp [Reads, acc?, h] at hrd
      · simp [Reads, acc?, h] at hrd
      · right
        have hfp : W.fp r = ls := by simp [fp, h, Ev.fp]
        have hrv : W.rv r = .num v := by simp [rv, acc?, h, Op.mapR, Op.rv?]
        have hsum : (ls.map fun l => (W.space l).bits).sum = 8 * ls.length :=
          sum_eight ls _ fun l hl => space_bits (S.space_ok l (hord l hl)).2
        rw [hfp, hrv]
        refine ⟨⟨v, rfl, by rw [hsum]; exact hv⟩, ?_⟩
        intro w l hrf
        obtain ⟨i', hi', ls', v', rfl, htr', hl⟩ := hrf_read w l r hrf
        obtain rfl := hidx h
        rw [htr] at htr'; cases htr'
        have hile := Nat.le_of_lt (List.getElem?_eq_some_iff.mp htr).1
        -- the source holds the byte of sequential memory
        have hsrc : (W.wv w).obj = false ∧ ∀ j x, (W.fp w)[j]? = some l → (W.wv w).part 8 j = some x →
            ∀ b, S.mm i' l = .num b → b < 256 → x = b := by
          rcases w with lw | ⟨j0, hj0⟩
          · obtain ⟨rfl, _, hno⟩ := hrf
            refine ⟨by simpa [wv, W, witness] using (S.init_ok lw).2 (hord lw hl), fun j x hj hx b hb hlt => ?_⟩
            have hj0 : j = 0 := by
              simp only [fp, W, witness] at hj
              cases j with | zero => rfl | succ _ => simp at hj
            subst hj0
            rcases S.src lw i' hile with ⟨hmi, _⟩ | ⟨j, hj', ls1, v1, idx, h1, h2, _⟩
            · have hi0 : P.init lw = .num b := hmi.symm.trans hb
              simp only [wv, W, witness, hi0, Val.part, bits, Nat.mul_zero, pow_zero, Nat.div_one,
                Option.some.injEq] at hx
              rw [← hx]; exact Nat.mod_eq_of_lt hlt
            · exact absurd ⟨ls1, v1, h1, List.mem_of_getElem? h2⟩ (hno j hj')
          · obtain ⟨_, hlt0, ⟨ls0, v0, h0, hl0⟩, hlast0⟩ := hrf
            refine ⟨by simp [wv, acc?, hev_write h0, Op.mapR, Val.obj], fun j x hj hx b hb hlt => ?_⟩
            rcases S.src l i' hile with ⟨_, hno⟩ | ⟨j1, hj1, ls1, v1, idx, h1, h2, hnd, hmi, hlast⟩
            · exact absurd hl0 (hno j0 hlt0 ls0 v0 h0)
            · have hjj : j0 = j1 := by
                rcases Nat.lt_trichotomy j0 j1 with h | h | h
                · exact absurd ⟨ls1, v1, h1, List.mem_of_getElem? h2⟩ (hlast0 j1 h hj1)
                · exact h
                · exact absurd hl0 (hlast j0 h hlt0 ls0 v0 h0)
              subst hjj
              rw [h0] at h1; cases h1
              have hj' : ls0[j]? = some l := by simpa [fp, hev_write h0, Ev.fp] using hj
              have hji : j = idx := by
                have a1 := (List.getElem?_eq_some_iff.mp hj')
                have a2 := (List.getElem?_eq_some_iff.mp h2)
                exact (List.Nodup.getElem_inj_iff hnd).mp (a1.2.trans a2.2.symm)
              subst hji
              rw [hmi] at hb; injection hb with hb
              simp only [wv, acc?, hev_write h0, Op.mapR, Val.part, Option.some.injEq] at hx
              rw [← hx, ← hb]
        refine ⟨hsrc.1, ?_⟩
        intro i0 j x hlsi hfpw hpart
        have hbits8 : (W.space l).bits = 8 := space_bits (S.space_ok l (hord l hl)).2
        rw [hbits8] at hpart ⊢
        rw [hsrc.2 j x hfpw hpart _ (hm i0 l hlsi) (bits_lt _ _)]
        rfl
      · simp [Reads, acc?, h, Op.mapR, Op.reads] at hrd
    · rintro (la | ⟨i₁, h₁⟩) (lb | ⟨i₂, h₂⟩) h
      · cases h
      · exact ⟨hw_i _, (hin_w (l := la) h).2, la, hin_i.mpr rfl, (hin_w (l := la) h).1⟩
      · cases h
      · obtain ⟨_, l, h1, h2⟩ := h
        exact ⟨(hin_w h1).2, (hin_w h2).2, l, (hin_w h1).1, (hin_w h2).1⟩
    · intro a h; exact Nat.lt_irrefl _ (hco_lt _ _ h)
    · intro a b c hab hbc ⟨l, hla, hlc⟩
      have wa : W.Writes a := by
        rcases a with la | ⟨i, hi⟩
        · exact hw_i _
        · rcases b with lb | ⟨j, hj⟩
          · cases hab
          · obtain ⟨_, l', h1, _⟩ := hab; exact (hin_w h1).2
      have wc : W.Writes c := by
        rcases c with lc | ⟨i, hi⟩
        · exact hw_i _
        · rcases b with lb | ⟨j, hj⟩
          · exact (hin_w (l := lb) hbc).2
          · obtain ⟨_, l', _, h1⟩ := hbc; exact (hin_w h1).2
      exact hoverlap wa wc hla hlc (Nat.lt_trans (hco_lt _ _ hab) (hco_lt _ _ hbc))
    · intro a b hwa hwb ⟨l, ha, hb⟩ hne
      rcases Nat.lt_trichotomy (S.rank a) (S.rank b) with h | h | h
      · exact .inl (hoverlap hwa hwb ha hb h)
      · exact (hne (hrank ha hb h)).elim
      · exact .inr (hoverlap hwb hwa hb ha h)
    · intro a b ⟨_, _, ha⟩ hwb ⟨l', hla, hlb⟩ hne
      rcases a with la | ⟨i, hi⟩
      · rcases b with lb | ⟨j, hj⟩
        · exact (hne (hrank hla hlb rfl)).elim
        · exact hoverlap (hw_i _) hwb hla hlb (Nat.succ_pos _)
      · simp [W, witness] at ha
    · exact fun _ _ h => h.elim
    · exact fun a _ ha => (hno_scFence a ha).elim
  refine ⟨hwf, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hcy
    have hstep : ∀ a b, (W.Dep a b ∨ W.Enables a b) → S.rank a < S.rank b := by
      intro a b h
      rcases h with hdep | hen
      · rcases hdep with ⟨i_w, _, h⟩ | ⟨_, _, _, _, _, _, _, _, h, _⟩ | ⟨⟨_, h, _⟩, _⟩ | ⟨l, hrf⟩
        · have : W.issueOf b = some i_w := by simp [issueOf, h]
          rw [hno_issue] at this; cases this
        · have := h.1; rw [hno_issue] at this; cases this
        · rw [hno_issue] at h; cases h
        · exact hrf_lt a l b hrf
      · exact (hno_enables a b hen).elim
    have : ∀ u v, Relation.TransGen (fun a b => W.Dep a b ∨ W.Enables a b) u v → S.rank u < S.rank v := by
      intro u v h
      induction h with
      | single e => exact hstep _ _ e
      | tail _ e ih => exact Nat.lt_trans ih (hstep _ _ e)
    exact Nat.lt_irrefl _ (this x x hcy)
  · intro r a ha hbl
    have : W.blocks r = true := by unfold blocks; rw [ha]; exact hbl
    rw [hno_blocks] at this; cases this
  · intro a b _ _ h1 h2
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hcom a b h1) (hcause b a h2))
  · intro x h; exact Nat.lt_irrefl _ (hpath x x h)
  · intro w l r hrf
    obtain ⟨i, hi, ls, v, rfl, htr, hl⟩ := hrf_read w l r hrf
    have hevr := hev_read (h := hi) htr
    have hnw : ¬ W.Writes (.inr ⟨i, hi⟩) := by simp [Writes, acc?, hevr, Op.mapR, Op.writes]
    refine ⟨fun h => (hnw h).elim, ?_⟩
    intro u hat hcu hco
    have hur : S.rank u < S.rank (.inr ⟨i, hi⟩) := by
      rcases hcu with hco' | ⟨k, hrf'⟩
      · exact hco_lt _ _ hco'
      · exact hrf_lt _ _ _ hrf'
    have hwu := (hwf.co_wf _ _ hco).2.1
    have hsame : W.SameFp (.inr ⟨i, hi⟩) u := by
      rcases hat with hms | ⟨_, _, h⟩
      · exact hms.2.2 (.inl (hwf.rf_wf w l _ hrf).2.1) (.inr hwu)
      · exact h
    have hinu : W.In u l := (hsame l).mp (by simp [In, fp, hevr, Ev.fp, hl])
    exact Nat.lt_asymm hur (hfr_lt w l _ u hrf hinu hwu (hco_lt _ _ hco))
  · intro Sub _ x hcy
    have lift : ∀ y z : Sub, Relation.TransGen (fun a b : Sub => W.po a b ∨ W.Com a b) y z →
        S.rank y.1 < S.rank z.1 := by
      intro y z h
      have hs : ∀ a b, (W.po a b ∨ W.Com a b) → S.rank a < S.rank b := fun a b h => h.elim (hpo a b) (hcom a b)
      induction h with
      | single e => exact hs _ _ e
      | tail _ e ih => exact Nat.lt_trans ih (hs _ _ e)
    exact Nat.lt_irrefl _ (lift x x hcy)

/-- Every complete admitted execution ends with the bytes of the sequential memory. -/
theorem reads_output {rs : T → Trace} {G : Exec (ids T Nat Nat Loc) E}
    (S : MemSpec P numOut outSizes status outViews)
    (hcomp : P.Complete rs) (ex : P.Executes rs G) (adm : G.Admitted) :
    PreservesReadOnly numOut G ∧ ReadsOutput G outSizes status outViews := by
  obtain ⟨s, hr, hterm⟩ := hcomp default
  have hno_u : ∀ (j : ℕ) (r : StepOut Loc), (rs default)[j]? = some r → r.unit = [] :=
    fun j r hj => (no_blocks_of_run (S := S) hr j r hj).1
  obtain ⟨hpre, hs_eq⟩ := S.prefix_of_admitted hr (List.prefix_refl _) hno_u ex adm
  have hfull : rs default = S.tr := by
    by_cases hlt : (rs default).length < S.tr.length
    · exfalso
      rcases hterm with hex | ⟨t', i, r, j, hown, _⟩
      · have hv := S.step_valid (rs default).length hlt
        rw [← hs_eq] at hv
        simp only [Valid, Exited] at hv hex
        rw [hex] at hv; exact hv
      · have ht' : t' = default := Subsingleton.elim t' default; subst ht'
        simp [ownAt, Option.bind_eq_some_iff] at hown
        obtain ⟨rec, hrec, blk, hblk, ho⟩ := hown
        have htr : S.tr[i]? = some rec := (agree hpre (List.getElem?_eq_some_iff.mp hrec).1).symm.trans hrec
        rcases S.recs i rec htr with rfl | rfl | ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;>
          simp [recPure, recExit, recRead, recWrite] at hblk
        · subst hblk; cases j <;> simp at ho
        · subst hblk; cases j <;> simp at ho
        · subst hblk; cases j <;> simp at ho
    · exact hpre.eq_of_length (le_antisymm hpre.length_le (by omega))
  obtain ⟨_, _, hro⟩ := S.no_faults ex adm hpre
  have hkind := kind S ex hpre
  have hLast : ∀ (k off : ℕ) (b : UInt8), S.mm S.tr.length (.heap k off) = .num b.toNat → LastHeapByte G k off b := by
    intro k off b hb
    rcases S.src (.heap k off) S.tr.length le_rfl with ⟨hm, hno⟩ | ⟨j, hj, ls, v, idx, htr, hidx, _, hm, hlast⟩
    · have hinit : P.init (.heap k off) = .num b.toNat := hm.symm.trans hb
      obtain ⟨w, hw⟩ := init_at ex (.heap k off)
      refine ⟨w, 0, by simp [Writes, hw], by simp [fp, hw], ?_,
        by simp [wv, hw, hinit, Val.part, bits, Nat.mod_eq_of_lt b.toNat_lt]⟩
      intro w' hwr' hIn' hco
      rcases write_of_kind hkind hwr' with ⟨u, hu⟩ | ⟨i, ls', v', hw', htr', _⟩
      · obtain rfl : Loc.heap k off = u := by simpa [In, fp, hu] using hIn'
        obtain rfl := init_unique ex hw hu
        exact adm.wf.co_irrefl w hco
      · exact hno i (List.getElem?_eq_some_iff.mp htr').1 ls' v' htr' (by simpa [In, fp, hw', Ev.fp] using hIn')
    · have hrs : (rs default)[j]? = some (recWrite ls v) := by rw [hfull]; exact htr
      obtain ⟨w, hw⟩ := event_at ex hrs
      have hl := List.mem_of_getElem? hidx
      have hww : G.Writes w := by simp [Writes, acc?, hw, Op.mapR, Op.writes]
      have hwi : G.In w (.heap k off) := by simpa [In, fp, hw, Ev.fp] using hl
      rw [hm] at hb; injection hb with hb
      refine ⟨w, idx, hww, by simpa [fp, hw, Ev.fp] using hidx, ?_, by simp [wv, acc?, hw, Op.mapR, Val.part, hb]⟩
      intro w' hwr' hIn' hco
      rcases write_of_kind hkind hwr' with ⟨u, hu⟩ | ⟨i, ls', v', hw', htr', _⟩
      · have hback := adm.wf.co_init w' w ⟨u, P.init u, hu⟩ hww ⟨_, hIn', hwi⟩
          (by rintro rfl; rw [hw] at hu; cases hu)
        exact adm.wf.co_irrefl w (adm.wf.co_trans w w' w hco hback ⟨_, hwi, hwi⟩)
      · have hl' : Loc.heap k off ∈ ls' := by simpa [In, fp, hw', Ev.fp] using hIn'
        rcases Nat.lt_trichotomy i j with h | rfl | h
        · have n1 : ¬ G.IsNc w := by rintro ⟨_, _, _, _, _, h'⟩; rw [hw] at h'; cases h'
          have n2 : ¬ G.IsNc w' := by rintro ⟨_, _, _, _, _, h'⟩; rw [hw'] at h'; cases h'
          exact adm.cohCause w w' n1 n2 (.inr (.inl hco)) (cause_of_lt ex hw' hw h)
        · obtain rfl := event_unique ex hrs hw hw'
          exact adm.wf.co_irrefl w hco
        · exact hlast i h (List.getElem?_eq_some_iff.mp htr').1 ls' v' htr' hl'
  refine ⟨hro, fun k => hLast 5 k.val _ (S.status_ok k), fun j => ?_⟩
  obtain ⟨hsz, hout⟩ := S.out_ok j
  exact ⟨hsz, fun off hoff => hLast (6 + j.val) off _ (hout off hoff)⟩

/-- The execution part of `ptxSemantics.Terminates`. -/
theorem to_exec_bundle (S : MemSpec P numOut outSizes status outViews) :
    P.Safe ∧
    (∃ runs, P.Complete runs ∧ P.Runs runs ∧
      ∃ (E : Type) (G : Exec (ids T Nat Nat Loc) E), P.Executes runs G ∧ G.Admitted) ∧
    (∀ runs, P.Complete runs → P.Runs runs →
      ∀ (E : Type) (G : Exec (ids T Nat Nat Loc) E), P.Executes runs G → G.Admitted →
        PreservesReadOnly numOut G ∧ ReadsOutput G outSizes status outViews) :=
  ⟨S.safe,
   ⟨fun _ => S.tr, S.complete_runs.1, S.complete_runs.2, WitnessEv S, S.witness, S.witness_exec, S.witness_admitted⟩,
   fun _ hc _ _ _ ex adm => S.reads_output hc ex adm⟩

end MemSpec
end Memory
end PtxSym

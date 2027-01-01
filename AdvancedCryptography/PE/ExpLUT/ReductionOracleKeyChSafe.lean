import PE.ExpLUT.RunSizes
import PE.ExpLUT.ReductionOracleLens
import SigabaNeoStd.Circuit.Run.Safe

/-!
# The key channel: runs on own buffers that cannot fail

`safe_run` asks every buffer of the circuit to fit, which the adversary's part of the
reduction's store need not do. Here the conditions `Safe` are taken for the virtual circuit
`oimp C` whose buffers are the own buffers the key channel touches (`kBufs`), and a safe node,
run on `Eg C F ++ s.prefixed ap` with `F` fitting these buffers (`KFits`), never fails, ends with
a store of the same form, keeps `KFits` and changes only the buffers it writes (`safe_run_own`).
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Oracle

open SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf Cslib Arch

variable (C : Consts)

/-- The own buffers with a value in the encoding that the key channel does not touch. -/
def keyExcl : List String :=
  ["r.x", "r.xl", "r.iaB", "r.ivB", "r.iad", "r.ivd", "r.iaH", "r.ivH", "r.g1", "r.Mn", "r.Cn",
   "r.oneW", "r.used", "r.one1", "r.in", "r.inl", "r.il"]

/-- The own buffers the key channel may touch. -/
def kBufs : List Buffer := (ownBuffers C).filter fun b => b.name ∉ keyExcl

/-- The virtual circuit of these buffers. -/
def oimp : Implementation := { name := "own", buffers := kBufs C, algorithms := [] }

/-- The contents `F` fit the buffers of `oimp C`. -/
def KFits (F : String → List ℕ) : Prop :=
  ∀ b ∈ kBufs C, (F b.name).length = ownL C b.name ∧ ∀ v ∈ F b.name, v < 2 ^ ownW C b.name

theorem oimp_buf (A : Implementation) (kA : ℕ) (a : Algorithm) {nm : String} {bf : Buffer}
    (h : (oimp C).buffer? nm = some bf) :
    nm ∈ ownNames C ∧ bf ∈ kBufs C ∧ bf.name = nm ∧ (rcircuit C A kA a).buffer? nm = some bf ∧
      (∀ κ env, bf.length.eval κ env = ownL C nm) ∧ ∀ κ env, bf.width.eval κ env = ownW C nm := by
  have hmem : bf ∈ kBufs C := List.mem_of_find?_eq_some h
  have hname : bf.name = nm := by
    have := List.find?_some h
    simpa using this
  have hown : bf ∈ ownBuffers C := (List.mem_filter.mp hmem).1
  have hf := find_own C bf hown
  rw [hname] at hf
  obtain ⟨⟨l, hl⟩, ⟨w, hw⟩⟩ := own_const C bf hown
  refine ⟨hname ▸ List.mem_map_of_mem hown, hmem, hname, ?_, fun κ env => ?_, fun κ env => ?_⟩
  · simp only [Implementation.buffer?, rcircuit, List.find?_append, hf, Option.some_or]
  · simp [ownL, hf, hl, Size.eval]
  · simp [ownW, hf, hw, Size.eval]

theorem noBufVar_oimp (i : String) : NoBufVar (oimp C) i := by
  intro b hb
  have hown : b ∈ ownBuffers C := (List.mem_filter.mp hb).1
  obtain ⟨⟨l, hl⟩, ⟨w, hw⟩⟩ := own_const C b hown
  simp [hl, hw, Size.vars]

/-! ### List helpers -/

theorem zip_map_zip {α β γ : Type} (f : α × β → γ) :
    ∀ (l : List α) (m : List β), l.zip ((l.zip m).map f) = (l.zip m).map fun q => (q.1, f q)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: l, b :: m => by simp [zip_map_zip f l m]

theorem mem_zip3 {α β γ : Type} :
    ∀ (ps : List α) (rs : List β) (ys : List γ), rs.length = ps.length → ys.length = ps.length →
      ∀ w ∈ rs.zip ys, ∃ p, (p, w.1) ∈ ps.zip rs ∧ (p, w.2) ∈ ps.zip ys
  | [], [], [], _, _, w, hw => by simp at hw
  | [], _ :: _, _, h, _, _, _ => by simp at h
  | _ :: _, [], _, h, _, _, _ => by simp at h
  | [], [], _ :: _, _, h, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, h, _, _ => by simp at h
  | p :: ps, r :: rs, y :: ys, h1, h2, w, hw => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
    simp only [List.zip_cons_cons, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact ⟨p, by simp, by simp⟩
    · obtain ⟨p', h3, h4⟩ := mem_zip3 ps rs ys h1 h2 w hw
      exact ⟨p', List.mem_cons_of_mem _ h3, List.mem_cons_of_mem _ h4⟩

/-! ### Writes keep the fit -/

theorem updR_props (κ : ℕ) (env : String → ℕ) (F : String → List ℕ) (r : Ref) (ys : List ℕ)
    (hbd : r.idx.eval κ env + ys.length ≤ (F r.buf).length) (hw : ∀ y ∈ ys, y < 2 ^ ownW C r.buf) :
    (∀ b, (updR κ env F r ys b).length = (F b).length) ∧
    (∀ b, (∀ v ∈ F b, v < 2 ^ ownW C b) → ∀ v ∈ updR κ env F r ys b, v < 2 ^ ownW C b) ∧
    (∀ c, c ≠ r.buf → updR κ env F r ys c = F c) := by
  refine ⟨length_updR κ env F r ys hbd, fun b hb v hv => ?_, fun c hc => ?_⟩
  · simp only [updR, Function.update_apply] at hv
    split at hv
    · rename_i he
      subst he
      simp only [List.mem_append] at hv
      rcases hv with (hv | hv) | hv
      · exact hb v (List.mem_of_mem_take hv)
      · exact hw v hv
      · exact hb v (List.mem_of_mem_drop hv)
    · exact hb v hv
  · simp [updR, Function.update_apply, hc]

theorem updAll_props (κ : ℕ) (env : String → ℕ) :
    ∀ (ws : List (Ref × List ℕ)) (F : String → List ℕ),
    (∀ w ∈ ws, w.1.buf ∈ ownNames C ∧ w.1.idx.eval κ env + w.2.length ≤ (F w.1.buf).length ∧
      ∀ y ∈ w.2, y < 2 ^ ownW C w.1.buf) →
    (∀ b, (updAll κ env F ws b).length = (F b).length) ∧
    (∀ b, (∀ v ∈ F b, v < 2 ^ ownW C b) → ∀ v ∈ updAll κ env F ws b, v < 2 ^ ownW C b) ∧
    (∀ c, c ∉ ws.map (·.1.buf) → updAll κ env F ws c = F c)
  | [], F, _ => ⟨fun _ => rfl, fun _ h => h, fun _ _ => rfl⟩
  | w :: ws, F, h => by
    obtain ⟨h1, h2, h3⟩ := h w List.mem_cons_self
    obtain ⟨u1, u2, u3⟩ := updR_props C κ env F w.1 w.2 h2 h3
    obtain ⟨v1, v2, v3⟩ := updAll_props κ env ws (updR κ env F w.1 w.2) fun w' hw' => by
      obtain ⟨g1, g2, g3⟩ := h w' (List.mem_cons_of_mem _ hw')
      exact ⟨g1, by rw [u1]; exact g2, g3⟩
    refine ⟨fun b => (v1 b).trans (u1 b), fun b hb => v2 b (u2 b hb), fun c hc => ?_⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hc
    exact (v3 c hc.2).trans (u3 c hc.1)

theorem kfits_upd {F G : String → List ℕ} (hF : KFits C F)
    (hl : ∀ b, (G b).length = (F b).length)
    (hw : ∀ b, (∀ v ∈ F b, v < 2 ^ ownW C b) → ∀ v ∈ G b, v < 2 ^ ownW C b) : KFits C G :=
  fun b hb => ⟨(hl _).trans (hF b hb).1, hw _ (hF b hb).2⟩

/-! ### Safe nodes on own buffers -/

variable (A : Implementation) (kA : ℕ) (a : Algorithm) (s : Store)
variable (NF : NoFail NB) (hc : ∀ n, NF.P (HB.coins n))

/-- The result of a safe run from the contents `F`. -/
def OwnRes (F : String → List ℕ) (ws : List String) (s' : Store) : Prop :=
  ∃ F', s' = Eg C F' ++ s.prefixed ap ∧ KFits C F' ∧ ∀ c, c ∉ ws → F' c = F c

include hc in
theorem good_call_own {op : Op} {ps : List Size} {ins outs : List Ref} {env : String → ℕ}
    {F : String → List ℕ} (hsafe : Safe (oimp C) kA (.call op ps ins outs) env) (hF : KFits C F) :
    SigabaNeo.Circuit.Run.Good NF (OwnRes C s F (outs.map (·.buf)))
      (Node.run (rcircuit C A kA a) kA HB (.call op ps ins outs) env (Eg C F ++ s.prefixed ap)) := by
  obtain ⟨hli, hlo, hin, hreq, hshape, hout⟩ := hsafe
  have hin' : ∀ q ∈ op.component.inputs.zip ins, q.2.buf ∈ ownNames C ∧
      q.2.idx.eval kA env + q.1.count.eval 0 (op.component.env (ps.map (·.eval kA env))) ≤
        (F q.2.buf).length ∧ ownW C q.2.buf ≤ q.1.width.eval 0 (op.component.env (ps.map (·.eval kA env))) := by
    intro q hq
    obtain ⟨bf, hbf, hi, hw⟩ := (bufOK_iff _ _).mp (hin q hq)
    obtain ⟨g1, g2, g3, -, g5, g6⟩ := oimp_buf C A kA a hbf
    refine ⟨g1, ?_, by rw [← g6 kA env]; exact hw⟩
    rw [g5 kA env] at hi
    have := (hF bf g2).1
    rw [g3] at this
    rw [this]; exact hi
  have hout' : ∀ cs, ∀ w ∈ outs.zip (op.component.meaning (ps.map (·.eval kA env))
      (rdIns kA env F op ps ins) cs), w.1.buf ∈ ownNames C ∧
        w.1.idx.eval kA env + w.2.length ≤ (F w.1.buf).length ∧ ∀ y ∈ w.2, y < 2 ^ ownW C w.1.buf := by
    intro cs w hw
    obtain ⟨hyl, hyw⟩ := hshape (rdIns kA env F op ps ins) cs
    obtain ⟨p, hp1, hp2⟩ := mem_zip3 op.component.outputs outs _ hlo hyl w hw
    obtain ⟨bf, hbf, hi, hwd⟩ := (bufOK_iff _ _).mp (hout _ hp1)
    obtain ⟨g1, g2, g3, -, g5, g6⟩ := oimp_buf C A kA a hbf
    obtain ⟨k1, k2⟩ := hyw _ hp2
    refine ⟨g1, ?_, fun y hy => ?_⟩
    · have := (hF bf g2).1
      rw [g3] at this
      rw [this, k1, ← g5 kA env]; exact hi
    · exact lt_of_lt_of_le (k2 y hy) (Nat.pow_le_pow_right (by norm_num) (by rw [← g6 kA env]; exact hwd))
  rw [run_call_own C A kA a op ps ins outs env F s hli hlo (fun q hq => ⟨(hin' q hq).1, (hin' q hq).2.1⟩)
    (by
      intro q hq x hx
      rw [rdIns, zip_map_zip] at hq
      obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
      obtain ⟨h1, -, h3⟩ := hin' q' hq'
      have hxF : x ∈ F q'.2.buf := List.mem_of_mem_drop (List.mem_of_mem_take hx)
      obtain ⟨bf, hbf, -⟩ := (bufOK_iff _ _).mp (hin q' hq')
      obtain ⟨-, g2, g3, -⟩ := oimp_buf C A kA a hbf
      have := (hF bf g2).2
      rw [g3] at this
      exact lt_of_lt_of_le (this x hxF) (Nat.pow_le_pow_right (by norm_num) h3))
    (hreq _) (fun cs => ⟨by rw [(hshape _ cs).1, hlo], hout' cs⟩)]
  refine good_bind NF (good_of_P NF (hc _)) fun cs _ => good_pure NF ?_
  obtain ⟨u1, u2, u3⟩ := updAll_props C kA env _ F (hout' cs)
  refine ⟨_, rfl, kfits_upd C hF u1 u2, fun c hc' => u3 c ?_⟩
  intro hm
  apply hc'
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
  exact List.mem_map_of_mem (List.of_mem_zip hw).1

theorem good_copy_own {d src : Ref} {c : Size} {env : String → ℕ} {F : String → List ℕ}
    (hsafe : Safe (oimp C) kA (.copy d src c) env) (hF : KFits C F) :
    SigabaNeo.Circuit.Run.Good NF (OwnRes C s F [d.buf])
      (Node.run (rcircuit C A kA a) kA HB (.copy d src c) env (Eg C F ++ s.prefixed ap)) := by
  obtain ⟨b1, hb1, h1⟩ := (bufOK_iff _ _).mp hsafe
  obtain ⟨b2, hb2, hi1, hi2, hw⟩ := (bufOK_iff _ _).mp h1
  obtain ⟨s1, s2, s3, -, s5, s6⟩ := oimp_buf C A kA a hb1
  obtain ⟨d1, d2, d3, -, d5, d6⟩ := oimp_buf C A kA a hb2
  have hlS := (hF b1 s2).1; rw [s3] at hlS
  have hwS := (hF b1 s2).2; rw [s3] at hwS
  have hlD := (hF b2 d2).1; rw [d3] at hlD
  rw [s5] at hi1; rw [d5] at hi2; rw [s6, d6] at hw
  have hw' : ∀ y ∈ ((F src.buf).drop (src.idx.eval kA env)).take (c.eval kA env),
      y < 2 ^ ownW C d.buf := fun y hy =>
    lt_of_lt_of_le (hwS y (List.mem_of_mem_drop (List.mem_of_mem_take hy)))
      (Nat.pow_le_pow_right (by norm_num) hw)
  have hbd : d.idx.eval kA env + c.eval kA env ≤ (F d.buf).length := by rw [hlD]; exact hi2
  rw [run_copy_own C A kA a d src c env F s s1 (by rw [hlS]; exact hi1) d1 hbd hw']
  have hbd' : d.idx.eval kA env + (((F src.buf).drop (src.idx.eval kA env)).take
      (c.eval kA env)).length ≤ (F d.buf).length := le_trans (by simp) hbd
  obtain ⟨u1, u2, u3⟩ := updR_props C kA env F d _ hbd' hw'
  exact good_pure NF ⟨_, rfl, kfits_upd C hF u1 u2, fun x hx => u3 x (by simpa using hx)⟩

theorem good_select_own {d c x y : Ref} {env : String → ℕ} {F : String → List ℕ}
    (hsafe : Safe (oimp C) kA (.select d c x y) env) (hF : KFits C F) :
    SigabaNeo.Circuit.Run.Good NF (OwnRes C s F [d.buf])
      (Node.run (rcircuit C A kA a) kA HB (.select d c x y) env (Eg C F ++ s.prefixed ap)) := by
  obtain ⟨hc1, ha1, hb1⟩ := hsafe
  obtain ⟨bc, hbc, hic⟩ := (bufOK_iff _ _).mp hc1
  obtain ⟨c1, c2, c3, -, c5, -⟩ := oimp_buf C A kA a hbc
  have hlC := (hF bc c2).1; rw [c3] at hlC
  rw [c5] at hic
  have key : ∀ r : Ref, MoveOK (oimp C) kA env r d 1 →
      SigabaNeo.Circuit.Run.Good NF (OwnRes C s F [d.buf])
        ((readRef kA (Eg C F ++ s.prefixed ap) env r 1 : NB (List ℕ)) >>= fun ys =>
          writeRef (rcircuit C A kA a) kA (Eg C F ++ s.prefixed ap) env d ys) := by
    intro r hr
    obtain ⟨b1, hb1, h1⟩ := (bufOK_iff _ _).mp hr
    obtain ⟨b2, hb2, hi1, hi2, hw⟩ := (bufOK_iff _ _).mp h1
    obtain ⟨s1, s2, s3, -, s5, s6⟩ := oimp_buf C A kA a hb1
    obtain ⟨d1, d2, d3, -, d5, d6⟩ := oimp_buf C A kA a hb2
    have hlS := (hF b1 s2).1; rw [s3] at hlS
    have hwS := (hF b1 s2).2; rw [s3] at hwS
    have hlD := (hF b2 d2).1; rw [d3] at hlD
    rw [s5] at hi1; rw [d5] at hi2; rw [s6, d6] at hw
    rw [readRef_Eg C kA F _ env r 1 s1 (by rw [hlS]; exact hi1), pure_bind]
    have hw' : ∀ z ∈ ((F r.buf).drop (r.idx.eval kA env)).take 1, z < 2 ^ ownW C d.buf :=
      fun z hz => lt_of_lt_of_le (hwS z (List.mem_of_mem_drop (List.mem_of_mem_take hz)))
        (Nat.pow_le_pow_right (by norm_num) hw)
    have hbd : d.idx.eval kA env + (((F r.buf).drop (r.idx.eval kA env)).take 1).length ≤
        (F d.buf).length := by
      rw [hlD]; refine le_trans ?_ hi2; simp
    rw [writeRef_rg C A kA a kA F s env d _ d1 hbd hw']
    obtain ⟨u1, u2, u3⟩ := updR_props C kA env F d _ hbd hw'
    exact good_pure NF ⟨_, rfl, kfits_upd C hF u1 u2, fun z hz => u3 z (by simpa using hz)⟩
  rw [Node.run, readRef_Eg C kA F _ env c 1 c1 (by rw [hlC]; exact hic), pure_bind]
  split
  · exact key x ha1
  · exact key y hb1

include hc in
mutual
/-- **A safe node on own buffers does not fail**, keeps the form `Eg C F' ++ s.prefixed ap`, the
fit, and every buffer it does not write. -/
theorem safe_run_own : ∀ (n : Node) (env : String → ℕ) (F : String → List ℕ),
    Safe (oimp C) kA n env → KFits C F →
    SigabaNeo.Circuit.Run.Good NF (OwnRes C s F (writes n))
      (Node.run (rcircuit C A kA a) kA HB n env (Eg C F ++ s.prefixed ap))
  | .call op ps ins outs, env, F, h, hF => by
    simpa [writes] using good_call_own C A kA a s NF hc h hF
  | .seq ns, env, F, h, hF => by
    rw [Node.run_seq]
    simpa [writes] using safe_runAll_own ns env F h hF
  | .loop i n b, env, F, h, hF => by
    obtain ⟨-, hb⟩ := h
    rw [Node.run_loop]
    refine good_foldlM NF _ _ _ (Q := OwnRes C s F (writes (.loop i n b)))
      (fun s' k hk hs' => ?_) ⟨F, rfl, hF, fun _ _ => rfl⟩
    obtain ⟨F1, rfl, hF1, hk1⟩ := hs'
    have hk' : k < n.eval kA env := List.mem_range.mp hk
    refine good_mono NF (fun s'' h2 => ?_) (safe_run_own b (bindVar env i k) F1 (hb k hk') hF1)
    obtain ⟨F2, rfl, hF2, hk2⟩ := h2
    refine ⟨F2, rfl, hF2, fun c hc' => ?_⟩
    rw [hk2 c (by simpa [writes] using hc'), hk1 c hc']
  | .copy d src c, env, F, h, hF => by
    simpa [writes] using good_copy_own C A kA a s NF h hF
  | .select d c x y, env, F, h, hF => by
    simpa [writes] using good_select_own C A kA a s NF h hF
  | .parallel .., _, _, h, _ => by simp [Safe] at h
  | .until .., _, _, h, _ => by simp [Safe] at h
  | .gather .., _, _, h, _ => by simp [Safe] at h
  | .oracle .., _, _, h, _ => by simp [Safe] at h
  | .invoke .., _, _, h, _ => by simp [Safe] at h

theorem safe_runAll_own : ∀ (ns : List Node) (env : String → ℕ) (F : String → List ℕ),
    SafeAll (oimp C) kA ns env → KFits C F →
    SigabaNeo.Circuit.Run.Good NF (OwnRes C s F (writesAll ns))
      (Node.runAll (rcircuit C A kA a) kA HB ns env (Eg C F ++ s.prefixed ap))
  | [], env, F, _, hF => by
    rw [Node.runAll_nil]
    exact good_pure NF ⟨F, rfl, hF, fun _ _ => rfl⟩
  | n :: ns, env, F, h, hF => by
    obtain ⟨hn, hns⟩ := h
    rw [Node.runAll_cons]
    refine good_bind NF (safe_run_own n env F hn hF) fun s1 h1 => ?_
    obtain ⟨F1, rfl, hF1, hk1⟩ := h1
    refine good_mono NF (fun s2 h2 => ?_) (safe_runAll_own ns env F1 hns hF1)
    obtain ⟨F2, rfl, hF2, hk2⟩ := h2
    refine ⟨F2, rfl, hF2, fun c hc' => ?_⟩
    simp only [writesAll, List.mem_append, not_or] at hc'
    rw [hk2 c hc'.2, hk1 c hc'.1]
end

end AdvancedCryptography.ExpLUT.Red.Oracle

end

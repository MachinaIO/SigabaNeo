import PE.ExpLUT.RunRead

/-! Store-level execution of fixed reads and of the short table slice. -/
set_option linter.overlappingInstances false
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace AdvancedCryptography.ExpLUT.Arch.ShortRead
open SigabaNeo SigabaNeo.Circuit

theorem after_given (S κ : ℕ) (u : Word) (ws : List Word) (D : ℕ) :
    (padded D (encodeTuple (given κ :: u :: ws))).drop (2 * envG S κ "Lg" + 1) =
    frameBits u ++ padded D (encodeTuple ws) := by
  simp only [padded, encodeTuple_cons, List.append_assoc]
  rw [← given_len S κ, ← length_frameBits, List.drop_left]

theorem after_key (S κ : ℕ) {u : Word} {L : ℕ} (hu : u.length = L) (w : Word)
    (ws : List Word) (D : ℕ) :
    (padded D (encodeTuple (given κ :: u :: w :: ws))).drop (2 * envG S κ "Lg" + 2 * L + 2) =
    frameBits w ++ padded D (encodeTuple ws) := by
  rw [show 2 * envG S κ "Lg" + 2 * L + 2 = (2 * envG S κ "Lg" + 1) + (2*L+1) by omega,
    ← List.drop_drop, after_given, ← hu, ← length_frameBits, List.drop_left]
  simp only [padded, encodeTuple_cons, List.append_assoc]

theorem after_table {p w c : Word} {M : ℕ} (hl : p.length + w.length = M) (D : ℕ) :
    (frameBits p ++ (frameBits w ++ padded D (encodeTuple [c]))).drop (2*M+2) =
    frameBits c ++ List.replicate D false := by
  rw [← List.append_assoc, ← show (frameBits p ++ frameBits w).length = 2*M+2 by
    simp only [List.length_append, length_frameBits]; omega, List.drop_left]
  simp [padded,encodeTuple_cons,encodeTuple_nil]

def cut (n : ℕ) (v : Word) := FrameRead.decode (v.take (2*n+1))

theorem cut_good {n : ℕ} {w : Word} (h : w.length = n) (r : Word) :
    cut n (frameBits w ++ r) = (true,w) := by
  rw [cut, ← h, ← length_frameBits, List.take_left, FrameRead.decode_frame]

theorem cut_len {n : ℕ} {w r : Word} (hr : 2*n+1 ≤ r.length)
    (h : (cut n (frameBits w ++ r)).1.toNat ≠ 0) : w.length = n := by
  apply (read_exact w r n (by rw [List.length_append]; omega)).mp
  change (cut n (frameBits w ++ r)).1 = true
  cases he : (cut n (frameBits w ++ r)).1 <;> simp [he] at *

def extract (M : ℕ) (v : Word) := field? 2 1 M 0 (v.take (2*M+2))

theorem shift_window {a : Array ℕ} {D i k : ℕ} {v p : Word}
    (ha : Window a D v) (hb : i+k ≤ D) (hs : D ≤ a.size) (hp : (frameBits p).length ≤ a.size) :
    let y := wr a (frameBits p).length ((a.toList.drop i).take k)
    Window (wr y 0 (bitsToNats (frameBits p))) ((frameBits p).length + k)
      (frameBits p ++ v.drop i) := by
  have he := window_bits ha hb
  have hl : ((a.toList.drop i).take k).length = k := by simp; omega
  have htake : (a.toList.take (frameBits p).length).length = (frameBits p).length := by
    rw [List.length_take]
    exact min_eq_left hp
  simp only [Window, wr, List.toList_toArray, List.take_zero, List.nil_append,
    length_bitsToNats, Nat.zero_add, List.append_assoc]
  rw [List.drop_left' htake]
  have app : ∀ x y, natsToBits (x ++ y) = natsToBits x ++ natsToBits y :=
    fun _ _ => List.map_append
  rw [app, app, natsToBits_bitsToNats, List.take_length_add_append,
    List.take_length_add_append, List.take_left' (by rw [length_natsToBits, hl]), he]


section Run

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m) (NF : NoFail m) (hc : ∀ n, NF.P (H.coins n))

include hc in
/-- **A call with one output**, with the value it writes. -/
theorem call1_vals {op : Op} {ps : List Size} {ins : List Ref} {out : Ref} {env : String → ℕ}
    {s : Store} (hsafe : Safe impl κ (.call op ps ins [out]) env) (hs : Fits impl κ env s)
    {Y : List ℕ}
    (hY : ∀ cs, op.component.meaning (ps.map (·.eval κ env))
          ((op.component.inputs.zip ins).map fun q => rdRef κ s env q.2
            (q.1.count.eval 0 (op.component.env (ps.map (·.eval κ env))))) cs = [Y]) :
    Good NF (fun s' => Fits impl κ env s' ∧ (∀ c, c ≠ out.buf → s'.lookup c = s.lookup c) ∧
      ∀ a, s.lookup out.buf = some a → s'.lookup out.buf = some (wr a (out.idx.eval κ env) Y))
      (Node.run impl κ H (.call op ps ins [out]) env s) := by
  refine good_mono NF ?_ (good_call_vals impl κ H NF hc hsafe hs (by simp))
  rintro s' ⟨hs', hk, cs, hv⟩
  refine ⟨hs', fun c hc => hk c (by simpa using hc), fun a ha => ?_⟩
  rw [hY cs] at hv
  obtain ⟨a', ha', h'⟩ := hv (out, Y) (by simp)
  rw [ha] at ha'; cases ha'; exact h'

include hc in
/-- **A copy**, with the value it writes. -/
theorem copy_vals {d src : Ref} {c : Size} {env : String → ℕ} {s : Store}
    (hsafe : Safe impl κ (.copy d src c) env) (hs : Fits impl κ env s) :
    Good NF (fun s' => Fits impl κ env s' ∧ (∀ x, x ≠ d.buf → s'.lookup x = s.lookup x) ∧
      ∀ a, s.lookup d.buf = some a →
        s'.lookup d.buf = some (wr a (d.idx.eval κ env) (rdRef κ s env src (c.eval κ env))))
      (Node.run impl κ H (.copy d src c) env s) := by
  obtain ⟨b1, hb1, h1⟩ := (bufOK_iff _ _).mp hsafe
  obtain ⟨b2, hb2, hi1, hi2, hw⟩ := (bufOK_iff _ _).mp h1
  obtain ⟨a1, ha1, -, haw, hrd⟩ := readRef_fits impl κ (m := m) hs hb1 hi1
  obtain ⟨a2, ha2, hsz2, -⟩ := hs d.buf b2 hb2
  rw [Node.run_copy, hrd, LawfulFailure.pure_eq, pure_bind]
  have hl : d.idx.eval κ env + ((a1.toList.drop (src.idx.eval κ env)).take (c.eval κ env)).length ≤
      a2.size := by
    rw [hsz2]; exact le_trans (by simp) hi2
  have hw' : ∀ y ∈ (a1.toList.drop (src.idx.eval κ env)).take (c.eval κ env),
      y < 2 ^ b2.width.eval κ env := fun y hy =>
    lt_of_lt_of_le (haw y (List.mem_of_mem_drop (List.mem_of_mem_take hy)))
      (Nat.pow_le_pow_right (by norm_num) hw)
  rw [writeRef_eq impl κ ha2 hb2 hl hw', LawfulFailure.pure_eq]
  refine good_pure NF ⟨fits_put impl κ hs hb2 ha2 hl hw', fun x hx => lookup_put_ne' _ _ _ _ hx,
    fun a ha => ?_⟩
  rw [ha2] at ha; cases ha
  rw [lookup_put_self' s _ _ (by rw [ha2]; rfl)]
  simp [rdRef, ha1]

end Run

section Nodes

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (S κ : ℕ) (H : Handler m) (NF : NoFail m) (hc : ∀ n, NF.P (H.coins n))

include hc in
theorem read_step {o : Size} {src flag dst n : String} {s : Store}
    (safe : Safe (explutCircuit S) κ (.call ⟨ReadFrame,ReadFrame.tm⟩ [n]
      [⟨src, ⟨o,[]⟩⟩] [{buf := flag},{buf := dst}]) (envG S κ))
    (hs : Fits (explutCircuit S) κ (envG S κ) s) (hne : flag ≠ dst)
    {a : Array ℕ} (ha : s.lookup src = some a)
    {v : Word} {D i : ℕ} (hv : Window a D v) (hD : D ≤ a.size)
    (hi : o.eval κ (envG S κ) = i) (hb : i + (2 * envG S κ n + 1) ≤ D)
    {y z : Array ℕ} (hy : s.lookup flag = some y) (hyl : y.size = 1)
    (hz : s.lookup dst = some z) (hzl : z.size = envG S κ n) :
    Good NF (fun s' => Fits (explutCircuit S) κ (envG S κ) s' ∧
      (∀ c, c ∉ [flag,dst] → s'.lookup c = s.lookup c) ∧
      s'.lookup dst = some (bitsToNats (cut (envG S κ n) (v.drop i)).2).toArray ∧
      s'.lookup flag = some #[(cut (envG S κ n) (v.drop i)).1.toNat])
      (Node.run (explutCircuit S) κ H (.call ⟨ReadFrame,ReadFrame.tm⟩ [n]
        [⟨src, ⟨o,[]⟩⟩] [{buf := flag},{buf := dst}]) (envG S κ) s) := by
  refine good_mono NF ?_ (good_call_vals (explutCircuit S) κ H NF hc safe hs (by simp [hne]))
  rintro s' ⟨hf,hk,cs,hw⟩
  refine ⟨hf,hk,?_⟩
  let k := 2 * envG S κ n + 1
  let u := (a.toList.drop i).take k
  have hu : u.length = k := by simp [u,k]; omega
  have he : rdRef κ s (envG S κ) ⟨src,⟨o,[]⟩⟩ k = u := by
    simp [rdRef,ha,Index.eval,hi,u]
  have hm : ReadFrame.meaning [envG S κ n] [rdRef κ s (envG S κ) ⟨src,⟨o,[]⟩⟩ k] cs =
      [[(cut (envG S κ n) (v.drop i)).1.toNat],bitsToNats (cut (envG S κ n) (v.drop i)).2] := by
    rw [he]
    change FrameRead.component.meaning [envG S κ n] [fit k u] cs = _
    rw [fit_of_length hu]
    simp only [FrameRead.component,port,List.getD_cons_zero]
    rw [show natsToBits u = _ from window_bits hv hb]
    rfl
  have hl : (cut (envG S κ n) (v.drop i)).2.length = envG S κ n := by
    apply FrameRead.decode_length
    rw [← window_bits hv hb, length_natsToBits]
    exact hu
  change ∀ q ∈ ([({buf := flag} : Ref), {buf := dst}].zip
    (ReadFrame.meaning [envG S κ n] [rdRef κ s (envG S κ) ⟨src,⟨o,[]⟩⟩ k] cs)), _ at hw
  rw [hm] at hw
  simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Index.eval, List.map_nil, List.sum_nil, size_eval_lit,
    Nat.add_zero] at hw
  exact ⟨lookup_full hw.2 hz (by rw [length_bitsToNats,hl,hzl]), lookup_full hw.1 hy hyl⟩

include hc in
/-- The copy uses the old source even when the ranges overlap. The dummy frame is
written afterwards, reading its payload from the same buffer. -/
theorem shift_step {o cnt : Size} {src : String} {s : Store}
    (sc : Safe (explutCircuit S) κ (.copy ⟨src,⟨.add (.mul 2 (.mul "W" "b")) 1,[]⟩⟩
      ⟨src,⟨o,[]⟩⟩ cnt) (envG S κ))
    (sf : Safe (explutCircuit S) κ (.call ⟨Frame,Frame.tm⟩ [.mul "W" "b"]
      [{buf := src}] [{buf := src}]) (envG S κ))
    (hs : Fits (explutCircuit S) κ (envG S κ) s)
    {a : Array ℕ} (ha : s.lookup src = some a)
    {v : Word} {D i k : ℕ} (hv : Window a D v) (hD : D = a.size)
    (hi : o.eval κ (envG S κ) = i) (hk : cnt.eval κ (envG S κ) = k)
    (hb : i + k ≤ D) (hcap : 2 * (envG S κ "W" * envG S κ "b") + 1 + k ≤ D)
    {α : Type} {Q : α → Prop} {f : Store → m α}
    (next : ∀ s', Fits (explutCircuit S) κ (envG S κ) s' →
      (∀ c, c ≠ src → s'.lookup c = s.lookup c) →
      ∀ p : Word, p.length = envG S κ "W" * envG S κ "b" →
      ∀ y, s'.lookup src = some y → y.size = D →
      Window y (2*p.length+1+k) (frameBits p ++ v.drop i) → Good NF Q (f s')) :
    Good NF Q (Node.run (explutCircuit S) κ H (.copy ⟨src,⟨.add (.mul 2 (.mul "W" "b")) 1,[]⟩⟩
      ⟨src,⟨o,[]⟩⟩ cnt) (envG S κ) s >>= fun t =>
      Node.run (explutCircuit S) κ H (.call ⟨Frame,Frame.tm⟩ [.mul "W" "b"]
        [{buf := src}] [{buf := src}]) (envG S κ) t >>= f) := by
  refine good_bind NF (copy_vals (explutCircuit S) κ H NF hc sc hs) fun t ⟨ht,kt,wt⟩ => ?_
  have hw := wt a ha
  simp only [rdRef, ha, getD_some_sf, Index.eval, List.map_nil, List.sum_nil, Nat.add_zero,
    hi, hk, Size.eval, size_eval_lit] at hw
  let n := envG S κ "W" * envG S κ "b"
  let u := (a.toList.drop i).take k
  let y := wr a (2*n+1) u
  change t.lookup src = some y at hw
  let p := natsToBits (fit n (y.toList.take n))
  have hp : p.length = n := by unfold p; rw [length_natsToBits, length_fit]
  have hl : (frameBits p).length = 2*n+1 := by rw [length_frameBits,hp]
  refine good_bind NF (call1_vals (explutCircuit S) κ H NF hc sf ht (Y := bitsToNats (frameBits p))
    ?_) fun s' ⟨hs',ks',ws'⟩ => ?_
  · intro cs
    change Frame.meaning [n] [rdRef κ t (envG S κ) {buf := src} n] cs = _
    rw [show rdRef κ t (envG S κ) {buf := src} n = y.toList.take n by simp [rdRef,hw,Index.eval]]
    rfl
  · have h' := ws' y hw
    change s'.lookup src = some (wr y 0 (bitsToNats (frameBits p))) at h'
    refine next s' hs' (fun c h => (ks' c h).trans (kt c h)) p hp _ h' ?_ ?_
    · have hu : u.length = k := by simp [u]; omega
      change 2*n+1+k ≤ D at hcap
      have hy : y.size = D := (size_wr a (2*n+1) u (by rw [hu]; omega)).trans hD.symm
      rw [size_wr y 0 (bitsToNats (frameBits p)) (by rw [length_bitsToNats, hl]; omega), hy]
    · have hsft := shift_window (p := p) hv hb hD.le (by rw [hl]; unfold n; omega)
      dsimp only at hsft
      rw [hl] at hsft
      rw [hp]
      exact hsft


include hc in
theorem set_length {s : Store}
    (sc : Safe (explutCircuit S) κ (.call ⟨Const,Const.tm⟩ ["Wl",.add (.mul 2 "Lt") 2]
      [] [{buf := "flen"}]) (envG S κ))
    (hs : Fits (explutCircuit S) κ (envG S κ) s) (hb : 2*envG S κ "Lt"+2 < 2^envG S κ "Wl") :
    Good NF (fun s' => Fits (explutCircuit S) κ (envG S κ) s' ∧
      (∀ c, c ≠ "flen" → s'.lookup c = s.lookup c) ∧
      s'.lookup "flen" = some #[2*envG S κ "Lt"+2])
      (Node.run (explutCircuit S) κ H (.call ⟨Const,Const.tm⟩ ["Wl",.add (.mul 2 "Lt") 2]
        [] [{buf := "flen"}]) (envG S κ) s) := by
  obtain ⟨a,ha,hz⟩ := size_of_fits S κ hs (bufsf_flen S)
  refine good_mono NF ?_ (call1_vals (explutCircuit S) κ H NF hc sc hs
    (Y := [(2*envG S κ "Lt"+2) % 2^envG S κ "Wl"]) (fun _ => rfl))
  rintro s' ⟨hf,hk,hw⟩
  refine ⟨hf,hk,?_⟩
  have e := hw a ha
  simp only [Index.eval,List.map_nil,List.sum_nil,Nat.add_zero,size_eval_lit] at e
  rw [Nat.mod_eq_of_lt hb, wr_all _ _ (show [2*envG S κ "Lt"+2].length = a.size from hz.symm)] at e
  exact e

include hc in
theorem field_step {src : String} {s : Store}
    (sf : Safe (explutCircuit S) κ (.call ⟨Field, Field.tm⟩ [.add (.mul 2 "Lt") 2, "Wl", 2, 1, "Lt", 0]
      [{buf := src}, {buf := "flen"}] [{buf := "wT"}, {buf := "flen"}, {buf := "tok"}]) (envG S κ))
    (hs : Fits (explutCircuit S) κ (envG S κ) s)
    {a : Array ℕ} (ha : s.lookup src = some a)
    {v : Word} {D : ℕ} (hv : Window a D v) (hb : 2*envG S κ "Lt"+2 ≤ D) (hd : D ≤ a.size)
    (hl : s.lookup "flen" = some #[2*envG S κ "Lt"+2]) :
    let q := extract (envG S κ "Lt") v
    Good NF (fun s' => Fits (explutCircuit S) κ (envG S κ) s' ∧
      (∀ c, c ∉ ["wT","flen","tok"] → s'.lookup c = s.lookup c) ∧
      s'.lookup "wT" = some ((fieldOut q (envG S κ "Lt") (envG S κ "Wl")).getD 0 []).toArray ∧
      s'.lookup "flen" = some ((fieldOut q (envG S κ "Lt") (envG S κ "Wl")).getD 1 []).toArray ∧
      s'.lookup "tok" = some #[okv q])
      (Node.run (explutCircuit S) κ H (.call ⟨Field, Field.tm⟩ [.add (.mul 2 "Lt") 2, "Wl", 2, 1, "Lt", 0]
        [{buf := src}, {buf := "flen"}] [{buf := "wT"}, {buf := "flen"}, {buf := "tok"}]) (envG S κ) s) := by
  obtain ⟨a1,ha1,hz1⟩ := size_of_fits S κ hs (bufsf_wT S)
  obtain ⟨a3,ha3,hz3⟩ := size_of_fits S κ hs (bufsf_tok S)
  refine good_mono NF ?_ (good_call_vals (explutCircuit S) κ H NF hc sf hs (by decide))
  rintro s' ⟨hf,hk,cs,hw⟩
  refine ⟨hf,hk,?_⟩
  let M := envG S κ "Lt"
  let L := 2*M+2
  have hread : rdRef κ s (envG S κ) {buf := src} L = a.toList.take L := by
    simp [rdRef,ha,Index.eval]
  have hlen : (a.toList.take L).length = L := by simp [L,M]; omega
  have he : natsToBits (a.toList.take L) = v.take L := by
    simpa using window_bits (i := 0) (k := L) hv (by rw [Nat.zero_add]; exact hb)
  have hm : Field.meaning [L,envG S κ "Wl",2,1,M,0]
      [rdRef κ s (envG S κ) {buf := src} L,rdRef κ s (envG S κ) {buf := "flen"} 1] cs =
      fieldOut (extract M v) M (envG S κ "Wl") := by
    rw [field_meaning, hread, rdRef_full (c := 1) hl rfl, fit_of_length hlen, he]
    change fieldOut (field? 2 1 M 0 ((v.take L).take L)) _ _ = _
    rw [List.take_take,min_self]
    rfl
  have hpv : ([.add (.mul 2 "Lt") 2, "Wl", 2, 1, "Lt", 0] : List Size).map
      (·.eval κ (envG S κ)) = [L,envG S κ "Wl",2,1,M,0] := rfl
  have hxs : (Field.inputs.zip [({buf := src} : Ref),{buf := "flen"}]).map (fun q =>
      rdRef κ s (envG S κ) q.2 (q.1.count.eval 0 (Field.env [L,envG S κ "Wl",2,1,M,0]))) =
      [rdRef κ s (envG S κ) {buf := src} L,rdRef κ s (envG S κ) {buf := "flen"} 1] := rfl
  rw [hpv,hxs,hm] at hw
  change a1.size = M at hz1
  unfold M at hw hz1
  generalize extract (envG S κ "Lt") v = q at hw ⊢
  cases q <;>
    simp only [fieldOut, List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, Index.eval, List.map_nil, List.sum_nil, size_eval_lit,
      Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ] at hw ⊢
  all_goals
    exact ⟨lookup_full hw.1 ha1 (by simp [zeros,hz1]), lookup_full hw.2.1 hl rfl,
      lookup_full hw.2.2 ha3 hz3⟩

end Nodes

end AdvancedCryptography.ExpLUT.Arch.ShortRead

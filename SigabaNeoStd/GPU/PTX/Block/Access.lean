import SigabaNeoStd.GPU.PTX.Block.Lane

namespace PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

variable {T : Type} {P : Machine T} {t : T} {R W : Loc → Prop} {M N : Mem}
  {s : Thread} {e : Env Reg Loc} {sp : Win} {w addr : ℕ} {v : ℕ}
  {dst : Reg} {a b : Src Reg} {ls : List Loc}

/-- A checked scalar access, including alignment, bounds, and byte order. -/
def Load (e : Env Reg Loc) (R : Loc → Prop) (M : Mem) (sp : Win) (w addr v : ℕ) : Prop :=
  ∃ ls, e.elems sp w 1 addr = some [ls] ∧ ls.length = w ∧
    (∀ l ∈ ls, R l) ∧ v < 2^(8*w) ∧
    ∀ j l, ls[j]? = some l → M l = .num (bits v (8*j) 8)

def Store (e : Env Reg Loc) (N : Mem) (sp : Win) (w addr v : ℕ) (W : Loc → Prop) : Prop :=
  ∃ ls, e.elems sp w 1 addr = some [ls] ∧ ls.length = w ∧ ls.Nodup ∧
    (∀ l, W l ↔ l ∈ ls) ∧
    ∀ j l, ls[j]? = some l → N l = .num (bits (v % 2^(8*w)) (8*j) 8)

private theorem mapped {f : ℕ → Loc} {j : ℕ} {l : Loc}
    (he : ((List.range w).map f)[j]? = some l) : j < w ∧ f j = l := by
  have hj := (List.getElem?_eq_some_iff.mp he).1
  simp only [List.length_map, List.length_range] at hj
  simpa only [List.getElem?_map,List.getElem?_range hj,Option.map_some,Option.some.injEq]
    using (show j < w ∧ ((List.range w).map f)[j]? = some l from ⟨hj,he⟩)

theorem Load.of_map {f : ℕ → Loc} (he : e.elems sp w 1 addr = some [(List.range w).map f])
    (hr : ∀ j < w, R (f j)) (hv : v < 2^(8*w))
    (hm : ∀ j < w, M (f j) = .num (bits v (8*j) 8)) :
    Load e R M sp w addr v := by
  refine ⟨_,he,by simp, ?_,hv,?_⟩
  · intro l hl
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
    exact hr _ (List.mem_range.mp hj)
  · intro j l hl
    obtain ⟨hj,rfl⟩ := mapped hl
    exact hm _ hj

theorem Store.of_map {f : ℕ → Loc} (he : e.elems sp w 1 addr = some [(List.range w).map f])
    (hinj : Function.Injective f) (hw : ∀ l, W l ↔ ∃ j < w, l = f j)
    (hm : ∀ j < w, N (f j) = .num (bits (v % 2^(8*w)) (8*j) 8)) :
    Store e N sp w addr v W := by
  refine ⟨_,he,by simp,List.nodup_range.map hinj, ?_,?_⟩
  · intro l
    rw [hw, List.mem_map]
    simp only [List.mem_range,eq_comm (a := l)]
  · intro j l hl
    obtain ⟨hj,rfl⟩ := mapped hl
    exact hm _ hj

private theorem read_only {m m' : Mem} {val : Val}
    (h : Transfer m ⟨[[.acc ⟨ls,.read .weak .ret val⟩]],[]⟩ m')
    (hv : v < 2 ^ (8 * ls.length))
    (hm : ∀ j l, ls[j]? = some l → m l = .num (bits v (8*j) 8)) :
    val = .num v ∧ m' = m := by
  cases h with
  | memory h =>
    cases h with
    | load hu read last =>
      cases last
      refine ⟨congrArg _ (eq_of_bits_eight hu hv ?_),rfl⟩
      intro j hj
      have he := List.getElem?_eq_getElem hj
      exact Val.num.inj ((read _ _ he).symm.trans (hm _ _ he))

theorem Lane.load (hf : s.fault = false)
    (hc : (P.env t).code[s.pc]? = some (none, .ld .weak sp w [dst] a))
    (ha : s.val (P.env t) a = some addr)
    (hr : Load (P.env t) R M sp w addr v) :
    Lane P t R M N s (s.set dst v).adv blank := by
  obtain ⟨ls,he,hl,hw,hv,hread⟩ := hr
  have step := ptx_step_ld hf hc ha he hv
  refine Lane.single (fun sc => by cases sc <;> simp [reached,hc]) step.1
    (by simpa [fits,recRead,within] using hw) fun m hm => ?_
  rw [← hl] at hv
  have rd : ∀ j l, ls[j]? = some l → m l = .num (bits v (8*j) 8) := by
    intro j l h
    exact (hm _ (hw _ (List.mem_of_getElem? h))).symm.trans (hread _ _ h)
  refine ⟨⟨_,.memory (.load hv rd .nil)⟩, ?_⟩
  intro r z b hz hb
  obtain ⟨u,rfl,hu⟩ := step.2 _ _ hz
  obtain ⟨rfl,rfl⟩ := read_only hb hv rd
  exact ⟨rfl,hu rfl,fun _ _ => rfl,fun _ h => h.elim⟩

theorem Lane.store (hf : s.fault = false)
    (hc : (P.env t).code[s.pc]? = some (none, .st .weak sp w a [b]))
    (ha : s.val (P.env t) a = some addr)
    (hb : s.val (P.env t) b = some v)
    (hw : Store (P.env t) N sp w addr v W) : Lane P t R M N s s.adv W := by
  obtain ⟨ls,he,_,nd,ok,put⟩ := hw
  have step := ptx_step_st hf hc ha hb he
  refine Lane.single (fun sc => by cases sc <;> simp [reached,hc]) step.1
    (by simp [fits,recWrite,within,ok]) fun m _ =>
      ⟨⟨_,.memory (.store nd .nil)⟩, ?_⟩
  intro r z u hz hu
  obtain ⟨rfl,rfl⟩ := step.2 _ _ hz
  cases hu with
  | memory h =>
    cases h with
    | store _ h =>
      cases h
      refine ⟨rfl,rfl,fun l hn => ?_,fun l hl => ?_⟩
      · simp [upd,mt (ok l).mpr hn]
      · have h := (ok l).mp hl
        rw [upd,ite_eq_left h]
        exact put _ _ (List.getElem?_idxOf h)

end PtxSym.Block

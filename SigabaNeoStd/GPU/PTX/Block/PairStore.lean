import SigabaNeoStd.GPU.PTX.Block.Sends
import SigabaNeoStd.GPU.PTX.Block.PairWords
import SigabaNeoStd.GPU.PTX.Block.Paint

/-! # Vector and scalar stores into the same consecutive words -/

namespace PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

namespace Word
variable {M : Mem} {k b a w v : ℕ} {e : Env Reg Loc} {sp : Win}

theorem At.store (h : At M k b w v) (loc : e.elems sp w 1 a = some [heapBytes k b w]) :
    Store e M sp w a v (bytes k b w) := by
  refine Store.of_map (f:=fun j => .heap k (b+j)) loc
    (fun _ _ eq => Nat.add_left_cancel (Loc.heap.inj eq).2) (fun _ => Iff.rfl) ?_
  rw [Nat.mod_eq_of_lt h.1]
  exact h.2

theorem At.writeCons {ls : List (List Loc)} {us : List UInt64} {u : UInt64}
    (h : At M k b w u.toNat) (rest : Writes M w ls us) :
    Writes M w (heapBytes k b w::ls) (u::us) := by
  refine .cons (by simp [heapBytes]) (List.nodup_range.map
    (by intro i j eq; exact Nat.add_left_cancel (Loc.heap.inj eq).2)) ?_ rest
  intro j l get
  rw [heapBytes,List.getElem?_map] at get
  obtain ⟨i,hi,rfl⟩ := Option.map_eq_some_iff.mp get
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hi
  rw [Nat.mod_eq_of_lt h.1]
  simpa using h.2 j (by simpa using lt)

theorem adjacent {l : Loc} :
    bytes k b w l ∨ bytes k (b+w) w l ↔ bytes k b (w*2) l := by
  constructor
  · rintro (⟨j,hj,rfl⟩|⟨j,hj,rfl⟩)
    · exact ⟨j,by omega,rfl⟩
    · exact ⟨w+j,by omega,by rw [Nat.add_assoc]⟩
  · rintro ⟨j,hj,rfl⟩
    by_cases h : j < w
    · exact Or.inl ⟨j,h,rfl⟩
    · exact Or.inr ⟨j-w,by omega,by congr 1; omega⟩

theorem writePair {u v : UInt64} (low : At M k b w u.toNat) (high : At M k (b+w) w v.toNat)
    (loc : e.elems sp (w*2) 1 a = some [heapBytes k b (w*2)]) :
    WriteVector e M sp w a [u,v] (bytes k b (w*2)) := by
  refine ⟨_,pair_elems loc,low.writeCons (high.writeCons .nil),fun p => ?_⟩
  rw [← adjacent]
  simp only [bytes,heapBytes,List.flatten_cons,List.flatten_nil,List.mem_append,List.mem_map,
    List.mem_range,List.not_mem_nil,or_false,eq_comm]

theorem atPaint {f : ℕ → ℕ} {select : ℕ → Bool} {i : ℕ}
    (sel : select i) (lim : f i < 2^(8*w)) :
    At (paint M k b w select f) k (b+w*i) w (f i) := by
  refine ⟨lim,fun j hj => ?_⟩
  rw [← paint_eq sel _ (by exact ⟨j,hj,rfl⟩),hit _ _ _ _ _ hj]

end Word

namespace Scalar
variable {T : Type} {P : Machine T} {t : T} {M N : Mem} {R W U : Loc → Prop}
  {s v y z : Thread} {pc : ℕ} {rs : Bindings}

theorem Sends.single {sp : Win} {w addr n : ℕ} {ptr val : Src Reg}
    (inst : (P.env t).code[v.pc]? = some (none,.st .weak sp w ptr [val]))
    (ha : v.val (P.env t) ptr = some addr) (hv : v.val (P.env t) val = some n)
    (store : Store (P.env t) N sp w addr n W)
    (next : v.pc+1 = pc) (regs : holds v.adv rs) :
    Sends P t W M N v (point pc rs) := by
  intro s live
  refine ⟨_,Lane.store live.safe ?_ (live.src ha) (live.src hv) store,live.adv.cut next regs⟩
  rw [live.pc]; exact inst

theorem Sends.follow (h : Sends P t W M N v y) (g : Sends P t U M N y z) :
    Sends P t (fun l => W l ∨ U l) M N v z := by
  intro s live
  obtain ⟨_,a,ha⟩ := h _ live
  obtain ⟨u,b,hb⟩ := g _ ha
  exact ⟨u,a.append b (fun _ _ x => x.elim),hb⟩

theorem Sends.adjacent {w b k : ℕ}
    (h : Sends P t (bytes k b w) M N v y)
    (g : Sends P t (bytes k (b+w) w) M N y z) :
    Sends P t (bytes k b (w*2)) M N v z := by
  have eq : (fun l => bytes k b w l ∨ bytes k (b+w) w l) = bytes k b (w*2) :=
    funext fun _ => propext Word.adjacent
  exact eq ▸ h.follow g

theorem Through.send (h : Through P t R blank M v M y) (g : Sends P t W M N y z)
    (live : Live s v) : ∃ u, Lane P t R M N s u W ∧ Live u z := by
  obtain ⟨_,a,ha⟩ := h.receive live N
  obtain ⟨u,b,hb⟩ := g _ ha
  exact ⟨u,a.before (Spec.inputs b (fun _ x => x.elim)),hb⟩

end Scalar
end PtxSym.Block

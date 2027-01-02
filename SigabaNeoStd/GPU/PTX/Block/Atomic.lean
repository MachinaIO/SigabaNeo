import SigabaNeoStd.GPU.PTX.Block.MaximumLocal
import SigabaNeoStd.GPU.PTX.Block.Scatter

/-! # Proofs of scalar paths containing an atomic maximum -/

namespace PtxSym.Block.Scalar

open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

variable {T : Type} {P : Machine T} {t : T} {s z u : Thread} {α : Type}
  [SemilatticeSup α] [OrderBot α] {w : Maximum.Target α} {R W : Loc → Prop} {M N L : Mem} {a b : α}

/-- Only the maximum contributed by the path is recorded. The old value
is allowed to vary at each occurrence of an atomic instruction. -/
def Atomic (P : Machine T) (t : T) (w : Maximum.Target α) (R W : Loc → Prop)
    (M : Mem) (s : Thread) (N : Mem) (z : Thread) (a : α) :=
  ∀ x, Live x s → Maximum.Local P t w R W N (fun y => Live y z) M x a

theorem Through.atomic (h : Through P t R W M s N z) :
    Atomic P t w R W M s N z ⊥ := by
  intro x live
  obtain ⟨_,seg,post⟩ := h _ live
  exact .step seg (.done post)

theorem Atomic.chain (h : Atomic P t w R W M s N z a)
    (k : Atomic P t w R W N z L u b) : Atomic P t w R W M s L u (a ⊔ b) :=
  fun x live => (h x live).bind k

theorem Through.before (h : Through P t R W M s N z)
    (k : Atomic P t w R W N z L u b) : Atomic P t w R W M s L u b := by
  simpa only [bot_sup_eq] using h.atomic.chain k

theorem Atomic.step (h : Atomic P t w R W M s N z a)
    (k : Through P t R W N z L u) : Atomic P t w R W M s L u a := by
  simpa only [sup_bot_eq] using h.chain k.atomic

theorem Atomic.issueField (p : Maximum.Field w) {v : ℕ} {dest : Reg} {ptr src : Src Reg} {sp : Win} {i pc : ℕ} {rs : Bindings}
    (inst : (P.env t).code[s.pc]? = some (none,p.word.instr dest ptr src sp))
    (hp : s.val (P.env t) ptr = some i) (hs : s.val (P.env t) src = some v)
    (hv : v < 2^(8*p.word.n))
    (addr : (P.env t).bytes sp p.word.n p.word.n i = some p.word.locs)
    (next : s.pc+1 = pc) (carry : ∀ old : Fin (2^(8*p.word.n)), holds (s.set dest old.val).adv rs) :
    Atomic P t w R W M s M (point pc rs) (p.value v) := by
  intro x live
  rw [← sup_bot_eq (p.value v)]
  apply Maximum.Local.atom p live.safe (by rw [live.pc]; exact inst) (live.src hp) (live.src hs) hv addr
  exact fun old => .done (((live.update _ _).adv).cut next (carry old))

theorem Atomic.issue {w : Maximum.Word} {a : ℕ} {dest : Reg} {ptr src : Src Reg} {sp : Win} {i pc : ℕ} {rs : Bindings}
    (inst : (P.env t).code[s.pc]? = some (none,w.instr dest ptr src sp))
    (hp : s.val (P.env t) ptr = some i) (hs : s.val (P.env t) src = some a)
    (hv : a < 2^(8*w.n))
    (addr : (P.env t).bytes sp w.n w.n i = some w.locs)
    (next : s.pc+1 = pc) (carry : ∀ old : Fin (2^(8*w.n)), holds (s.set dest old.val).adv rs) :
    Atomic P t w R W M s M (point pc rs) a :=
  Atomic.issueField w.field inst hp hs hv addr next carry

theorem Atomic.exit (h : Atomic P t w R W M s N z a) (live : Live u s)
    {C : List PInstr} {path : Route} (code : (P.env t).code = C)
    (work : follow (P.env t) C R W (fun m q => m = L ∧ q.pc = C.length) path N z) :
    Maximum.Local P t w R W L (Maximum.halt P t) M u a := by
  rw [← sup_bot_eq a]
  refine (h _ live).bind ?_
  intro x hx
  obtain ⟨_,seg,stop⟩ := retire hx code work
  exact .step seg (.done stop)

end PtxSym.Block.Scalar

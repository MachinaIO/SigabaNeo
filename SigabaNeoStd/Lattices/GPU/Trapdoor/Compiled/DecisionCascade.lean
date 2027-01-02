import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionLoad

/-! # Induction over every active plane of either decision kernel -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec


set_option maxRecDepth 32768
set_option maxHeartbeats 5300000


def stable (l : Loc) := Word.Param l ∨ ∃ k i, l = .heap k i
def inputs (l : Loc) := stable l ∨ area 0 l

theorem stable_no (c : ℕ) (l : Loc) (h : area c l) : ¬stable l := by
  obtain ⟨_,e⟩ := h
  obtain ⟨_,_,rfl⟩ := owns e
  rintro (⟨_,_,h⟩|⟨_,_,h⟩) <;> cases h

theorem fixed (v : ℕ → ℤ) (M : Mem) (l : Loc) (h : stable l) :
    install 1 (fun _ => v) M l = M l := by
  rcases h with ⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> rfl

def Context.total (c : Context) (s : Shape) (f : ℕ → ℕ → ℤ) (seed : ℕ) : ℕ → ℕ
  | 0 => seed
  | j+1 => c.mode.update c.scale j (c.total s f seed j) (Reduction.block (subtotal s.tiles (f j)))

def snapshot (s : Shape) (f : ℕ → ℕ → ℤ) (j : ℕ) (M : Mem) :=
  install 1 (fun _ => subtotal s.tiles (f j)) M

structure Source (c : Context) (s : Shape) (f : ℕ → ℕ → ℤ) (seed : ℕ) (P : Machine Id) : Prop where
  valid : s.Valid
  dev : Device P c.mode.code
  address : c.work < 2^64
  scale : c.scale ≤ 37
  limit : c.count ≤ c.mode.atSite 3 11
  refill : c.mode = .refill → c.count = 11
  beginAt : ∀ t, ∃ z, Lane P t stable P.init P.init (P.env t).start z blank ∧
    Scalar.Live z (c.mode.loop c.work c.count 0 seed t.2.val)
  partials : ∀ j < c.count, ∀ t, Fetch s c.work j (f j) (P.env t) stable P.init
  shift : ∀ t, c.mode = .first →
    Load (P.env t) stable P.init (.sp .param) 4 262168 c.scale

variable {c : Context} {P : Machine Id} {s : Shape} {f : ℕ → ℕ → ℤ}
    {seed j : ℕ} {t : Id} {z : Thread}

def after (c : Context) (s : Shape) (f : ℕ → ℕ → ℤ) (seed j : ℕ) :=
  exit c.mode c.work c.count j (c.total s f seed j) (subtotal s.tiles (f j))

theorem Source.count (b : Source c s f seed P) : c.count ≤ 11 := by
  have h := b.limit
  exact h.trans (by cases c.mode <;> decide)

theorem Source.next (b : Source c s f seed P) (hj : j < c.count)
    (hz : after c s f seed j t z) (M N : Mem) (hm : ∀ l, stable l → M l = P.init l) :
    ∃ u, Lane P t (leader stable t) M N z u blank ∧
      Scalar.Live u (if j+1 < c.count then
        c.mode.loop c.work c.count (j+1) (c.total s f seed (j+1)) t.2.val else
        c.mode.done c.work c.count (c.total s f seed (j+1)) t.2.val) := by
  obtain ⟨y,hy,eq⟩ := hz
  have live := result_wire b.address b.count (hj.trans_le b.count) t.2.isLt hy
  let x := c.total s f seed j
  have inc : ∃ w, Lane P t (leader stable t) M N z w blank ∧ Scalar.Live w
      (c.mode.increment c.work c.count j (c.total s f seed (j+1)) t.2.val) := by
    rw [Context.total]
    unfold leader
    split
    next ht =>
      have e := eq ht
      rw [ht,e] at live
      rw [ht]
      obtain ⟨w,p,hw⟩ := addLeader (N:=N) (b.dev.code t) (b.shift t) b.scale
        (hj.trans_le b.limit) c.work c.count x _ _ live
      exact ⟨w,p.toSpec rfl rfl hm (fun _ h => h.elim),hw⟩
    next ht =>
      exact addOther (b.dev.code t) t.2.isLt ht c.work c.count j x _ y _ live
  obtain ⟨w,p,hw⟩ := inc
  obtain ⟨u,q,hu⟩ := advance (M:=M) (N:=N) (R:=leader stable t) (b.dev.code t)
    b.count b.refill hj c.work _ _ _ hw
  exact ⟨u,p.before q,hu⟩

theorem Source.reduce (b : Source c s f seed P) (hj : j < c.count) :
    ∃ g : Files 1, Block.Spec P (blockOf zero) 2 inputs (area 0) (initial P)
        ⟨g,snapshot s f j P.init⟩ ∧
      Pass.Ready P zero ⟨g,snapshot s f j P.init⟩ (area 0) (after c s f seed j) := by
  induction j with
  | zero =>
    have start : Pass.Ready P zero (initial P) stable (fun t z => z = (P.env t).start) :=
      fun w => ⟨_,(PtxSym.Block.Warp.Segment.refl P (warpOf zero w) (initial P)).inputs (fun _ e => e.elim),
        fun _ _ => ⟨_,Lane.nil _,rfl⟩⟩
    have enter : ∀ t, blockOf zero t → ∀ z, z = (P.env t).start →
        ∃ w, Lane P t stable P.init P.init z w blank ∧ Abs w c.mode.partials.pc
          (Pass.liveAt c.mode.partials (subtotal s.tiles (f 0) t.2.val)
            (c.mode.frame c.work c.count 0 seed) t.2.val) := by
      rintro t _ _ rfl
      obtain ⟨z,r,hz⟩ := b.beginAt t
      obtain ⟨w,p,hw⟩ := fetchLane (b.dev.code t) b.valid (b.partials 0 hj t) b.address b.count
        (hj.trans_le b.count) t.2.isLt hz
      exact ⟨w,r.before p,hw⟩
    obtain ⟨g,p,e⟩ := plane b.dev (hj.trans_le b.count) (fun _ => stable_no)
      start enter (installed (fun _ => subtotal s.tiles (f 0)) P.init zero)
    exact ⟨g,p.inputs (fun _ => Or.inl),e⟩
  | succ j ih =>
    obtain ⟨g,r,hg⟩ := ih (by omega)
    let M := snapshot s f j P.init
    have hm : ∀ l, stable l → M l = P.init l := fixed _ _
    have enter : ∀ t, blockOf zero t → ∀ z, after c s f seed j t z →
        ∃ w, Lane P t inputs M M z w blank ∧ Abs w c.mode.partials.pc
          (Pass.liveAt c.mode.partials (subtotal s.tiles (f (j+1)) t.2.val)
            (c.mode.frame c.work c.count (j+1) (c.total s f seed (j+1))) t.2.val) := by
      intro t _ z hz
      obtain ⟨u,p,hu⟩ := b.next (by omega) hz M M hm
      rw [ite_eq_left hj] at hu
      obtain ⟨w,q,hw⟩ := fetchLane (b.dev.code t) b.valid (b.partials _ hj t) b.address b.count
        (hj.trans_le b.count) t.2.isLt hu
      have pre : Lane P t stable M M z u blank := p.read (fun _ h => (only_leader h).2)
      have post : Lane P t stable M M u w blank := q.toSpec rfl rfl hm (fun _ h => h.elim)
      exact ⟨w,(pre.before post).read (fun _ => Or.inl),hw⟩
    obtain ⟨u,p,e⟩ := plane b.dev (hj.trans_le b.count) (fun h => by omega)
      (hg.inputs (S:=inputs) (fun _ => Or.inr)) enter
      (installed (fun _ => subtotal s.tiles (f (j+1))) P.init zero)
    exact ⟨u,r.overwrite p (fun l h hn => (hm l (h.resolve_right hn)).symm),e⟩


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

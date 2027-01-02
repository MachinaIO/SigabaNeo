import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteLoop

/-! # One row from launch registers to termination -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Warp64 Ballot

set_option maxRecDepth 24576
set_option maxHeartbeats 4300000


variable {p : Plan} {heap : List Alloc} {M N : Mem} {x : State p.Id} {s z : Thread}
  {u : p.Id} {a : Round p} {i j k n : ℕ} {r : Round.Result} {tape : WordTape} {l : Loc}
  {R W : WriteSet}


variable {cap : ℕ} {report : p.Id → ℕ} {H J : (p.Id → Thread) → Prop}


namespace Plan
variable {seed : ℕ}

def rowReport (p : Plan) (tape : WordTape) (k : ℕ) := (p.row tape k).status

def reportLane (p : Plan) (tape : WordTape) (t : p.Id) :=
  if Warp64.row t < p.s.warps then contribution t (p.rowReport tape (Warp64.row t)) else 0

def flag (p : Plan) (tape : WordTape) (seed : ℕ) := Word.worst seed p.s.warps (p.rowReport tape)

theorem enough (h : p.s.Valid) : 0 < p.s.warps ∧ p.s.warps ≤ 2*p.blocks := by
  have := h.coords_range
  have := (p.capacity h).1
  unfold warps
  omega

theorem report_le (p : Plan) (tape : WordTape) (seed : ℕ) (t : p.Id) :
    p.reportLane tape t ≤ p.flag tape seed := by
  unfold reportLane contribution
  split
  · rename_i h
    split
    · exact (Finset.le_sup (f:=p.rowReport tape) (Finset.mem_range.mpr h)).trans
        (le_max_right ..)
    · exact Nat.zero_le _
  · exact Nat.zero_le _

theorem flag_lt (h : p.s.Valid) (tape : WordTape) (hs : seed < 2^32) :
    p.flag tape seed < 2^32 :=
  Word.worst_lt (enough h).1 hs
    (fun k _ => (Round.run_status _ _).trans_lt (by decide : 1 < 2^32))

theorem exact_max (h : p.s.Valid) (tape : WordTape) (seed : ℕ) :
    ∃ t, max seed (p.reportLane tape t) = p.flag tape seed := by
  obtain ⟨k,m,e⟩ := Finset.exists_mem_eq_sup (Finset.range p.s.warps)
    ⟨0,Finset.mem_range.mpr (enough h).1⟩ (p.rowReport tape)
  have hk := Finset.mem_range.mp m
  obtain ⟨t,ht,zero⟩ := obtain_lane (hk.trans_le (enough h).2) (by decide : 0 < 32)
  refine ⟨t,?_⟩
  unfold members at ht
  simp only [flag,Word.worst,reportLane,ht,ite_eq_left hk,contribution,zero,ite_true,e]

def FromStart (p : Plan) (heap : List Alloc) (y : p.Id → Thread) :=
  y = (Block.initial (p.prog heap)).thread

theorem prefixPath {b : p.Id → Thread} (f : Input p heap tape M)
    (go : ∀ t, members k t → let P := p.prog heap
      Through P t Word.Param blank P.init (p.header k t) P.init (b t)) :
    Pending p heap k blank M (fun t s => Scalar.Live s (b t))
      (Block.initial (p.prog heap)).thread := by
  refine ⟨_,Owners.none _,fun t ht => ?_⟩
  have a := arguments f.valid f.placed f.regions t
  have path := (boot f.valid ht (W:=blank) (fun _ h => h) a).chain (go t ht)
  obtain ⟨y,r,h⟩ := path.receive (Scalar.Live.refl rfl) M
  have q : Lane (p.prog heap) t Word.Param M M (((p.prog heap).env t).start) y blank :=
    r.toSpec rfl rfl (fun l m => (f.args l m).symm) (fun _ _ => rfl)
  exact ⟨y,q.read (fun _ => Or.inl),h⟩

theorem warp (f : Input p heap tape M) (hk : k < 2*p.blocks)
    (out : p.Filled M k 0 (p.row tape k)) (seed : ℕ) :
    Settled p heap (p.flag tape seed) (p.reportLane tape) k 0 M (p.FromStart heap) := by
  by_cases active : k*128 < p.s.coords
  · have hv : (p.initial tape k).Valid :=
      ⟨active,f.valid.sampling.whiteRounds,Nat.zero_le _,by
        change 0 < p.need k; unfold need; omega⟩
    have bounds : Report p (p.flag tape seed) (p.reportLane tape) k (p.row tape k).status := by
      intro t ht
      refine ⟨?_,p.report_le tape seed t⟩
      unfold members at ht
      rw [reportLane,ht,ite_eq_left ((p.active k).mp active)]
      rfl
    have h : p.s.sampling.whiteRounds-1+1 = p.s.sampling.whiteRounds :=
      Nat.sub_add_cancel f.valid.sampling.whiteRounds
    have ready := Round.allRounds (a:=p.initial tape k) (n:=p.s.sampling.whiteRounds-1)
      f hv hk (j:=0) le_rfl (by change 0+_+1 = _; omega)
      (by rw [h]; exact out) (cap:=p.flag tape seed) (report:=p.reportLane tape)
      (by rw [h]; exact bounds)
    apply ready.map
    rintro y rfl
    have eq : p.span k 0 0 = blank := by
      ext l
      exact ⟨fun ⟨_,_,hi,_⟩ => (Nat.not_lt_zero _ hi).elim,False.elim⟩
    change Pending p heap k (p.span k 0 0) M
      (fun t s => Scalar.Live s ((p.initial tape k).top t)) _
    rw [eq]
    exact prefixPath f (fun t ht => enter f.valid ht active
      (arguments f.valid f.placed f.regions t) (fun _ => id) tape)
  · have bounds : Report p (p.flag tape seed) (p.reportLane tape) k 0 := by
      intro t ht
      refine ⟨?_,p.report_le tape seed t⟩
      unfold members at ht
      rw [reportLane,ht,ite_eq_right (mt (p.active k).mpr active)]
      simp [contribution]
    apply (finishRow bounds).map
    rintro y rfl
    have eq : p.remaining k 0 = blank := by
      ext l
      exact ⟨fun ⟨i,_,hi,_⟩ => active (by have := (p.before hi).1; omega),False.elim⟩
    rw [eq]
    exact prefixPath f (fun t ht => outside f.valid ht (not_lt.mp active))

end Plan


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White

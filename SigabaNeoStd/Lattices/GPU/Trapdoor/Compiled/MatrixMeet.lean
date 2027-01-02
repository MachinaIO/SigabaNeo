import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixShared

/-! # All four slices arrive at the CTA barrier -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform

set_option maxRecDepth 16384
set_option maxHeartbeats 3600000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Lanes}
  {i j k p : ℕ} {M N : Mem} {e : Env Reg Loc} {R : Loc → Prop}

def rowBytes (a : Fin 256) := (xLane a <<< 3)%2^32
def sharedPtr (a : Fin 256) := ((1024+(yLane a <<< 9)%2^32)%2^32+rowBytes a)%2^32

namespace Frame
variable (b : Plan) (d : Job) (t : b.Lanes)

def keeping : Bindings :=
  (524,yLane t.2)::(523,on b t)::(526,1024)::(528,rowBytes t.2)::
    (63,d.part b t.1 t.2)::selected b d t

def barrier (k : ℕ) := point k (keeping b d t)
end Frame

theorem writePartial (u : Setup b d heap t.1) (a : Middle b d heap t.1 M) :
    let P := b.prog heap
    ∃ z, Lane P t (d.input b t.1) P.init M (P.env t).start z (cell t.1 t.2) ∧
      Live z (Frame.barrier b d t 703) := by
  let P := b.prog heap
  have params := u.first (t:=t)
  obtain ⟨lt,go⟩ := slice (t:=t) u
  have addr : Through P t (d.input b t.1) blank P.init (Frame.sum b d t (d.part b t.1 t.2))
      P.init (point 702 ((529,sharedPtr t.2)::Frame.keeping b d t)) := by
    have eq : both (ltU 64 ((IntOp.wide (b.x t.1) 64+extend (xLane t.2))%2^64) b.n)
        (ltU 64 (b.row t.1) b.rows) = on b t := by rw [atCoeff u.valid,activeFlag u.valid]
    have win : (P.env t).window+1024 = 1024 := by
      change (b.call heap).clusters.rank t.1 * Lachesis.PTX.ctaSharedWindow + 1024 = 1024
      rw [rank_zero _ rfl,Nat.zero_mul]
    have e : (((P.env t).window+1024+(yLane t.2 <<< 9)%2^32)%2^32+rowBytes t.2)%2^32 =
        sharedPtr t.2 := by rw [win]; rfl
    refine through (C:=raw_matrix_mul_kernel.body) (path:=.block 17 [.load b.n,.load b.rows] .stop) rfl ?_
    exact path%[5,Word.load_param params.n Job.allow [],1,Word.load_param params.rows Job.allow [],
      9,rfl,rfl,congrArg some e,rfl,congrArg some eq,congrArg some win,kept% 11]
  refine (go.chain addr).send ?_ (Live.refl rfl)
  exact Sends.single (ptr:=.disp 529 32 0) (val:=.reg 63) rfl (congrArg some (atCell t.2))
    rfl (a.2.write t.2.isLt (location t t.2.isLt) (Nat.mod_eq_of_lt lt).symm) rfl (kept% 14)

theorem firstHalf (u : Setup b d heap c) (a : Middle b d heap c M) :
    let P := b.prog heap
    ∃ f : b.Lanes → Thread, Spec P (blockOf c) 2 (d.input b c) (area c)
      (initial P) ⟨f,M⟩ ∧ ∀ k, Live (f (c,k)) (Frame.barrier b d (c,k) 704) := by
  let P := b.prog heap
  obtain ⟨f,go,live⟩ := commonReads (P:=P) (c:=c) (C:=raw_matrix_mul_kernel.body)
    (R:=d.input b c) (W:=area c) (x:=initial P) (M:=M) (fun _ => rfl) rfl (fun _ => rfl)
    (fun k => cell c k) (fun _ => ⟨fun ⟨k,hk,w⟩ => ⟨⟨k,hk⟩,w⟩,fun ⟨k,w⟩ => ⟨_,k.isLt,w⟩⟩)
    (fun _ h => area_read h) (fun _ _ _ x y => Fin.ext (SharedArray.sameCell x y).2)
    (fun k z => Live z (Frame.barrier b d (c,k) 703))
    (fun k => writePartial (t:=(c,k)) u a)
    (fun k z h => .inr ⟨.cta,by decide,by rw [reached,h.pc]; rfl⟩)
  have geometry : Geometry P := ⟨fun _ => rfl,fun _ => rfl⟩
  have run : Spec P (blockOf c) 2 (d.input b c) (area c) (initial P) (advance ⟨f,M⟩) := by
    refine Spec.blockSync go geometry ?_
    rintro ⟨j,k⟩ h
    change j = c at h
    subst j
    exact ⟨(live k).safe,by change reached _ (f (c,k)) .cta; rw [reached,(live k).pc]; rfl⟩
  exact ⟨fun t => resume (f t),run,fun k => ⟨(live k).adv.pc,(live k).safe,(live k).reg⟩⟩


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product

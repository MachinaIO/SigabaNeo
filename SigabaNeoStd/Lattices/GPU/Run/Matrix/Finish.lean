import SigabaNeoStd.Lattices.GPU.Run.Matrix.Limb

namespace SigabaNeo.Lattices.GPU.Matrix

open PtxSym PtxSym.Grid SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {Q : Prog Unit Nat Nat Loc Reg} {WL : Loc → Prop}
  {m : Op} {s : TState Reg} {p : Shape} {i : ℕ}
  {iD oD tbl aA bA outA : UInt64}

def ready (iD tbl aA outA : UInt64) (i : ℕ) (p : Shape) : SymRegs :=
  [(23,iD), (41,address tbl (49168*p.limb i)), (44,UInt64.ofNat (8*i)),
    (45,address aA i), (48,outA)]

/-- Keep the large byte stride from the CUDA table ABI. -/
private theorem stride (k : ℕ) :
    UInt64.ofNat k * 393344 = UInt64.ofNat (8*(49168*k)) := by
  rw [show 8*(49168*k) = k*393344 by omega, UInt64.ofNat_mul]
  rfl

theorem addresses (hC : (Q.env default).code = m.code)
    (hp : ValidShape p) (hi : i < p.words)
    (h : Abs s 45 (atLimb iD oD tbl i p))
    (hA : RdG Q WL iD aA) (hO : RdG Q WL oD outA) :
    ∃ z, Reach Q WL s z [] ∧ Abs z 55 (ready iD tbl aA outA i p) := by
  have hs := shl64_ofNat (n := i) (by have := hp.grid; omega)
  have he := stride (p.limb i)
  exact h.block (WL := WL) hC 10 [aA,outA] _ (by cases m <;> rfl) (by
    cases m <;> exact ⟨hA, hO, rfl, congrArg (fun x => some (tbl+x)) he,
      congrArg some hs, congrArg (fun x => some (aA+x)) hs, rfl, trivial⟩)

def active (Q : Prog Unit Nat Nat Loc Reg) (WL : Loc → Prop) (s : TState Reg)
    (i : ℕ) (v : UInt64) : Prop :=
  ∃ z, Reach Q WL s z [(i,v)] ∧ z.fault = false ∧
    (Q.env default).code[z.pc]? = some (none, .exit)

theorem finish_add (hC : (Q.env default).code = Op.add.code)
    (h : Abs s 55 (ready iD tbl aA outA i p))
    {x y q : UInt64}
    (hB : RdG Q WL (off iD 16) bA)
    (hx : RdG Q WL (address aA i) x)
    (hy : RdG Q WL (address bA i) y)
    (hq : RdG Q WL (address tbl (49168*p.limb i)) q)
    (ho : WrG Q WL (address outA i) i) : active Q WL s i (add q x y) := by
  have he : y + x - (if (if (y+x).toNat < q.toNat then (1:UInt64) else 0) = 0 then q else 0) =
      add q x y := by rw [ite_ne_zero_selp, UInt64.add_comm y x]; rfl
  obtain ⟨u, ru, hu⟩ := h.block (WL := WL) hC 11 [bA,y,x,q]
    [(58,add q x y),(59,address outA i)] rfl
    ⟨hB,hy,hx,hq,congrArg some he,rfl,trivial⟩
  obtain ⟨v,rv,hv⟩ := hu.store hC i rfl rfl rfl ho
  exact ⟨v,ru.andThen rv,hv.1,by rw [hC,hv.2.1]; rfl⟩

theorem finish_sub (hC : (Q.env default).code = Op.sub.code)
    (h : Abs s 55 (ready iD tbl aA outA i p))
    {x y q : UInt64}
    (hB : RdG Q WL (off iD 16) bA)
    (hx : RdG Q WL (address aA i) x)
    (hy : RdG Q WL (address bA i) y)
    (hq : RdG Q WL (address tbl (49168*p.limb i)) q)
    (ho : WrG Q WL (address outA i) i) : active Q WL s i (sub q x y) := by
  obtain ⟨u, ru, hu⟩ := h.block (WL := WL) hC 11 [bA,y,x,q]
    [(58,sub q x y),(59,address outA i)] rfl
    ⟨hB,hy,hx,hq,congrArg (fun z => some (x - y + z))
      (ite_ne_zero_selp (x.toNat < y.toNat) q 0),rfl,trivial⟩
  obtain ⟨v,rv,hv⟩ := hu.store hC i rfl rfl rfl ho
  exact ⟨v,ru.andThen rv,hv.1,by rw [hC,hv.2.1]; rfl⟩

theorem finish_neg (hC : (Q.env default).code = Op.neg.code)
    (h : Abs s 55 (ready iD tbl aA outA i p))
    {x q : UInt64} (hx : RdG Q WL (address aA i) x)
    (hq : RdG Q WL (address tbl (49168*p.limb i)) q)
    (ho : WrG Q WL (address outA i) i) : active Q WL s i (neg q x) := by
  obtain ⟨u, ru, hu⟩ := h.block (WL := WL) hC 6 [x,q]
    [(53,neg q x),(54,address outA i)] rfl
    ⟨hx,hq,congrArg (fun z => some (z-x)) (ite_ne_zero_selp (x = 0) 0 q), rfl, trivial⟩
  obtain ⟨v,rv,hv⟩ := hu.store hC i rfl rfl rfl ho
  exact ⟨v,ru.andThen rv,hv.1,by rw [hC,hv.2.1]; rfl⟩

end SigabaNeo.Lattices.GPU.Matrix

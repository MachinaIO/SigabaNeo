import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Memory

/-!
# Aligned two-word vector loads and stores

Two scalar facts identify the lists of bytes. Each memory step issues one
vector instruction with an independent sixteen-byte alignment check.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Buffer
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {e : Env Reg Loc} {a : ℕ} {ls : List (List Loc)}
  {s t : List Loc} {R : WriteSet} {M : Mem} {v w : UInt64}

private theorem pairElems (h : e.elems (.sp .global) 16 1 a = some ls)
    (lo : e.elems (.sp .global) 8 1 a = some [s])
    (hi : e.elems (.sp .global) 8 1 (a+8) = some [t]) :
    e.elems (.sp .global) 8 2 a = some [s,t] := by
  have start : (e.locate (.sp .global) 16 a).isSome = true := by
    by_contra fail
    simp [Env.elems,guard,fail] at h
  have low : (List.range 8).mapM (fun j => e.locate (.sp .global) 1 (a+j)) = some s := by
    simp [Env.elems,Option.bind_eq_some_iff] at lo
    exact lo.2
  have high : (List.range 8).mapM (fun j => e.locate (.sp .global) 1 (a+8+j)) = some t := by
    simp [Env.elems,Option.bind_eq_some_iff] at hi
    exact hi.2
  simp [Env.elems,show List.range 2 = [0,1] by rfl,start,low,high,guard]

theorem vector (h : e.elems (.sp .global) 16 1 a = some ls)
    (lo : Load e R M (.sp .global) 8 a v.toNat)
    (hi : Load e R M (.sp .global) 8 (a+8) w.toNat) :
    ReadVector e R M (.sp .global) 8 a [v,w] := by
  obtain ⟨s,s₀,s₁,s₂,s₃,s₄⟩ := lo
  obtain ⟨t,t₀,t₁,t₂,t₃,t₄⟩ := hi
  exact ⟨[s,t],pairElems h s₀ t₀,.cons s₁ s₂ s₃ s₄ (.cons t₁ t₂ t₃ t₄ .nil)⟩

theorem writePair {W U : WriteSet} (h : e.elems (.sp .global) 16 1 a = some ls)
    (lo : Store e M (.sp .global) 8 a v.toNat W)
    (hi : Store e M (.sp .global) 8 (a+8) w.toNat U) :
    WriteVector e M (.sp .global) 8 a [v,w] (fun l => W l ∨ U l) := by
  obtain ⟨s,s₀,s₁,s₂,s₃,s₄⟩ := lo
  obtain ⟨t,t₀,t₁,t₂,t₃,t₄⟩ := hi
  exact ⟨[s,t],pairElems h s₀ t₀,.cons s₁ s₂ s₄ (.cons t₁ t₂ t₄ .nil),fun l => by simp [s₃,t₃]⟩

variable {p : Buffer} {n i lanes x y z : ℕ} {heap : List Alloc} {args : List ℕ} {d : KDecoded}

theorem loadPair (hp : p.Fits heap n) (ha : (shape lanes x y z args heap).Admits d)
    (hd : (d.vars 0).vars.filter (·.space == .global) = [])
    (al : p.addr%16 = 0) (hi : 16*i+16 ≤ n) (t : Lanes lanes x y z)
    (hr : ∀ j l, p.field 8 j l → R l)
    (h₀ : p.initialized ((shape lanes x y z args heap).init d) 8 (2*i) v.toNat)
    (h₁ : p.initialized ((shape lanes x y z args heap).init d) 8 (2*i+1) w.toNat) :
    ReadVector (((shape lanes x y z args heap).prog d).env t) R
      ((shape lanes x y z args heap).init d) (.sp .global)
      8 (addPtr p.addr (16*i)).toNat [v,w] := by
  have low := load hp ha hd (.inr rfl) (by omega) t (hr _) h₀
  have high := load hp ha hd (.inr rfl) (by omega) t (hr _) h₁
  obtain ⟨_,alloc,found,eq,sz⟩ := hp
  have hmax := ha.2.2.2.2.1 alloc (List.mem_of_getElem? found)
  rw [Native.add_val (by omega)] at low high ⊢
  rw [show 8*(2*i) = 16*i by omega] at low
  rw [show p.addr+8*(2*i+1) = p.addr+16*i+8 by omega] at high
  refine vector (ls := [(List.range 16).map fun j => .heap p.slot (p.offset+16*i+j)]) ?_ low high
  rw [← eq,Nat.add_assoc]
  exact globalOfNoGlobals hd ha _ _ found (by decide) (by omega) (by omega)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Buffer

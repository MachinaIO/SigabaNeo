import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Views
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Transform

/-! # Host records for a single public double-CRT limb -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver

open PtxSym
open PtxSym.Block hiding Span
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000


structure Tower (s : Shape) (t : Modulus) (i : ℕ) : Prop where
  member : t ∈ s.basis
  index : i < s.count

variable {s : Shape} {t : Modulus} {i : ℕ} {u : Buffers} {m : Role}
  {a b d : Span} {r k step n : ℕ} {f : Bool}

theorem Tower.valid (g : Tower s t i) (hs : s.Valid) : t.Valid s.n := (hs.valid t g.member).1

def publicTransform (s : Shape) (m : Role) (f : Bool) (i : ℕ) (t : Modulus)
    (a : Span) (n step : ℕ) : Fourier :=
  ⟨s,m,f,8,n,step,1,fun _ => 2+i,fun _ => t.p,fun _ => a,fun _ => a⟩

theorem public_calls (s : Shape) (m : Role) (f : Bool) (i : ℕ) (t : Modulus)
    (a : Span) (n step : ℕ) (u : Buffers) {κ : Type} (common : Shared → κ) :
    (publicTransform s m f i t a n step).calls u common =
      Launch.publicNtt s (u.addresses m) common f i t (ptr u a) n step := rfl

theorem public_valid (h : Setup s m u) (g : Tower s t i)
    (win : Window u a 8 (extent 8 s.n step n)) (st : 0 < step ∧ step ≤ 64)
    (sep : a.slot ≠ m.keySlot ∨ s.row ≤ a.start) (allow : isWritableAllocIdx 1 a.slot = true) :
    (publicTransform s m f i t a n step).Valid u := by
  have rows : n < 2^64 := by
    have low : 0 < 8*s.n*step := Nat.mul_pos (Nat.mul_pos (by decide) h.shape.n_pos) st.1
    have le := Nat.le_mul_of_pos_left (n-1) low
    have hi := win.less h.valid
    have := h.shape.n_pos
    unfold extent at hi
    omega
  have tag : 2+i < s.count+2 := by have := g.index; omega
  exact ⟨h,Or.inr rfl,show 0 < 1 ∧ 1 ≤ 16 by decide,st.1,
    degree_bound h.shape (w:=8) le_rfl st.2,rows,fun _ _ => tag,
    fun _ _ => (g.valid h.shape).2.1,fun _ _ => win,fun _ _ => win,
    fun _ _ => sep,fun _ _ => allow,
    fun z hz v hv ne => (ne ((Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hz)).trans
      (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hv)).symm)).elim,
    fun z hz v hv => .inl ⟨by change z < 1 at hz; change v < 1 at hv; omega,rfl⟩⟩

def publicProduct (s : Shape) (i : ℕ) (t : Modulus) (row mat out : Span)
    (r k step : ℕ) : Multiply :=
  ⟨s.n,8,r,k,1,1,fun _ => i,fun _ => t.p,t.mu,fun _ => mat,fun _ => row,
    fun _ => out,none,s.count,step,false,false,false⟩

theorem public_descriptor (s : Shape) (u : Buffers) (i : ℕ) (t : Modulus) (a b d : Span)
    (r k step : ℕ) {κ : Type} (common : Shared → κ) :
    reindex common ((publicProduct s i t a b d r k step).plan u 0 r).descriptor =
      Launch.publicDot s common i t (ptr u a) (ptr u b) (ptr u d) r k step := rfl

theorem public_part (h : Setup s m u) (g : Tower s t i)
    (hr : 0 < r ∧ r ≤ 65535) (hk : 0 < k ∧ k < 2^32)
    (st : 0 < step ∧ step ≤ 64)
    (row : Window u a 8 (extent 8 s.n s.count k))
    (mat : Window u b 8 (8*s.n*(r*k)))
    (out : Window u d 8 (extent 8 s.n step r))
    (allow : isWritableAllocIdx 1 d.slot = true)
    (free : apart d (extent 8 s.n step r) a (extent 8 s.n s.count k))
    (sep : apart d (extent 8 s.n step r) b (8*s.n*(r*k))) :
    (publicProduct s i t a b d r k step).Part u 0 r := by
  have pos : 0 < t.p := by have := (g.valid h.shape).1; omega
  have recp : Slice t.mu 0 16 (Barrett.reciprocal t.p) := by
    rw [Slice,Nat.mul_zero,pow_zero,Nat.div_one,Modulus.mu,Nat.mod_eq_of_lt (reciprocal_lt _)]
  refine ⟨⟨h.valid,show r < 2^32 by omega,hk,show 0 < 1 ∧ 1 < 2^32 by decide,
    ⟨h.shape.n_pos,show s.n < 2^32 by have := h.shape.n_le; omega⟩,show 1 ≤ 16 by decide,
    fun _ _ => ⟨pos,(g.valid h.shape).2.1⟩,?_,?_,?_,?_,?_,fun _ _ => allow,?_,?_⟩,
    show 0+r ≤ r*1 by omega,hr⟩
  · intro z hz
    have ze : z = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hz)
    subst z
    exact recp
  · intro z _
    exact Operand.dense h.valid (.inr rfl) h.shape.n_pos hr.1 hk.1 rfl mat
  · exact fun _ _ => Operand.publicRows h.valid h.shape h.shape.towers row
  · exact fun _ _ => Operand.publicRows h.valid h.shape st out
  · intro e
    contradiction
  · intro z hz v hv ne
    change z < 1 at hz; change v < 1 at hv; omega
  · intro z _ v _
    simp only [publicProduct,Multiply.outLen,Multiply.x,Multiply.y,Operand.len,Nat.mul_one,
      extent_dense _ _ _ (Nat.mul_pos hr.1 hk.1),Multiply.acc,Option.isSome_none,Bool.false_eq_true,
      false_implies,and_true]
    exact ⟨sep,free⟩

theorem public_run (h : s.Valid)
    (v : (publicProduct s i t a b d r k step).Part u 0 r)
    (B : Bank) {κ : Type} (f : Shared → κ) (im : κ → Artifact)
    (map : ∀ op, im (f op) = op.artifact) :
    Step u im (Launch.publicDot s f i t (ptr u a) (ptr u b) (ptr u d) r k step)
      B ((publicProduct s i t a b d r k step).execute u 0 r B) := by
  have fit := Launch.publicDot_fits (common:=id) (sizes:=Shared.sizes) h
    (fun _ => rfl) i t (ptr u a) (ptr u b) (ptr u d) r k step v.chunk
    (lt_trans v.inner.2 (by decide))
  have res := v.run fit B
  obtain ⟨a,r,eq⟩ := res
  exact ⟨a,map .product ▸ r,eq⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Driver

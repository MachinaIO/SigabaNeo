import ExpLUT.InitAbstract

/-! Address permissions in argument-relative coordinates. The only data
needed for control specialization are three packet bits and the program
length. Remainder instructions can use only the nonzero modulus prefix. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

namespace Verify

structure Context where
  a : Mode
  i : Nat
  x : Bool
  y : Bool
  msg : Bool
  steps : Nat
  deriving Repr

def Context.span (c : Context) (b : Bank) : Nat :=
  let l := c.a.L
  let m := c.a.rows
  let k := 256*l
  let t := 3*l
  let j := 2*t
  let n := m+t
  let slots := 4*j*j
  match b with
  | .cfg => 48*l+16*(67*l+10*l*l)+632+(j+4)*k
  | .pk => match c.a.task with
    | .setup => n*k
    | _ => (2*n+2+12*j+2*slots)*k
  | .third => match c.a.task with
    | .setup => m*t*128
    | .enc | .companion => (n+1+6*j+slots)*k
    | .key => 48+(36*j+4*n+4*t+4+13*j)*k
  | .fourth => match c.a.task with
    | .setup => m*k
    | .enc | .companion => k
    | .key => 4*c.a.stride

def Context.dest (c : Context) : Bank :=
  match c.a.task with
  | .setup => .pk
  | .enc | .companion => .third
  | .key => .fourth

def Context.ranges (c : Context) : List PEArray :=
  let l := c.a.L
  let k := 256*l
  let n := c.a.rows+3*l
  let j := 6*l
  match c.a.task with
  | .setup => [⟨0,k,k,n⟩]
  | .companion => [⟨(n+1+6*j)*k,k,k,c.a.n⟩]
  | .key => [⟨8*l+128*l*n,c.a.stride,128*l,4⟩]
  | .enc => [⟨0,k,k,n⟩,⟨n*k,k,k,1⟩] ++
      (List.range 6).map (fun d => ⟨(n+1+d*j)*k,k,k,j⟩)

def Context.owned (c : Context) (b : Bank) (u : Nat) : Bool :=
  b == c.dest && c.ranges.any fun d =>
    decide (c.i < d.count ∧ d.base + c.i*d.stride ≤ u ∧ u+8 ≤ d.base + c.i*d.stride+d.width)

def Context.readable (c : Context) (b : Bank) (u : Nat) : Bool :=
  b != c.dest || c.owned b u || c.ranges.all fun d => decide (u+8 ≤ d.base ∨ d.limit ≤ u)

def Context.valid (c : Context) (b : Bank) (u : Nat) : Bool :=
  decide (u%8 = 0 ∧ u+8 ≤ c.span b)

/-- Initial data windows. There are no reads of the sampling output,
the fixed-point scalar fields of Config, unused BP step outputs, or
the compact ciphertext tail during encryption. -/
def Context.need (c : Context) (b : Bank) (u : Nat) : Bool :=
  let l := c.a.L
  let n := c.a.rows+3*l
  let j := 6*l
  let k := 256*l
  let ring := 48*l+16*(67*l+10*l*l)
  match b with
  | .cfg => decide (u < ring ∨ ring+632 ≤ u ∧ u < ring+632+(j+2)*k)
  | .pk => match c.a.task with
    | .setup => true
    | .companion => decide ((2*n+2+2*j)*k ≤ u)
    | .enc => decide (u < (2*n+2+10*j)*k)
    | .key => decide (u < (2*n+2+8*j)*k)
  | .third => match c.a.task with
    | .setup => true
    | .companion => decide ((n+1+2*j)*k ≤ u)
    | .enc => decide (u < (n+1+6*j)*k)
    | .key =>
      let out := 48+(18*(c.steps-1)+16)*j*k
      decide (u = 0 ∨ (out ≤ u ∧ u < out+j*k) ∨ 48+(36*j+4*n)*k ≤ u)
  | .fourth => c.a.task != .key

def Context.canRead (c : Context) (b : Bank) (u : Nat) := c.readable b u && c.need b u

def role (c : Context) (b : Bank) (u : Nat) :=
  if b = .cfg ∧ u < 16*c.a.L then Tag.nz else Tag.data

abbrev Words := Bank → Nat → Nat
def Valued (c : Context) (p : Args) (x : Words) :=
  ∀ b u, c.valid b u → x b u < B ∧ Holds p (role c b u) (x b u) ∧
    (c.a.task = .key → b = .third → u = 0 → x b u % 2^32 = c.steps)

def Resident (l : Lane) (c : Context) (m : Bytes) (x : Words) :=
  ∀ b u, c.valid b u → c.readable b u → ∀ k < 8,
    let y := snapshot l.h m (b.base l.p+u+k)
    y = some (byteOf (x b u) k) ∨ (c.need b u = false ∧ y = none)

theorem Resident.full {l : Lane} {c : Context} {m : Bytes} {x : Words} {b u}
    (h : Resident l c m x) (valid : c.valid b u) (read : c.canRead b u) :
    l.addr m (b.base l.p+u) (x b u) := by
  rw [Context.canRead,Bool.and_eq_true] at read
  intro j hj
  exact (h _ _ valid read.1 j hj).resolve_right (fun e => Bool.noConfusion (e.1.symm.trans read.2))


structure Region (l : Lane) (c : Context) : Prop where
  mode : c.a = l.a
  idx : c.i = l.i
  flags : c.a.task = .enc → (c.x,c.y,c.msg) = (l.p.x,l.p.y,l.p.msg)
  fits : l.p.fits
  span : ∀ b u, c.valid b u → (b.base l.p + u)%8 = 0 ∧ b.base l.p + u+8 ≤ B
  apart : ∀ b u, c.valid b u → ∀ d v, c.valid d v →
    b.base l.p + u = d.base l.p + v → b = d ∧ u = v
  read : ∀ b u, c.valid b u → c.readable b u → l.readable (b.base l.p + u)
  write : ∀ b u, c.valid b u → c.owned b u →
    l.writable (b.base l.p + u) ∧ CoveredBytes l.h (b.base l.p + u) 8

def changeWord (x : Words) (b : Bank) (u v : Nat) : Words :=
  fun d k => if d = b ∧ k = u then v else x d k

theorem Valued.patch {c : Context} {x : Words} {p b u v}
    (h : Valued c p x) (ok : c.owned b u) (small : v < B) :
    Valued c p (changeWord x b u v) := by
  intro d k valid
  unfold changeWord
  split
  next eq =>
    obtain ⟨rfl,rfl⟩ := eq
    have hd : d = c.dest := by simpa [Context.owned] using (Bool.and_eq_true_iff.mp ok).1
    subst d
    exact ⟨small,by cases he : c.a.task <;> simp [role,Context.dest,he,Holds],
      by intro key; simp [Context.dest,key]⟩
  exact h _ _ valid

theorem Resident.patch {l : Lane} {c : Context} {x : Words} {m z : Bytes} {b u v}
    (r : Region l c) (h : Resident l c m x) (valid : c.valid b u)
    (eq : snapshot l.h z = storeAt (snapshot l.h m) (b.base l.p+u) 8 v) :
    Resident l c z (changeWord x b u v) := by
  intro d k ok read j hj
  have a := (r.span b u valid).1
  have a' := (r.span d k ok).1
  dsimp only
  rw [eq]
  unfold storeAt changeWord
  by_cases e : d.base l.p+k = b.base l.p+u
  · obtain ⟨rfl,rfl⟩ := r.apart _ _ ok _ _ valid e
    simp [hj]
  · have n : ¬(d = b ∧ k = u) := by rintro ⟨rfl,rfl⟩; contradiction
    rw [ite_eq_right (by omega),ite_eq_right n]
    exact h d k ok read j hj

end Verify
end ExpLUT.InitPTX

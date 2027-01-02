import SigabaNeoStd.Lattices.GPU.Runtime.GaussianBounds

namespace SigabaNeo.Lattices.GPU.Runtime.GaussianSample.Nand
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

open Sample
local notation "B" => (2^64 : ℕ)
local notation "D" => (B*B)


/-! A register machine for the nested rejection loops. A running state
requests a below-limit draw or the next bit of a fractional comparison.
Index zero freezes the result for the rest of the public clock budget. -/
inductive Mode where
  | count
  | tests
  | bounded
  | fraction

structure State where
  cur : Cursor
  index : ℕ
  value : ℕ
  rem : ℕ
  frac : Bool
  ok : Bool

def ask (n k : ℕ) (c : Cursor) : State := ⟨c,n,k,0,false,true⟩
def compareAt (n k a : ℕ) (c : Cursor) (ok : Bool) : State := ⟨c,n,k,a,true,ok⟩
def stop (r : Draw) : State := ⟨r.cur,0,r.value,0,false,r.ok⟩
def State.result (s : State) : Draw := ⟨s.value,s.cur,s.ok⟩
def State.Fits (s : State) (v : Input) : Prop :=
  s.cur.Valid v.words ∧ s.index < B ∧ s.value < D ∧ s.rem < v.denom

def afterUnit (m : Mode) (k : ℕ) (r : Draw) : State :=
  match m with
  | .count =>
    if r.value = 0 then stop ⟨k,r.cur,r.ok⟩ else ask 2 (k+1) r.cur
  | _ =>
    if r.value = 0 then stop r
    else if k = 1 then stop ⟨1,r.cur,true⟩ else ask 2 (k-1) r.cur

def afterFraction (n k : ℕ) (p : Draw) : State :=
  if p.value = 0 then stop ⟨n%2,p.cur,p.ok⟩
  else if p.ok then ask (n+1) k p.cur else stop ⟨0,p.cur,false⟩

def afterBelow (m : Mode) (n k : ℕ) (r : Draw) : State :=
  match m with
  | .bounded => stop r
  | .fraction =>
    if r.value ≠ 0 then stop ⟨n%2,r.cur,r.ok⟩
    else compareAt n k k r.cur r.ok
  | _ =>
    if r.value ≠ 0 then afterUnit m k ⟨n%2,r.cur,r.ok⟩
    else if r.ok then ask (n+1) k r.cur else afterUnit m k ⟨0,r.cur,false⟩

def fractional (v : Input) (i n k a : ℕ) (c : Cursor) (ok : Bool) : State :=
  if !ok || decide (a = 0) then afterFraction n k ⟨0,c,ok⟩
  else
    let bit := decide (v.denom ≤ 2*a)
    let r := v.read i c 1
    if r.value = bit.toNat then compareAt n k (if bit then 2*a-v.denom else 2*a) r.cur r.ok
    else afterFraction n k ⟨bit.toNat,r.cur,r.ok⟩

def trial (v : Input) (i : ℕ) (m : Mode) (n k : ℕ) (c : Cursor) : State :=
  if n = 1 then afterBelow m n k ⟨0,c,true⟩
  else
    let r := v.read i c (length (n-1))
    if r.ok && decide (n ≤ r.value) then ask n k r.cur
    else afterBelow m n k r

def tick (v : Input) (i : ℕ) (m : Mode) (s : State) : State :=
  if s.index = 0 then s
  else if s.frac then fractional v i s.index s.value s.rem s.cur s.ok
  else trial v i m s.index s.value s.cur

variable {v : Input} {i k n a f : ℕ} {c : Cursor} {m : Mode} {s t u : State}

@[simp] theorem tick_ask (hn : 0 < n) :
    tick v i m (ask n k c) = trial v i m n k c := by
  simp [tick,ask,hn.ne']

@[simp] theorem tick_compare (hn : 0 < n) (ok : Bool) :
    tick v i m (compareAt n k a c ok) = fractional v i n k a c ok := by
  simp [tick,compareAt,hn.ne']

@[simp] theorem tick_stop (r : Draw) : tick v i m (stop r) = stop r := by
  simp [tick,stop]

inductive Walk (v : Input) (i : ℕ) (m : Mode) : State → State → ℕ → Prop where
  | refl (s : State) : Walk v i m s s 0
  | step {s t : State} {n : ℕ} : s.Fits v → Walk v i m (tick v i m s) t n → Walk v i m s t (n+1)

theorem Walk.append {j : ℕ} (p : Walk v i m s t n) (q : Walk v i m t u j) :
    Walk v i m s u (n+j) := by
  induction p with
  | refl => rw [zero_add]; exact q
  | step h _ ih => rw [Nat.succ_add]; exact .step h (ih q)

/-- Charge a constant number of ticks per consumed bit plus a fixed
overhead. This prevents multiplying the fuel bounds of nested loops. -/
def Path (v : Input) (i : ℕ) (m : Mode) (s t : State) (rate fee : ℕ) : Prop :=
  v.budget t.cur ≤ v.budget s.cur ∧ ∃ n, Walk v i m s t n ∧
    n + rate*v.budget t.cur ≤ rate*v.budget s.cur + fee

namespace Path
variable {r j p : ℕ}

theorem once (hs : s.Fits v) (e : tick v i m s = t)
    (le : v.budget t.cur ≤ v.budget s.cur) (r : ℕ) :
    Path v i m s t r 1 :=
  ⟨le,1,.step hs (by rw [e]; exact Walk.refl t),by rw [Nat.add_comm]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _⟩

theorem append (a : Path v i m s t r j) (b : Path v i m t u r p) :
    Path v i m s u r (j+p) := by
  obtain ⟨e,n,w,hn⟩ := a
  obtain ⟨d,k,z,hk⟩ := b
  exact ⟨d.trans e,n+k,w.append z,by omega⟩

theorem more (a : Path v i m s t r j) (b : j ≤ p) :
    Path v i m s t r p := by
  obtain ⟨e,n,w,h⟩ := a
  exact ⟨e,n,w,by omega⟩

theorem promote (a : Path v i m s t r j) :
    Path v i m s t (r+1) j := by
  obtain ⟨e,n,w,h⟩ := a
  exact ⟨e,n,w,by rw [Nat.succ_mul,Nat.succ_mul]; omega⟩

theorem absorb (a : Path v i m s t r j) (h : v.budget t.cur < v.budget s.cur) :
    Path v i m s t (r+j) 0 := by
  obtain ⟨e,n,w,l⟩ := a
  have f := Nat.mul_le_mul_left j h
  rw [Nat.mul_succ] at f
  exact ⟨e,n,w,by rw [Nat.add_mul,Nat.add_mul]; omega⟩

end Path

@[simp] theorem afterBelow_cur (m : Mode) (n k : ℕ) (r : Draw) :
    (afterBelow m n k r).cur = r.cur := by
  cases m <;> simp only [afterBelow,afterUnit] <;> first | rfl | (split_ifs <;> rfl)

@[simp] theorem afterFraction_cur (n k : ℕ) (p : Draw) :
    (afterFraction n k p).cur = p.cur := by
  unfold afterFraction;split_ifs <;> rfl

@[simp] theorem afterUnit_cur (m : Mode) (k : ℕ) (p : Draw) :
    (afterUnit m k p).cur = p.cur := by
  cases m <;> simp only [afterUnit] <;> split_ifs <;> rfl

end SigabaNeo.Lattices.GPU.Runtime.GaussianSample.Nand

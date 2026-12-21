import ExpLUT.Division
import ExpLUT.ScaledRoot

/-!
Modular implementation of the two loops in ldl.cuh. Each arithmetic
operation is a complete probe launch. The scheduler moves the four
output words to the next call. Indices, sign changes, control and matrix
assignments are host operations in this contract.
-/
namespace ExpLUT
namespace LDL
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

structure Q where
  h : Fin B
  l : Fin B
  neg : Bool
  bad : Bool

def Q.raw (x : Nat) (neg bad : Bool) : Q :=
  ⟨⟨x/B%B,Nat.mod_lt _ (by decide)⟩,⟨x%B,Nat.mod_lt _ (by decide)⟩,neg,bad⟩

def Q.abs (x : Q) := mag x.h.val x.l.val
def Q.num (x : Q) := qNumerator x.abs x.neg
def Q.positive (x : Q) := !x.bad && !x.neg && decide (x.abs ≠ 0)
def Q.negate (x : Q) := {x with neg := !x.neg && decide (x.abs ≠ 0)}

def checked (z : Int) (bad : Bool) : Q :=
  Q.raw z.natAbs (decide (z < 0 ∧ z.natAbs % (B*B) ≠ 0))
    (bad || decide (B*B ≤ z.natAbs))

inductive Op
  | plus | minus | times | divide | root

def Op.body : Op → Code
  | .plus => signedAddBody
  | .minus => signedSubBody
  | .times => signedMulBody
  | .divide => signedDivBody
  | .root => scaledRootBody

def computeQ (o : Op) (x y : Q) : Q :=
  let bad := x.bad || y.bad
  match o with
  | .plus => checked (x.num+y.num) bad
  | .minus => checked (x.num-y.num) bad
  | .times => checked ((x.num*y.num).tdiv (B : Int)) bad
  | .divide => if y.abs = 0 then Q.raw (B*B-1) (x.neg ^^ y.neg) true
      else checked ((x.num*(B : Int)).tdiv y.num) bad
  | .root => Q.raw (Nat.sqrt (x.abs*B)) false (x.bad || x.neg)

def request (p : Nat) (o : Op) (x y : Q) : List Access :=
  match o with
  | .root => params [p,x.h.val,x.l.val]
  | _ => qArgs p x.h.val x.l.val y.h.val y.l.val x.neg y.neg x.bad y.bad

def response (p : Nat) (o : Op) (r : Q) : List Access :=
  match o with
  | .root => [output p r.h.val, second p r.l.val]
  | _ => qStores p r.h.val r.l.val r.neg.toNat r.bad.toNat

/-- Root has a two-word output. Its sign and sticky error are determined
by the caller as in fixed_point.cuh. -/
def callOK (p : Nat) (o : Op) (x y r : Q) : Prop :=
  Refines o.body (request p o x y ++ response p o r) ∧
    (o = .root → r.neg = false ∧ r.bad = (x.bad || x.neg))

private theorem scalar (p : Nat) (o : Op) (x y : Q) :
    callOK p o x y (computeQ o x y) := by
  have pack (z : Int) (b : Bool) :
      qStores p (checked z b).h.val (checked z b).l.val
        (checked z b).neg.toNat (checked z b).bad.toNat = qOutput p z b := by
    simp only [checked,Q.raw,qStores,output,second,qOutput,Nat.mod_mod]
  cases o
  · refine ⟨?_,by simp⟩
    simp only [Op.body,request,response,computeQ,pack]
    exact signed_add _ _ _ _ _ _ _ _ _ x.h.isLt x.l.isLt y.h.isLt y.l.isLt
  · refine ⟨?_,by simp⟩
    simp only [Op.body,request,response,computeQ,pack]
    exact signed_sub _ _ _ _ _ _ _ _ _ x.h.isLt x.l.isLt y.h.isLt y.l.isLt
  · refine ⟨?_,by simp⟩
    simp only [Op.body,request,response,computeQ,pack]
    exact signed_mul _ _ _ _ _ _ _ _ _ x.h.isLt x.l.isLt y.h.isLt y.l.isLt
  · refine ⟨?_,by simp⟩
    have div := signed_div p _ _ _ _ x.neg y.neg x.bad y.bad
      x.h.isLt x.l.isLt y.h.isLt y.l.isLt
    simp only [Op.body,request,response,computeQ,Q.abs,Q.num]
    by_cases hz : mag y.h.val y.l.val = 0
    · simp only [hz,ite_true] at div ⊢
      exact div
    · simp only [hz,ite_false,pack] at div ⊢
      exact div
  · refine ⟨?_,fun _ => ⟨rfl,rfl⟩⟩
    have root := scaled_root p _ _ x.h.isLt x.l.isLt
    simp only [Op.body,request,response,computeQ,Q.raw,Q.abs,output,second,Nat.mod_mod]
    exact root

structure C where
  re : Q
  im : Q

def zero := Q.raw 0 false false
def C.conj (x : C) : C := ⟨x.re,x.im.negate⟩
def C.valid (x : C) := !x.re.bad && !x.im.bad

abbrev Matrix := Nat → C
structure State where
  matrix : Matrix
  ok : Bool

/-- Store even the first invalid result, then stop. -/
def put (a : Matrix) (i : Nat) (z : C) : Matrix := fun j => if j = i then z else a j
def write (a : Matrix) (i : Nat) (z : C) : State := ⟨put a i z,z.valid⟩

def update (n i j : Nat) (a : Matrix) (b : C) : State :=
  let r := write a (i*n+j) b
  if !r.ok then r
  else if i = j then ⟨put a (i*n+j) ⟨b.re,zero⟩,true⟩
  else ⟨put r.matrix (j*n+i) b.conj,true⟩

/-- A continuation receives exactly the result whose stores the launch
certifies. The trace retains the ordered call boundaries. -/
inductive Program (α : Type) where
  | ret (a : α)
  | call (o : Op) (x y : Q) (k : Q → Program α)

variable {α β : Type}

def seq (p : Program α) (f : α → Program β) : Program β :=
  match p with
  | .ret v => f v
  | .call o x y k => .call o x y (fun z => seq (k z) f)

def value : Program α → α
  | .ret v => v
  | .call o x y k => value (k (computeQ o x y))

private theorem value_seq (p : Program α) (f : α → Program β) :
    value (seq p f) = value (f (value p)) := by
  induction p with
  | ret => rfl
  | call o x y k ih => exact ih (computeQ o x y)

abbrev Trace := List (Code × List Access)

inductive Runs (p : Nat) : Program α → Trace → α → Prop
  | ret (x : α) : Runs p (.ret x) [] x
  | call {o x y r k tr z} : callOK p o x y r → Runs p (k r) tr z →
      Runs p (.call o x y k) ((o.body,request p o x y ++ response p o r)::tr) z

private theorem complete (p : Nat) (q : Program α) : ∃ tr, Runs p q tr (value q) := by
  induction q with
  | ret x => exact ⟨[],.ret x⟩
  | call o x y k ih =>
    obtain ⟨tr,h⟩ := ih (computeQ o x y)
    exact ⟨_,.call (scalar p o x y) h⟩

/-- Iterate on [i, i+count), stopping on the first invalid result. -/
def loop (step : Nat → Matrix → Program State) : Nat → Nat → State → Program State
  | 0, _, s => .ret s
  | k+1, i, s => if s.ok then seq (step i s.matrix) (loop step k (i+1)) else .ret s

def traverse (step : Nat → Matrix → State) : Nat → Nat → State → State
  | 0, _, s => s
  | k+1, i, s => if s.ok then traverse step k (i+1) (step i s.matrix) else s

private theorem value_loop (step : Nat → Matrix → Program State) (count i : Nat) (s : State) :
    value (loop step count i s) = traverse (fun j a => value (step j a)) count i s := by
  induction count generalizing i s with
  | zero => rfl
  | succ count ih =>
    rw [loop,traverse]
    split
    · rw [value_seq,ih]
    · rfl

def scale (o : Op) (x : C) (d : Q) : Program C :=
  .call o x.re d fun u => .call o x.im d fun v => .ret ⟨u,v⟩

def normalize (n k : Nat) (d : Q) (i : Nat) (a : Matrix) : Program State :=
  seq (scale .divide (a (i*n+k)) d) fun z => .ret (write a (i*n+k) z)

/-- b - v * conj(l), with four separately truncated products. -/
def schur (b v l : C) : Program C :=
  let w := l.conj
  .call .times v.re w.re fun rr =>
  .call .times v.im w.im fun ii =>
  .call .minus rr ii fun re =>
  .call .times v.re w.im fun ri =>
  .call .times v.im w.re fun ir =>
  .call .plus ri ir fun im =>
  .call .minus b.re re fun x =>
  .call .minus b.im im fun y => .ret ⟨x,y⟩

def row (n k : Nat) (d : Q) (i : Nat) (a : Matrix) : Program State :=
  seq (scale .times (a (i*n+k)) d) fun v =>
    loop (fun j m => seq (schur (m (i*n+j)) v (m (j*n+k))) fun b =>
      .ret (update n i j m b)) (i-k) (k+1) ⟨a,true⟩

def pivot (n k : Nat) (a : Matrix) : Program State :=
  let d := (a (k*n+k)).re
  if d.positive then
    seq (loop (normalize n k d) (n-(k+1)) (k+1) ⟨a,true⟩)
      (loop (row n k d) (n-(k+1)) (k+1))
  else .ret ⟨a,false⟩

def elimination (n : Nat) (a : Matrix) := loop (pivot n) n 0 ⟨a,true⟩

def scaleColumn (n k : Nat) (a : Matrix) : Program State :=
  .call .root (a (k*n+k)).re zero fun r =>
    loop (fun i m =>
      let m' := put m (k*n+i) ⟨zero,zero⟩
      seq (scale .times (m' (i*n+k)) r) fun z => .ret (write m' (i*n+k) z))
      (n-(k+1)) (k+1) ⟨put a (k*n+k) ⟨r,zero⟩,true⟩

def factor (n : Nat) (a : Matrix) := seq (elimination n a) (loop (scaleColumn n) n 0)

/- Pure, row-major fixed-point specification. -/
def times (z : C) (r : Q) : C := ⟨computeQ .times z.re r,computeQ .times z.im r⟩

def correction (b v l : C) : C :=
  let w := l.conj
  let re := computeQ .minus (computeQ .times v.re w.re) (computeQ .times v.im w.im)
  let im := computeQ .plus (computeQ .times v.re w.im) (computeQ .times v.im w.re)
  ⟨computeQ .minus b.re re,computeQ .minus b.im im⟩

def columnSpec (n k : Nat) (a : Matrix) : State :=
  let d := (a (k*n+k)).re
  if d.positive then
    let normalized := traverse (fun i m =>
      let z := m (i*n+k)
      write m (i*n+k) ⟨computeQ .divide z.re d,computeQ .divide z.im d⟩)
      (n-(k+1)) (k+1) ⟨a,true⟩
    traverse (fun i m =>
      let v := times (m (i*n+k)) d
      traverse (fun j u => update n i j u (correction (u (i*n+j)) v (u (j*n+k))))
        (i-k) (k+1) ⟨m,true⟩) (n-(k+1)) (k+1) normalized
  else ⟨a,false⟩

def ldlSpec (n : Nat) (a : Matrix) := traverse (columnSpec n) n 0 ⟨a,true⟩

def factorSpec (n : Nat) (a : Matrix) :=
  traverse (fun k m =>
    let r := computeQ .root (m (k*n+k)).re zero
    traverse (fun i u =>
      let t := put u (k*n+i) ⟨zero,zero⟩
      write t (i*n+k) (times (t (i*n+k)) r))
      (n-(k+1)) (k+1) ⟨put m (k*n+k) ⟨r,zero⟩,true⟩)
    n 0 (ldlSpec n a)

private theorem pivotSpec (n k : Nat) (a : Matrix) : value (pivot n k a) = columnSpec n k a := by
  simp only [pivot,columnSpec]
  split
  · simp only [value_seq,value_loop,row,normalize]
    rfl
  · rfl

private theorem elimination_eq (n : Nat) (a : Matrix) :
    value (elimination n a) = ldlSpec n a := by
  simp only [elimination,value_loop,pivotSpec,ldlSpec]

private theorem factor_eq_spec (n : Nat) (a : Matrix) :
    value (factor n a) = factorSpec n a := by
  rw [factor,value_seq,elimination_eq,value_loop]
  have step (k : Nat) (m : Matrix) :
      value (scaleColumn n k m) =
        let r := computeQ .root (m (k*n+k)).re zero
        traverse (fun i u =>
          let t := put u (k*n+i) ⟨zero,zero⟩
          write t (i*n+k) (times (t (i*n+k)) r))
          (n-(k+1)) (k+1) ⟨put m (k*n+k) ⟨r,zero⟩,true⟩ := by
    simp only [scaleColumn,value,value_loop,value_seq]
    rfl
  simp only [step,factorSpec]

end LDL
open LDL

/-- Complete modular LDL elimination for every size, including a failing
pivot, division or Schur update. -/
theorem ldl_probes (p n : Nat) (a : Matrix) :
    ∃ tr, Runs p (elimination n a) tr (ldlSpec n a) := by
  rw [← elimination_eq]
  exact complete _ _

/-- The additional factor pass includes each scaled root and rescaling
and skips the entire pass if elimination failed. -/
theorem ldl_factor_probes (p n : Nat) (a : Matrix) :
    ∃ tr, Runs p (factor n a) tr (factorSpec n a) := by
  rw [← factor_eq_spec]
  exact complete _ _

#print axioms ldl_probes
#print axioms ldl_factor_probes
end ExpLUT

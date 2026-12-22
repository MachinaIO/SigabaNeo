import PE.ExpLUT.Practical.IR.ScalarCode
import PE.ExpLUT.Practical.IR.Pipeline

/-! Lower PEIR pivots to in-place scalar instructions. A failing pivot,
division, Schur update or rescaling stops later operations. The state
retains the bytes of the first invalid result where the source does. -/
namespace ExpLUT.LDL

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

/-- Iterate on [i, i+count), stopping on the first invalid result. -/
def loop (step : Nat → Matrix → Program State) : Nat → Nat → State → Program State
  | 0, _, s => .ret s
  | k+1, i, s => if s.ok then seq (step i s.matrix) (loop step k (i+1)) else .ret s

def traverse (step : Nat → Matrix → State) : Nat → Nat → State → State
  | 0, _, s => s
  | k+1, i, s => if s.ok then traverse step k (i+1) (step i s.matrix) else s

theorem value_loop (step : Nat → Matrix → Program State) (count i : Nat) (s : State) :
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

theorem pivotSpec (n k : Nat) (a : Matrix) : value (pivot n k a) = columnSpec n k a := by
  simp only [pivot,columnSpec]
  split
  · simp only [value_seq,value_loop,row,normalize]
    rfl
  · rfl

theorem elimination_eq (n : Nat) (a : Matrix) :
    value (elimination n a) = ldlSpec n a := by
  simp only [elimination,value_loop,pivotSpec,ldlSpec]

theorem factor_eq_spec (n : Nat) (a : Matrix) :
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


/-- A size-indexed program has one pivot and one root for each
column. Emit both loops with the same row stride. -/
def compile {n : Nat} (p : ExpLUTIR.Micro.Elimination n) (a : Matrix) :=
  seq (loop (pivot n) p.steps 0 ⟨a,true⟩) (loop (scaleColumn n) p.steps 0)

theorem compile_factor {n : Nat} (p : ExpLUTIR.Micro.Elimination n) (a : Matrix) :
    compile p a = factor n a := by
  rw [compile,p.cost];rfl

theorem compile_value {n : Nat} (p : ExpLUTIR.Micro.Elimination n) (a : Matrix) :
    value (compile p a) = factorSpec n a := by
  rw [compile_factor,factor_eq_spec]

end ExpLUT.LDL

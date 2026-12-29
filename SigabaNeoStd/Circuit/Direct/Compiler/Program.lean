import SigabaNeoStd.Circuit.Direct.Compiler.Input

/-! From a supported implementation to a driver. The driver is a
structural compiler. Its correctness theorem covers every input word,
each random reply and every failing branch of the source semantics. -/
namespace SigabaNeo.Circuit.Direct.Compiler
open Cslib Block
set_option autoImplicit false
variable {ops : Nat}

def arrays (ys : List Row) (x : Bus) := (reads ys x).map List.toArray

def empty (g : Implementation) (k : Nat) : Heap :=
  g.buffers.map fun b => (b.name,Row.zero (b.length.eval k (g.sizeEnv k)))

def init (g : Implementation) (k : Nat) (names : List String) (ys : List Row) : Heap :=
  (names.zip ys).foldl (fun s (b,a) => s.put b a) (empty g k)

theorem init_ok (g : Implementation) (k : Nat) (names : List String) (ys : List Row) (x : Bus) :
    (init g k names ys).read x = (names.zip (arrays ys x)).foldl (fun (s : Store) (b,a) => s.put b a)
      (g.buffers.map fun b => (b.name, Array.replicate (b.length.eval k (g.sizeEnv k)) 0)) := by
  have e : (empty g k).read x =
      g.buffers.map fun b => (b.name, Array.replicate (b.length.eval k (g.sizeEnv k)) 0) := by
    simp [Heap.read,empty,Function.comp_def]
  rw [init,← e]
  simp only [arrays,reads,List.map_map,List.zip_map_right,List.foldl_map]
  generalize names.zip ys = writes
  generalize empty g k = s
  induction writes generalizing s with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨b,a⟩
    rw [List.foldl_cons,List.foldl_cons,ih,Heap.read_put]
    rfl

def allowedInput (g : Implementation) (k : Nat) (names : List String) (args : List (Array Nat)) :=
  (names.zip args).all fun (b,z) => match g.buffer? b with
    | some buf => z.size == buf.length.eval k (g.sizeEnv k) &&
        z.toList.all (· < 2 ^ buf.width.eval k (g.sizeEnv k))
    | none => false

def inputChecks (g : Implementation) (k : Nat) (names : List String) (ys : List Row) : Block :=
  (names.zip ys).foldr (fun (name,a) more =>
    match g.buffer? name with
    | some b => if a.size = b.length.eval k (g.sizeEnv k) then
        let w := b.width.eval k (g.sizeEnv k)
        if a.width ≤ w then more else band (a.fits w) more
      else constant 0
    | none => constant 0) (constant 1)

theorem inputChecks_ok (g : Implementation) (k : Nat) (names : List String)
    (ys : List Row) (x : Bus) :
    (inputChecks g k names ys).run x 0 = allowedInput g k names (arrays ys x) := by
  induction names generalizing ys with
  | nil => rfl
  | cons a names ih =>
    cases ys with
    | nil => simp [inputChecks,allowedInput,arrays,reads,constant_run]
    | cons r ys =>
      simp only [arrays,reads,List.map_cons,allowedInput,inputChecks,List.zip_cons_cons,
        List.all_cons,List.foldr_cons,List.size_toArray,Row.length] at ih ⊢
      cases h : g.buffer? a with
      | none => rfl
      | some b =>
        dsimp only
        split
        · rename_i he
          rw [beq_iff_eq.mpr he,Bool.true_and]
          split
          · rename_i hv
            have ht := r.fits_ok x (b.width.eval k (g.sizeEnv k))
            rw [Row.fits,ite_eq_left hv] at ht
            rw [← ht,ih]
            rfl
          · rw [band_bit,Row.fits_ok,ih]
        · rename_i he
          simp [constant_run,he]

def start (g : Implementation) (k : Nat) (a : Algorithm) (ys : List Row) : Cursor → Packet :=
  fun c =>
    if ys.length = a.inputs.length then
      let l : Location := ⟨g,k,g.sizeEnv k⟩
      let final := exitPort a.outputs ((Program.shapes g k a.outputs).map Prod.snd)
      let p := build l (g.body a) final c (init g k a.inputs ys)
      p.check (inputChecks g k a.inputs ys) false
    else .reject

theorem start_ok (g : Implementation) (k : Nat) (alg : String) (a : Algorithm)
    (ha : g.algorithm? alg = some a) (hg : SupportedProgram g) (ys : List Row)
    (c : Cursor) (x : Bus) (rs : Replies) (hc : c.Live x rs) :
    (start g k a ys c).Realizes x rs
      (finish (g.run k (Program.handler (ops := ops)) alg (arrays ys x))
        (answer ((Program.shapes g k a.outputs).map Prod.snd))) := by
  have hb := supported_expand hg.1 (hg.2 a (List.mem_of_find?_eq_some ha))
  have hs : (arrays ys x).length = ys.length := by simp [arrays,reads]
  rw [Implementation.run,ha]
  dsimp only [start]
  by_cases h : ys.length = a.inputs.length
  · rw [ite_eq_left h,guardM,hs,decide_eq_true h,ite_eq_left rfl,pure_bind]
    let t := allowedInput g k a.inputs (arrays ys x)
    change Packet.Realizes _ x rs (finish (guardM t >>= _) _)
    have eq := inputChecks_ok g k a.inputs ys x
    cases he : t with
    | false =>
      simp only [guardM,Bool.false_eq_true,↓reduceIte,failure_bind,finish_failure]
      exact .done (Packet.stopped _ false (eq.trans he))
    | true =>
      apply Packet.proceed false (eq.trans he)
      rw [guardM,ite_eq_left rfl,pure_bind,finish_bind,← init_ok]
      exact build_ok ⟨g,k,g.sizeEnv k⟩ (g.body a) hb _ _ (exitPort_ok _ _) c _ x rs hc
  · simp only [ite_eq_right h,guardM,hs,decide_eq_false h,Bool.false_eq_true,↓reduceIte,
      failure_bind,finish_failure]
    exact Packet.reject_ok _ _

def generate (flip : Bool) (g : Implementation) (k : Nat) (alg : String) (n : Nat) : Packet :=
  match g.algorithm? alg with
  | none => .reject
  | some a =>
    let shapes := Program.shapes g k a.inputs
    (start g k a (initial n shapes) (cursor n)).feed (prepare flip n (capacity shapes))

def driver (flip : Bool) (g : Implementation) (k : Nat) (alg : String) : Driver :=
  Packet.family (generate flip g k alg)

theorem driver_gates (flip : Bool) (g : Implementation) (k : Nat) (alg : String) (n : Nat) :
    ((driver flip g k alg).controller (ops := ops)).gates n =
      (generate flip g k alg n).render.work := Driver.gates _ _

theorem driver_correct (g : Implementation) (hg : SupportedProgram g) (k : Nat) (alg : String) :
    ((driver (coinValue 0) g k alg).controller (ops := ops)).Implements ⟨g,alg,k⟩ := by
  intro bs
  apply Responds.execute
  intro rs
  apply Responds.map (f := ((generate (coinValue 0) g k alg
    (encodeTuple ([bs] ++ coinFrames rs)).length).Encodes
      (stream (encodeTuple ([bs] ++ coinFrames rs))))) _ (fun _ hv => Packet.emits hv)
  rw [Program.runOracle]
  dsimp only
  cases ha : g.algorithm? alg with
  | none =>
    simp only [generate,ha]
    exact Packet.reject_ok _ _
  | some a =>
    let shapes := Program.shapes g k a.inputs
    let src := encodeTuple ([bs] ++ coinFrames rs)
    let n := src.length
    let p := prepare (coinValue 0) n (capacity shapes)
    have hc := (prepare_ok bs rs (capacity shapes)).1
    have e := start_ok (ops := ops) g k alg a ha hg (initial n shapes)
      (cursor n) (p.run (stream src)) rs hc
    have he : arrays (initial n shapes) (p.run (stream src)) = (Program.wordIn shapes bs).map List.toArray :=
      congrArg (List.map List.toArray) (initial_ok shapes bs rs)
    rw [he] at e
    simp only [generate,ha]
    unfold Packet.Realizes at e
    convert e using 1
    · rfl
    unfold finish
    congr 1
    funext y
    cases y <;> rfl

end SigabaNeo.Circuit.Direct.Compiler

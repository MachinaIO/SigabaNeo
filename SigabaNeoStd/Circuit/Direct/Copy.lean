import SigabaNeoStd.Circuit.Direct.Terminal

/-! Repeated copies of a single word are pure wiring, regardless of the repeat count. -/
namespace SigabaNeo.Circuit.Direct.Copy
open Ops
set_option autoImplicit false

def move : Node := .copy {buf := "y"} {buf := "x"} 1

def program (name : String) (w : Nat) (b : Node) : Implementation where
  name := name
  buffers := [⟨"x",1,.const w⟩,⟨"y",1,.const w⟩]
  algorithms := [⟨"Echo",["x"],["y"],b⟩]

def state (x y : Nat) : Store := [("x",#[x]),("y",#[y])]

variable {ops : Nat} (g : Implementation) (k w : Nat)
  (hy : g.buffer? "y" = some ⟨"y",1,.const w⟩)

include hy in
theorem move_run (env : String → Nat) (x y : Nat) (hx : x < 2^w) :
    move.run g k (Program.handler (ops := ops)) env (state x y) = pure (state x x) := by
  simp [move,Node.run,readRef,writeRef,state,Store.get,Store.put,List.lookup,hy,Index.eval,
    Size.eval,guardM,List.range_succ,hx]

include hy in
theorem repeated (env : String → Nat) (x y : Nat) (hx : x < 2^w) (i : String)
    (n : Size) (hn : 0 < n.eval k env) :
    (Node.loop i n move).run g k (Program.handler (ops := ops)) env (state x y) =
      pure (state x x) := by
  rw [Node.run]
  generalize n.eval k env = t at *
  cases t with
  | zero => omega
  | succ t =>
    induction t with
    | zero =>
      simp [List.range_succ,move_run g k w hy _ _ _ hx]
    | succ t ih =>
      rw [List.range_succ,List.foldlM_append,ih (Nat.succ_pos _)]
      simp [move_run g k w hy _ _ _ hx]

theorem implements (name : String) (b : Node)
    (hb : b = move ∨ ∃ i n, b = .loop i n move ∧ 0 < n.eval k ((program name w b).sizeEnv k)) :
    ((copyWord w).controller (ops := ops)).Implements ⟨program name w b,"Echo",k⟩ := by
  let g := program name w b
  let e := g.sizeEnv k
  let a : Algorithm := ⟨"Echo",["x"],["y"],b⟩
  have alg : g.algorithm? "Echo" = some a := rfl
  have bx : g.buffer? "x" = some ⟨"x",1,.const w⟩ := rfl
  have byy : g.buffer? "y" = some ⟨"y",1,.const w⟩ := rfl
  have shx : Program.shapes g k ["x"] = [(1,w)] := rfl
  have shy : Program.shapes g k ["y"] = [(1,w)] := rfl
  have bufs : g.buffers = [⟨"x",1,.const w⟩,⟨"y",1,.const w⟩] := rfl
  intro x
  let u := ofBits (padWord w x)
  have hu : u < 2^w := by simpa using ofBits_lt (padWord w x)
  have undo : Component.bitsBE w u = padWord w x := by simpa [u] using bitsBE_ofBits (padWord w x)
  have run : (g.body a).run g k (Program.handler (ops := ops)) e (state u 0) =
      pure (state u u) := by
    rcases hb with rfl|⟨i,n,rfl,hn⟩
    · exact move_run _ k w byy _ _ _ hu
    · exact repeated _ k w byy _ _ _ hu i n hn
  have hs : Program.wordIn [(1,w)] x = [[u]] := by
    simp [wordIn_single,chunks,List.range_succ,padWord,u]
  have h : (⟨g,"Echo",k⟩ : Program ops).runOracle x = .pure (padWord w x) := by
    simp only [Program.runOracle, alg, show a.inputs = ["x"] from rfl, show a.outputs = ["y"] from rfl,
      shx,shy,hs,Implementation.run,bufs]
    simp [bx, Size.eval, Store.put, guardM, hu]
    unfold state e at run
    rw [run]
    simp [Store.get, List.lookup, Program.wordOf, undo]
  rw [h]
  exact copyWord_done w x

end SigabaNeo.Circuit.Direct.Copy

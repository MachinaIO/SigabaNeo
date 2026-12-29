import SigabaNeoStd.Circuit.Direct.Compiler.Glue

/-! Structural compilation of public loops and sequences. The certificate
checks every component and every arity in the source, independently of the
input and the number of dynamic instances. -/
namespace SigabaNeo.Circuit.Direct.Compiler
open Block
set_option autoImplicit false
variable {ops : Nat}

def HasKernel (d : Component) (arity : Nat) :=
  ∀ args : List Nat, args.length = arity → Certified d args

mutual
def Supported : Node → Prop
  | .call a ps _ _ => HasKernel a.component ps.length
  | .seq ns => SupportedList ns
  | .loop _ _ b | .parallel _ _ b => Supported b
  | .copy .. | .select .. | .invoke .. => True
  | .until .. | .gather .. | .oracle .. => False

def SupportedList : List Node → Prop
  | [] => True
  | n :: ns => Supported n ∧ SupportedList ns
end

mutual
theorem supported_map (σ : String → Option Size) (ρ : String → String) :
    ∀ b : Node, Supported b → Supported (b.map σ ρ)
  | .call .., h => by simpa only [Node.map,Supported,List.length_map] using h
  | .seq ns, h => by
    rw [Node.map,Supported]
    exact supported_map_list σ ρ ns (by simpa only [Supported] using h)
  | .parallel i _ b, h | .loop i _ b, h => by
    rw [Node.map,Supported]
    exact supported_map (fun j => if j = i then none else σ j) ρ b (by simpa only [Supported] using h)
  | .copy .., _ | .select .., _ | .invoke .., _ => by simp only [Node.map,Supported]
  | .until .., h | .gather .., h | .oracle .., h => by simp only [Supported] at h

theorem supported_map_list (σ : String → Option Size) (ρ : String → String) :
    ∀ ns, SupportedList ns → SupportedList (Node.mapAll σ ρ ns)
  | [], _ => by simp only [Node.mapAll,SupportedList]
  | b :: bs, h => by
    rw [SupportedList] at h
    rw [Node.mapAll,SupportedList]
    exact ⟨supported_map σ ρ b h.1,supported_map_list σ ρ bs h.2⟩
end

def Subprograms (subs : List Subcircuit) : Prop := ∀ s ∈ subs, Supported s.body

mutual
theorem supported_inline (subs : List Subcircuit) (hs : Subprograms subs) :
    ∀ b : Node, Supported b → Supported (b.inline subs)
  | .call .., h | .copy .., h | .select .., h => by simpa only [Node.inline] using h
  | .seq ns, h => by
    rw [Node.inline,Supported]
    exact supported_inline_list subs hs ns (by simpa only [Supported] using h)
  | .parallel _ _ b, h | .loop _ _ b, h => by
    rw [Node.inline,Supported]
    exact supported_inline subs hs b (by simpa only [Supported] using h)
  | .until .., h | .gather .., h | .oracle .., h => by simp only [Supported] at h
  | .invoke .., _ => by
    rw [Node.inline]
    split
    · rename_i sub h
      exact supported_map _ _ sub.body (hs sub (List.mem_of_find?_eq_some h))
    · simp only [Supported]

theorem supported_inline_list (subs : List Subcircuit) (hs : Subprograms subs) :
    ∀ ns, SupportedList ns → SupportedList (Node.inlineAll subs ns)
  | [], _ => by simp only [Node.inlineAll,SupportedList]
  | b :: bs, h => by
    rw [SupportedList] at h
    rw [Node.inlineAll,SupportedList]
    exact ⟨supported_inline subs hs b h.1,supported_inline_list subs hs bs h.2⟩
end

theorem supported_expand {subs : List Subcircuit} (hs : Subprograms subs)
    {b : Node} (hb : Supported b) : Supported (b.expand subs) := by
  unfold Node.expand
  generalize List.range _ = l
  induction l generalizing b with
  | nil => exact hb
  | cons _ _ ih => exact ih (supported_inline _ hs _ hb)

def SupportedProgram (g : Implementation) : Prop :=
  Subprograms g.subcircuits ∧ ∀ a ∈ g.algorithms, Supported a.body

def Location.iter (l : Location) (i : String) (t : Nat) :=
  { l with env := bindVar l.env i t }

mutual
def build (l : Location) : Node → Builder
  | .call op ps ins outs => call l op.component (ps.map (·.eval l.k l.env)) ins outs
  | .copy d s n => copy l d s (n.eval l.k l.env)
  | .select d c a b => select l d c a b
  | .seq ns => buildList l ns
  | .loop i n b | .parallel i n b => fun f =>
      (List.range (n.eval l.k l.env)).foldr (fun j => build (l.iter i j) b) f
  | .invoke .. | .gather .. | .until .. | .oracle .. => fun _ _ _ => .reject

def buildList (l : Location) : List Node → Builder
  | [] => id
  | b :: bs => fun f => build l b (buildList l bs f)
end

theorem loop_ok (l : Location) (i : String) (b : Node)
    (h : ∀ u, Realizes (ops := ops) (build u b) (b.run u.g u.k Program.handler u.env))
    (ts : List Nat) :
    Realizes (ops := ops) (fun f => ts.foldr (fun t => build (l.iter i t) b) f)
      (fun s => ts.foldlM (fun s t => b.run l.g l.k Program.handler (bindVar l.env i t) s) s) := by
  induction ts with
  | nil =>
    intro cont next hk c s x rs hc
    simpa using hk c s x rs hc
  | cons t ts ih =>
    intro cont next hk c s x rs hc
    dsimp only [List.foldr_cons]
    rw [List.foldlM_cons,finish_bind]
    exact h (l.iter i t) _ _ (ih cont next hk) c s x rs hc

mutual
theorem build_ok (l : Location) :
    ∀ b, Supported b → Realizes (ops := ops) (build l b) (b.run l.g l.k Program.handler l.env)
  | .call op ps ins outs, h => by
    rw [Supported] at h
    rw [build]
    exact call_ok l op ps ins outs (h _ (by simp))
  | .copy d s n, _ => by rw [build];exact copy_ok l d s n
  | .select d c a b, _ => by rw [build];exact select_ok l d c a b
  | .seq ns, h => by
    rw [Supported] at h
    rw [build]
    have he : (Node.seq ns).run l.g l.k (Program.handler (ops := ops)) l.env =
        Node.runAll l.g l.k Program.handler ns l.env := by funext s;rw [Node.run]
    rw [he]
    exact buildList_ok l ns h
  | .loop i n b, h | .parallel i n b, h => by
    rw [Supported] at h
    rw [build]
    intro cont next hk c s x rs hc
    dsimp only
    rw [Node.run]
    exact loop_ok l i b (fun u => build_ok u b h) (List.range (n.eval l.k l.env))
      cont next hk c s x rs hc
  | .invoke .., _ => by
    intro cont next _ c s x rs _
    simp only [build,Node.run,finish_failure]
    exact Packet.reject_ok _ _
  | .until .., h | .gather .., h | .oracle .., h => by simp only [Supported] at h

theorem buildList_ok (l : Location) : ∀ ns, SupportedList ns →
    Realizes (ops := ops) (buildList l ns) (Node.runAll l.g l.k Program.handler ns l.env)
  | [], _ => by
    intro cont next hk c s x rs hc
    simp only [buildList,id_eq,Node.runAll,finish_pure]
    exact hk c s x rs hc
  | b :: bs, h => by
    rw [SupportedList] at h
    intro cont next hk c s x rs hc
    dsimp only [buildList]
    rw [Node.runAll,finish_bind]
    exact build_ok l b h.1 _ _ (buildList_ok l bs h.2 cont next hk) c s x rs hc
end

end SigabaNeo.Circuit.Direct.Compiler

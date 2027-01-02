import SigabaNeoStd.Circuit.Direct.Facts

/-! Structural compilation of public loops and sequences. The certificate
checks every component and every arity in the source, independently of the
input and the number of dynamic instances. The default predicate asks for
a NAND implementation. Other backends can check their own component tables
with the same proof of preservation through expansion. -/
namespace SigabaNeo.Circuit.Direct.Compiler
open Block
set_option autoImplicit false
abbrev ComponentCheck := Component → Nat → Prop

def HasKernel (d : Component) (arity : Nat) :=
  ∀ args : List Nat, args.length = arity → Certified d args

mutual
def Supported : Node → (test : ComponentCheck := HasKernel) → Prop
  | .call a ps _ _, test => test a.component ps.length
  | .seq ns, test => SupportedList ns test
  | .loop _ _ b, test | .parallel _ _ b, test | .until _ _ _ b, test => Supported b test
  | .copy .., _ | .select .., _ | .invoke .., _ | .oracle .., _ | .gather .., _ => True

def SupportedList : List Node → (test : ComponentCheck := HasKernel) → Prop
  | [], _ => True
  | n :: ns, test => Supported n test ∧ SupportedList ns test
end

variable {test : ComponentCheck}

mutual
theorem supported_map (σ : String → Option Size) (ρ : String → String) :
    ∀ b : Node, Supported b test → Supported (b.map σ ρ) test
  | .call .., h => by simpa only [Node.map,Supported,List.length_map] using h
  | .seq ns, h => by
    rw [Node.map,Supported]
    exact supported_map_list σ ρ ns (by simpa only [Supported] using h)
  | .parallel i _ b, h | .loop i _ b, h | .until i _ _ b, h => by
    rw [Node.map,Supported]
    exact supported_map (fun j => if j = i then none else σ j) ρ b (by simpa only [Supported] using h)
  | .copy .., _ | .select .., _ | .invoke .., _ | .oracle .., _ | .gather .., _ => by simp only [Node.map,Supported]

theorem supported_map_list (σ : String → Option Size) (ρ : String → String) :
    ∀ ns, SupportedList ns test → SupportedList (Node.mapAll σ ρ ns) test
  | [], _ => by simp only [Node.mapAll,SupportedList]
  | b :: bs, h => by
    rw [SupportedList] at h
    rw [Node.mapAll,SupportedList]
    exact ⟨supported_map σ ρ b h.1,supported_map_list σ ρ bs h.2⟩
end

def Subprograms (subs : List Subcircuit) (test : ComponentCheck := HasKernel) : Prop :=
  ∀ s ∈ subs, Supported s.body test

mutual
theorem supported_inline (subs : List Subcircuit) (hs : Subprograms subs test) :
    ∀ b : Node, Supported b test → Supported (b.inline subs) test
  | .call .., h | .copy .., h | .select .., h | .oracle .., h | .gather .., h => by simpa only [Node.inline] using h
  | .seq ns, h => by
    rw [Node.inline,Supported]
    exact supported_inline_list subs hs ns (by simpa only [Supported] using h)
  | .parallel _ _ b, h | .loop _ _ b, h | .until _ _ _ b, h => by
    rw [Node.inline,Supported]
    exact supported_inline subs hs b (by simpa only [Supported] using h)
  | .invoke .., _ => by
    rw [Node.inline]
    split
    · rename_i sub h
      exact supported_map _ _ sub.body (hs sub (List.mem_of_find?_eq_some h))
    · simp only [Supported]

theorem supported_inline_list (subs : List Subcircuit) (hs : Subprograms subs test) :
    ∀ ns, SupportedList ns test → SupportedList (Node.inlineAll subs ns) test
  | [], _ => by simp only [Node.inlineAll,SupportedList]
  | b :: bs, h => by
    rw [SupportedList] at h
    rw [Node.inlineAll,SupportedList]
    exact ⟨supported_inline subs hs b h.1,supported_inline_list subs hs bs h.2⟩
end

theorem supported_expand {subs : List Subcircuit} (hs : Subprograms subs test)
    {b : Node} (hb : Supported b test) : Supported (b.expand subs) test := by
  unfold Node.expand
  generalize List.range _ = l
  induction l generalizing b with
  | nil => exact hb
  | cons _ _ ih => exact ih (supported_inline _ hs _ hb)

def SupportedProgram (g : Implementation) (test : ComponentCheck := HasKernel) : Prop :=
  Subprograms g.subcircuits test ∧ ∀ a ∈ g.algorithms, Supported a.body test

end SigabaNeo.Circuit.Direct.Compiler

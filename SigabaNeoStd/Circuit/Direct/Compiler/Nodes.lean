import SigabaNeoStd.Circuit.Direct.Facts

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
  | .copy .. | .select .. | .invoke .. | .oracle .. => True
  | .until .. | .gather .. => False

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
  | .copy .., _ | .select .., _ | .invoke .., _ | .oracle .., _ => by simp only [Node.map,Supported]
  | .until .., h | .gather .., h => by simp only [Supported] at h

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
  | .call .., h | .copy .., h | .select .., h | .oracle .., h => by simpa only [Node.inline] using h
  | .seq ns, h => by
    rw [Node.inline,Supported]
    exact supported_inline_list subs hs ns (by simpa only [Supported] using h)
  | .parallel _ _ b, h | .loop _ _ b, h => by
    rw [Node.inline,Supported]
    exact supported_inline subs hs b (by simpa only [Supported] using h)
  | .until .., h | .gather .., h => by simp only [Supported] at h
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

end SigabaNeo.Circuit.Direct.Compiler
